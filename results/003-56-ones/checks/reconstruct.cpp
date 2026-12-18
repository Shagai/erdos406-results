// Independent arithmetic replay of the four-period sieve. C++17, GMP 6.
// No inputs. Writes the complete survivor tree to stdout, totals to stderr.
// It computes powers as ordinary big integers modulo the target ring and
// prices trits directly. No cyclic-word multiplication or price recurrence.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Z = mpz_class;
using U = unsigned long;
static_assert(sizeof(U) >= 8);
void require(bool ok) { if (!ok) throw std::runtime_error("replay mismatch"); }
Z three(U k) {
    Z y;
    mpz_ui_pow_ui(y.get_mpz_t(), 3, k);
    return y;
}
Z two(const Z& i, const Z& m) {
    Z y, b(2);
    mpz_powm(y.get_mpz_t(), b.get_mpz_t(), i.get_mpz_t(), m.get_mpz_t());
    return y;
}
const Z small=three(13), big=three(19);
const Z p=2*three(12), a=p*66430, b=a*22607, c=b*1558, d=c*729, f=d*757;
const Z u=three(72)-1, v=three(78)-1, w=three(54)-1, z=three(108)-1;
const U radix=531441; // 3^12
std::array<unsigned char,radix> weights{};

int clean(U x) {
    int s=0;
    while (x) {
        if (x%3==2) return -1;
        if (x%3==1) ++s;
        x/=3;
    }
    return s;
}
struct Progression {
    Z mod, step, r;
    Progression(const Z& m, const Z& inc) : mod(m),step(two(inc,m)) {}
    void init(const Z& x) { r=two(x+f,mod); }
    void next() {
        mpz_mul(r.get_mpz_t(),r.get_mpz_t(),step.get_mpz_t());
        mpz_mod(r.get_mpz_t(),r.get_mpz_t(),mod.get_mpz_t());
    }
};

// Each use recomputes the positive representative. The optimized case for
// r > prefix agrees with 1 + (r-prefix-1) mod m, also for r = 0.
struct Residue {
    Z value, work;
    int read(const Z& r, const Z& m, U prefix) {
        mpz_sub_ui(value.get_mpz_t(),r.get_mpz_t(),prefix);
        if (value<=0) value+=m;
        work=value;
        int sum=0;
        do {
            U t=mpz_tdiv_q_ui(work.get_mpz_t(),work.get_mpz_t(),radix);
            sum+=weights[t];
        } while (work!=0);
        return sum;
    }
    template<size_t length>
    std::array<U,length> price() const {
        Z x=value;
        std::array<U,length> bins{}, out{};
        size_t idx=0;
        while (x!=0) {
            bins[idx%length]+=mpz_tdiv_q_ui(x.get_mpz_t(),x.get_mpz_t(),3);
            ++idx;
        }
        for (size_t j=0; j<length; ++j) {
            U factor=1;
            for (size_t k=0; k<length; ++k) {
                out[j]+=factor*bins[(length+k-j)%length];
                factor*=3;
            }
        }
        return out;
    }
};

template<size_t n>
bool ok(int cost, const std::array<U,n>& left, const std::array<U,n>& right,
        const std::array<U,n>& third={}) {
    U total=0, g=0, base=1;
    for (size_t j=0;j<n;++j) {
        total+=std::max({left[j],right[j],third[j]});
        g+=base;
        base*=3;
    }
    return total<=U(54-cost)*g;
}

struct Replay {
    Progression low{small,1}, x{u,p}, y{v,a}, t{w,b}, ext{big,c}, last{z,d};
    Residue rx,ry,rt,rz;
    U roots=0, nx=0,ax=0,ny=0,sy=0,ay=0,nt=0,st=0,at=0;
    U ne=0,ce=0,se=0,ae=0,nz=0,az=0;
    int least=1000;
    Z witness;
    void final(const Z& base, U prefix, int cost) {
        ++ae;
        std::cout<<"E "<<base<<'\n';
        last.init(base);
        for (U i=0;i<757;++i,last.next()) {
            ++nz;
            int m=cost+rz.read(last.r,z,prefix);
            if (m<least) { least=m; witness=base+d*i; }
            if (m<=54) ++az;
        }
    }
    void expand(const Z& base) {
        ++at;
        std::cout<<"D "<<base<<'\n';
        const Z lx=two(base+f,u), ly=two(base+f,v), lt=two(base+f,w);
        ext.init(base);
        for (U i=0;i<729;++i,ext.next()) {
            ++ne;
            U lo=ext.r.get_ui();
            int h=clean(lo);
            if (h<0) continue;
            ++ce;
            if (h+rx.read(lx,u,lo)>54 || h+ry.read(ly,v,lo)>54 ||
                h+rt.read(lt,w,lo)>54) continue;
            ++se;
            if (ok(h,rx.price<6>(),ry.price<6>(),rt.price<6>()) &&
                ok(h,rx.price<18>(),rt.price<18>())) final(base+c*i,lo,h);
        }
    }
    void third(const Z& base,U lo,int h) {
        ++ay;
        std::cout<<"C "<<base<<'\n';
        Residue fx,fy;
        fx.read(two(base+f,u),u,lo);
        fy.read(two(base+f,v),v,lo);
        const auto x6=fx.price<6>(),y6=fy.price<6>();
        const auto x18=fx.price<18>();
        t.init(base);
        for (U i=0;i<1558;++i,t.next()) {
            ++nt;
            if (h+rt.read(t.r,w,lo)>54) continue;
            ++st;
            if (ok(h,x6,y6,rt.price<6>()) && ok(h,x18,rt.price<18>())) expand(base+b*i);
        }
    }
    void second(const Z& base,U lo,int h) {
        ++ax;
        std::cout<<"A "<<base<<'\n';
        const auto x6=rx.price<6>();
        y.init(base);
        for (U i=0;i<22607;++i,y.next()) {
            ++ny;
            if (h+ry.read(y.r,v,lo)>54) continue;
            ++sy;
            std::cout<<"B "<<base+a*i<<'\n';
            if (ok(h,x6,ry.price<6>())) third(base+a*i,lo,h);
        }
    }
    void run() {
        for (U i=0;i<radix;++i) {
            U sum=0;
            for (U j=i;j;j/=3) sum+=j%3;
            weights[i]=static_cast<unsigned char>(sum);
        }
        require(two(p+8,small)==256 && two(a+8,u)==256 && two(b+8,v)==256 &&
                two(c+8,w)==256 && two(d+8,big)==256 && two(f+8,z)==256);
        for (U i=0;i<31;++i)
            require((clean((1UL<<i)%big.get_ui())>=0)==(i==0 || i==2 || i==8));
        low.init(0);
        for (U j=0;j<p.get_ui();++j,low.next()) {
            U lo=low.r.get_ui();
            int h=clean(lo);
            if (h<0) continue;
            ++roots;
            std::cout<<"P "<<j<<'\n';
            x.init(j);
            for (U i=0;i<66430;++i,x.next()) {
                ++nx;
                if (h+rx.read(x.r,u,lo)<=54) second(j+p*i,lo,h);
            }
        }
        std::cout.flush();
        require(bool(std::cout));
        std::cerr<<"start "<<p<<" retained "<<roots<<'\n'
                 <<"72 visited "<<nx<<" retained "<<ax<<'\n'
                 <<"78 visited "<<ny<<" single "<<sy<<" retained "<<ay<<'\n'
                 <<"54 visited "<<nt<<" single "<<st<<" retained "<<at<<'\n'
                 <<"19 visited "<<ne<<" clean "<<ce<<" single "<<se<<" retained "<<ae<<'\n'
                 <<"108 visited "<<nz<<" retained "<<az<<'\n'
                 <<"conditional minimum "<<least<<" at "<<witness<<"\n";
        require(az==0);
    }
};
}
int main() {
    std::ios::sync_with_stdio(false);
    Replay{}.run();
}
