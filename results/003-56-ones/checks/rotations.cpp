// Four cyclic lengths. Self-contained C++17 with unsigned __int128.
// The final exponent period does not fit in 64 bits.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using W = unsigned __int128;
static void check(bool ok) {
    if (!ok) throw std::runtime_error("arithmetic or coverage check failed");
}
constexpr U pow3(unsigned i) { return i == 0 ? 1 : 3 * pow3(i-1); }
static std::string decimal(W n) {
    if (n < 10) return std::to_string(static_cast<unsigned>(n));
    return decimal(n / 10) + decimal(n % 10);
}
constexpr U P = pow3(13), H = 2 * pow3(12), Q = pow3(19);
constexpr U R72 = 70607251260ULL, R78 = 27032094180ULL, R54 = 53003160ULL;
constexpr W R108 = W(3076940015646361956ULL) * 10;
constexpr U L = std::lcm(R72, R78), J = std::lcm(L, R54);
constexpr W U19 = W(J)*729, END = U19*757;
static_assert(R72 % H == 0 && L == 1596218129234820ULL && J == 2486907845347849560ULL);
static_assert(U19 % (2*pow3(18)) == 0 && END % R108 == 0);
static_assert(Q*Q < (U(1)<<63));
static std::array<unsigned char, P> mass{};
static U small_power(W n, U m) {
    U a=1, b=2;
    check(m<=Q);
    for (;n;n>>=1,b=b*b%m) if (n&1) a=a*b%m;
    return a;
}
static int clean(U x) {
    int count=0;
    for (;x;x/=3) {
        if (x%3==2) return -1;
        count+=int(x%3);
    }
    return count;
}

// b^s = 1 modulo 3^K - 1. A value is stored in [0,3^K-1].
// Both forms of zero are allowed. Positive tails always use the upper one.
template<unsigned K> struct Word {
    static constexpr unsigned s = K==108 ? 3 : 2, l = K/s;
    static constexpr U b=pow3(l), chunk=pow3(l/3);
    static_assert(l*s==K && l%3==0 && b<(U(1)<<62) && chunk<=P);
    static_assert(Q<b);
    std::array<U,s> a{};
    bool operator==(const Word& y) const {return a==y.a;}
    Word times(const Word& y) const {
        // Each convolution < s*b^2. Carries are at most s*(b-1).
        Word r;
        U carry=0;
        for(unsigned i=0;i<s;++i) {
            W z=carry;
            for(unsigned j=0;j<s;++j) z+=W(a[j])*y.a[(i+s-j)%s];
            r.a[i]=U(z%b); carry=U(z/b);
        }
        // Only limb zero can see the large first carry. Even 4*b fits.
        // The sum of the limbs plus the carry strictly falls on each overflow.
        for(unsigned i=0;carry;i=(i+1)%s) {
            U t=r.a[i]+carry;
            r.a[i]=t%b; carry=t/b;
        }
        return r;
    }
    static Word power(W n) {
        Word x,y;
        x.a[0]=1; y.a[0]=2;
        for (;n;n>>=1,y=y.times(y)) if (n&1) x=x.times(y);
        return x;
    }
    Word tail(U low) const {
        Word z=*this;
        bool only=true;
        for(unsigned i=1;i<s;++i) only &= a[i]==0;
        if (only && a[0]<=low) {
            z.a.fill(b-1); z.a[0]-=low-a[0];
        } else if (a[0]>=low) z.a[0]-=low;
        else {
            z.a[0]=a[0]+b-low;
            unsigned i=1;
            while (!z.a[i]) z.a[i++]=b-1;
            --z.a[i];
        }
        return z;
    }
    int weight() const {
        int h=0;
        for (auto x:a) h+=mass[x%chunk]+mass[(x/chunk)%chunk]+mass[x/(chunk*chunk)];
        return h;
    }
    static void controls(W period) {
        check(power(period+8)==power(8));
        Word z,full;
        full.a.fill(b-1);
        check(z.tail(0)==full && power(1).tail(2)==full);
        check(full.weight()==2*K && full.times(full)==full);
        check(full.tail(1).weight()==int(2*K)-1);
        check(power(0).tail(2)==full.tail(1));
        for (unsigned i=0;i<s;++i) {
            Word h; h.a[i]=1;
            check(h.tail(1).weight()==int(i==0 ? 2*K : 2*i*l));
        }
    }
};

// Price all rotations in one pass over the digits. Rotation j uses
// 3^((i+j) mod d). Moving one place multiplies the price by 3,
// except at the wrapping indices where we subtract 3^d-1.
template<unsigned d> struct Scores {
    static_assert(d==6 || d==18);
    static constexpr U M=pow3(d)-1;
    std::array<U,d> q{};
    template<unsigned K> explicit Scores(const Word<K>& w) {
        static_assert(K%d==0);
        std::array<U,d> a{};
        unsigned i=0;
        for(auto x:w.a) {
            for(unsigned t=0;t<w.l;++t,x/=3) a[(i++)%d]+=x%3;
        }
        for(unsigned j=d;j-->0;) q[0]=q[0]*3+a[j];
        for(unsigned j=1;j<d;++j) q[j]=3*q[j-1]-a[d-j]*M;
        check(3*q[d-1]-a[0]*M==q[0]);
    }
    template<class... Others>
    int joint(const Others&... ys) const {
        U total=0;
        for(unsigned j=0;j<d;++j) total+=std::max({q[j],ys.q[j]...});
        // All words have the same residue modulo M. The difference
        // of two scores at a rotation is a multiple of M.
        check(total%(M/2)==0);
        return int(total/(M/2));
    }
};
using A=Word<72>;
using B=Word<78>;
using C=Word<54>;
using Z=Word<108>;

struct Search {
    int cap;
    Z jump=Z::power(U19);
    const U lift=small_power(J,Q);
    const C step54=C::power(L);
    const B step78=B::power(R72);
    const A step72=A::power(H);
    U prefixes=0, visits72=0, kept72=0, visits78=0, single78=0, kept78=0;
    U visits54=0, single54=0, kept54=0, clean19=0, single19=0, kept19=0;
    U visits108=0, survivors=0;
    int minimum=300;
    W witness=0;

    void last(W a,U b,int h) {
        ++kept19;
        check(a<U19 && small_power(a,Q)==b);
        auto v=Z::power(a+END);
        auto start=v;
        for(unsigned j=0;j<757;++j,v=v.times(jump)) {
            ++visits108;
            int score=h+v.tail(b).weight();
            if (score<minimum) {
                minimum=score;
                witness=a+U19*j;
            }
            if (score<=cap) {
                if (++survivors<=5) std::cout<<"unresolved "<<decimal(a+U19*j)<<"\n";
            }
        }
        check(v==start);
    }
    void extend(U a,const A& x,const B& y,const C& z) {
        ++kept54;
        check(a<J);
        U b=small_power(a,Q);
        for(unsigned i=0;i<729;++i,b=b*lift%Q) {
            int h=clean(b);
            if (h<0) continue;
            ++clean19;
            auto ax=x.tail(b);
            auto by=y.tail(b);
            auto cz=z.tail(b);
            if (h+std::max({ax.weight(),by.weight(),cz.weight()})>cap) continue;
            ++single19;
            if (h+Scores<6>(ax).joint(Scores<6>(by),Scores<6>(cz))>cap) continue;
            if (h+Scores<18>(ax).joint(Scores<18>(cz))>cap) continue;
            last(W(a)+W(i)*J,b,h);
        }
        check(b==small_power(a,Q));
    }
    void third(U n,U b,int h,const A& x,const B& y) {
        ++kept78;
        const auto ax=x.tail(b);
        const Scores<6> x6(ax), y6(y.tail(b));
        const Scores<18> x18(ax);
        auto z=C::power(n+J);
        auto start=z;
        for(U a=n;a<J;a+=L,z=z.times(step54)) {
            ++visits54;
            auto cz=z.tail(b);
            if (h+cz.weight()>cap) continue;
            ++single54;
            if (h+x6.joint(y6,Scores<6>(cz))>cap) continue;
            if (h+x18.joint(Scores<18>(cz))>cap) continue;
            extend(a,x,y,z);
        }
        check(z==start);
    }
    void second(U n,U b,int h,const A& x) {
        ++kept72;
        const Scores<6> x6(x.tail(b));
        auto y=B::power(n+L);
        auto start=y;
        for(U a=n;a<L;a+=R72,y=y.times(step78)) {
            ++visits78;
            auto by=y.tail(b);
            if (h+by.weight()>cap) continue;
            ++single78;
            if (h+x6.joint(Scores<6>(by))>cap) continue;
            third(a,b,h,x,y);
        }
        check(y==start);
    }
    void run() {
        for (U n=0;n<H;n+=2) {
            U b=small_power(n,P);
            int h=clean(b);
            if (h<0) continue;
            ++prefixes;
            auto x=A::power(n+R72);
            auto start=x;
            for(U a=n;a<R72;a+=H,x=x.times(step72)) {
                ++visits72;
                if (h+x.tail(b).weight()<=cap) second(a,b,h,x);
            }
            check(x==start);
        }
        check(prefixes==4096 && visits72==prefixes*(R72/H));
        check(visits78==kept72*(L/R72) && visits54==kept78*(J/L));
        check(clean19==kept54*64 && visits108==kept19*757);
        std::cout<<"cap "<<cap<<", n>=31, H="<<H<<", final period "<<decimal(END)<<"\n"
                 <<"low13 "<<prefixes<<" clean classes\n"
                 <<"K72 tested "<<visits72<<" retained "<<kept72<<"\n"
                 <<"K78 tested "<<visits78<<" single "<<single78<<" retained "<<kept78<<"\n"
                 <<"K54 tested "<<visits54<<" single "<<single54<<" retained "<<kept54<<"\n"
                 <<"low19 tested "<<729*kept54<<" clean "<<clean19
                 <<" single "<<single19<<" retained "<<kept19<<"\n"
                 <<"K108 tested "<<visits108<<" retained "<<survivors<<"\n";
        if (visits108)
            std::cout<<"minimum among K108 tests "<<minimum<<" at "<<decimal(witness)<<"\n";
        check(!survivors);
        std::cout<<"No class survives cap "<<cap<<".\n";
    }
};

#ifndef FOLD_LIBRARY
int main(int argc, char** argv) {
    const std::string arg=argc==2 ? argv[1] : "";
    check(argc==2 && (arg=="52" || arg=="54"));
    check((U(1)<<31)>Q && small_power(H,P)==1 && small_power(U19,Q)==1);
    for(unsigned n=0;n<31;++n)
        check((clean(U(1)<<n)>=0)==(n==0 || n==2 || n==8));
    for(U a=1;a<P;++a) mass[a]=static_cast<unsigned char>(mass[a/3]+a%3);
    A::controls(R72); B::controls(R78); C::controls(R54); Z::controls(R108);
    Search s{std::stoi(arg)};
    s.run();
}
#endif
