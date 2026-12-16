// Second enumeration. Lift the exponent of a period, rather than a multiplier.
// Build groups by an actual walk through the period at depth D. Use base-M
// Taylor coefficients for the two further blocks, with M=3^D.
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace {
using Digit = std::uint32_t;
using Wide = std::uint64_t;
using Big = __uint128_t;

Digit parse(const std::string& s) {
    if (s.empty() || s.find_first_not_of("0123456789")!=std::string::npos)
        throw std::invalid_argument("unsigned decimal required");
    auto n=std::stoull(s);
    if (n>5000000) throw std::out_of_range("argument");
    return Digit(n);
}
Digit pow3(Digit d) {
    Digit result=1;
    for (Digit i=0;i<d;i++) result*=3;
    return result;
}
bool valid(Digit a) {
    while (a!=0) {
        const Digit t=a/3;
        if (a-3*t==2) return false;
        a=t;
    }
    return true;
}
struct Entry { Digit p, carry, slope; };
struct Coeff { Digit constant, linear, quadratic; };
struct Case {
    Digit K, bound, count, D, period, M, groups;
};
struct Bucket {
    std::vector<Entry> base;
    std::vector<Coeff> terms;
    std::array<Wide,58> live{};
    std::vector<Wide> exts;
};

// Group j contains the positions 0 <= p < period + bound that pass for
// 4^(j*period+p). A p in the overlap is copied into both adjacent groups.
void initialize(const Case& t, std::vector<Bucket>& data) {
    const Digit M=t.M;
    const Big modulus=Big(M)*M*M;
    const Digit step=M/3;
    // Compute 4^(M/3) by cubing. For x^2 and x^3 use modular doublings.
    auto times=[modulus](Big x, Big y) {
        Big ans=0;
        while (y) {
            if (y&1) ans=(ans+x)%modulus;
            y>>=1;
            x=(x+x)%modulus;
        }
        return ans;
    };
    Big gamma=4;
    for (Digit i=1; i<t.D; ++i) gamma=times(times(gamma,gamma),gamma);
    const Wide lambda=Wide(gamma/M%M), mu=Wide(gamma/M/M);
    if (gamma%M!=1 || lambda%3!=1) throw std::logic_error("period identity");
    Big v=1;
    Digit passed=0;
    for (Digit n=0;n<step+t.bound;++n) {
        if (n==step && v!=gamma) throw std::logic_error("walk period");
        const Digit a=Digit(v%M);
        if (valid(a)) {
            passed+=n<step;
            const Digit b=Digit(v/M%M), c=Digit(v/M/M);
            const Digit w=Digit(a*lambda%M);
            const Digit h=Digit((a*lambda/M+b*lambda+a*mu)%M);
            if (w%3!=1) throw std::logic_error("slope");
            auto insert=[&](Digit j,Digit p) {
                data[j].base.push_back({p,b,w});
                data[j].terms.push_back({c,h,Digit(w*lambda%M)});
            };
            const Digit j=n/t.period, off=n%t.period;
            if (j<t.groups) insert(j,off);
            if (j>0 && off<t.bound) insert(j-1,t.period+off);
        }
        v*=4;
        while (v>=modulus) v-=modulus;
    }
    if (passed!=(Digit(1)<<(t.D-1))) throw std::logic_error("period count");
}

struct Node { Digit index, q, w; };
class Expansion {
    const Case& t;
    Bucket& group;
    std::vector<Node> scratch;
    const Digit cap;
    bool qualifies(const Node* list,Digit n) const {
        for (Digit end=t.count; end<=n; ++end) {
            Digit left=group.base[list[end-t.count].index].p;
            if (left>=t.period) break;
            if (group.base[list[end-1].index].p<=left+t.bound) return true;
        }
        return false;
    }
    void expand(Digit d, Digit r, Digit s, Digit place, Node* v, Digit n) {
        if (!qualifies(v,n)) return;
        ++group.live[d];
        if (d==3*t.D) {
            group.exts.push_back(r+Wide(t.M)*s);
            return;
        }
        if (d==2*t.D) {
            const Wide choose2=(Wide(r)*(r==0 ? 0 : r-1)/2)%t.M;
            for (Digit i=0;i<n;i++) {
                auto [c,h,g]=group.terms[v[i].index];
                v[i].q=Digit((Wide(c)+v[i].q+Wide(r)*h+choose2*g)%t.M);
            }
            place=1;
        }
        Node* start=scratch.data()+cap*(1+3*(d-t.D));
        Node* dst[]={start,start+cap,start+2*cap};
        // The forbidden extension digit is exactly 2-q mod 3. Visit the
        // two other children in increasing order and keep all their entries.
        for (Digit i=0;i<n;++i) {
            auto [index,q,w]=v[i];
            const Digit blocked=2-q%3;
            const Digit first=(blocked==0), second=1+(blocked!=2);
            *dst[first]++={index,(q+first*w)/3,w};
            *dst[second]++={index,(q+second*w)/3,w};
        }
        for (Digit a=0;a<3;++a) {
            Node* child=start+a*cap;
            const Digit m=Digit(dst[a]-child);
            if (m<t.count) continue;
            if (d<2*t.D) expand(d+1,r+a*place,s,3*place,child,m);
            else expand(d+1,r,s+a*place,3*place,child,m);
        }
    }
public:
    Expansion(const Case& case_,Bucket& g):t(case_),group(g),
        scratch(g.base.size()*(1+6*t.D)),cap(Digit(g.base.size())) {}
    void run() {
        if (cap<t.count) return;
        for (Digit i=0;i<cap;++i) scratch[i]={i,group.base[i].carry,group.base[i].slope};
        expand(t.D,0,0,1,scratch.data(),cap);
        std::sort(group.exts.begin(),group.exts.end());
    }
};
}
int main(int argc,char** argv) try {
    if (argc!=6) throw std::invalid_argument("usage: exponents K B target D jobs");
    Digit K=parse(argv[1]), B=parse(argv[2]), C=parse(argv[3]);
    Digit D=parse(argv[4]), workers=parse(argv[5]);
    if (K<1 || K>15 || D<K || D>19 || D-K>9 || C<2 || C>32 ||
        B<1 || B>pow3(K-1) || workers<1 || workers>16)
        throw std::invalid_argument("out of range");
    const Case test{K,B,C,D,pow3(K-1),pow3(D),pow3(D-K)};
    std::vector<Bucket> groups(test.groups);
    initialize(test,groups);
    std::atomic<Digit> next{0},done{0};
    std::vector<std::thread> jobs;
    for (Digit i=0;i<std::min(test.groups,workers);++i) jobs.emplace_back([&](){
        for (;;) {
            Digit j=next++;
            if (j>=test.groups) break;
            Expansion(test,groups[j]).run();
            Digit count=++done;
            if (count%std::max(1u,test.groups/10)==0 || count==test.groups)
                std::cerr << "period groups " << count << '/' << test.groups << '\n';
        }
    });
    for (auto& job:jobs) job.join();
    if (done!=test.groups) throw std::logic_error("incomplete work");
    std::cout<<"exponents "<<K<<' '<<B<<' '<<C<<' '<<D<<' '<<3*D<<'\n';
    for (Digit j=0;j<test.groups;++j) {
        auto& g=groups[j];
        std::cout<<"root "<<j;
        for (Digit d=D;d<=3*D;d++) std::cout<<' '<<g.live[d];
        std::cout<<'\n';
        for (Wide r:g.exts) std::cout<<"leaf "<<j<<' '<<r<<'\n';
    }
    std::cout<<"end\n"<<std::flush;
    if (!std::cout) throw std::runtime_error("write failed");
} catch (const std::exception& e) {
    std::cerr<<e.what()<<'\n';
    return 2;
}
