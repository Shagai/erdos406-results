// Exhaustive digit lifting in multiplier coordinates. No third-party libraries.
// Each root owns one residue of z in (1 + 3^K z) 4^p, and one audit row.
#include <algorithm>
#include <array>
#include <atomic>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <thread>
#include <vector>

using U = std::uint32_t;
using L = std::uint64_t;
using W = __uint128_t;

static void require(bool ok, const char* reason) {
    if (!ok) { std::cerr << reason << '\n'; std::exit(2); }
}
static U number(std::string_view s) {
    U v = 0;
    auto end = s.data() + s.size();
    auto r = std::from_chars(s.data(), end, v);
    require(r.ec == std::errc{} && r.ptr == end, "invalid argument");
    return v;
}
static W three(U n) {
    W v = 1;
    for (U j=0; j<n; ++j) v *= 3;
    return v;
}
static bool allowed(L n) {
    for (; n; n/=3) if (n%3 == 2) return false;
    return true;
}

struct Anchor { W a; U p; };
struct Row { L q, w; U p; };
struct Record {
    std::array<L,58> live{};
    std::vector<L> leaves;
};
struct Problem {
    U K, B, target, D, H, period, roots;
    std::vector<Anchor> anchors;
    explicit Problem(U k, U b, U c, U d, U h)
        : K(k), B(b), target(c), D(d), H(h), period(U(three(k-1))), roots(U(three(d-k))) {
        const W modulus=three(H), base=three(K);
        W a=1;
        U first=0;
        for (U p=0; p<period+B; ++p) {
            if (allowed(L(a%base))) {
                anchors.push_back({a,p});
                first += p<period;
            }
            a=4*a%modulus;
        }
        require(first==(1u<<(K-1)), "period check");
    }
};

class Search {
    const Problem& job;
    std::vector<Row> pool;
    Record* out=nullptr;
    // Lists are sorted by actual position, including across a period boundary.
    // An impossible starting position stays impossible in any subset.
    void visit(U d, L r, L scale, Row* v, U size, Row* free_rows) {
        while (size>=job.target && v[job.target-1].p-v[0].p>job.B) {
            ++v; --size;
        }
        if (size<job.target || v[0].p>=job.period) return;
        ++out->live[d];
        if (d==job.H) {
            out->leaves.push_back(r);
            return;
        }
        Row* a=free_rows;
        Row* b=a+size;
        Row* c=b+size;
        U na=0, nb=0, nc=0;
        for (U i=0; i<size; ++i) {
            auto [q,w,p]=v[i];
            // w = 1 (mod 3). Append digit t of r to every position together.
            // An unwanted entry leaves the length unchanged and is overwritten.
            const U m=U(q%3);
            a[na]={q/3,w,p};       na+=(m!=2);
            b[nb]={(q+w)/3,w,p};   nb+=(m!=1);
            c[nc]={(q+2*w)/3,w,p}; nc+=(m!=0);
        }
        if (na+nb+nc!=2*size) require(false, "lost a child");
        Row* next=c+size;
        if (na>=job.target) visit(d+1,r,3*scale,a,na,next);
        if (nb>=job.target) visit(d+1,r+scale,3*scale,b,nb,next);
        if (nc>=job.target) visit(d+1,r+2*scale,3*scale,c,nc,next);
    }
public:
    explicit Search(const Problem& s):job(s),pool(s.anchors.size()*(1+3*(s.H-s.D))) {}
    void root(U z0, Record& record) {
        out=&record;
        const W base=three(job.K), high=three(job.H-job.K), mod=three(job.H-job.D);
        U n=0;
        for (auto [a,p]:job.anchors) {
            // a < 3^H. Reduce before multiplying by z0. Discard multiples of
            // 3^(H-K) in the high word, which have no effect through depth H.
            const W b=(a/base+z0*(a%high))%high;
            if (allowed(L(b%job.roots))) {
                const L w=L(a%mod);
                require(job.H==job.D || w%3==1, "non-unit slope");
                pool[n++]={L(b/job.roots),w,p};
            }
        }
        visit(job.D,0,1,pool.data(),n,pool.data()+n);
        std::sort(record.leaves.begin(),record.leaves.end());
    }
};

int main(int argc, char** argv) {
    require(argc==7,"usage: frontier K B target D H jobs");
    U k=number(argv[1]), b=number(argv[2]), c=number(argv[3]);
    U d=number(argv[4]), h=number(argv[5]), workers=number(argv[6]);
    require(1<=k && k<=15 && b>0 && b<=three(k-1) && 2<=c && c<=32
            && k<=d && d-k<=9 && d<=24 && d<=h && h<=57 && h-d<=38
            && workers>=1 && workers<=16,"out of range");
    Problem job(k,b,c,d,h);
    std::vector<Record> records(job.roots);
    std::atomic<U> cursor{0}, done{0};
    auto work=[&](){
        Search search(job);
        for (;;) {
            U i=cursor.fetch_add(1);
            if (i>=job.roots) return;
            search.root(i,records[i]);
            U count=++done;
            if (count%std::max(1u,job.roots/10)==0 || count==job.roots)
                std::cerr << "roots completed " << count << "/" << job.roots << '\n';
        }
    };
    std::vector<std::thread> threads;
    for (U j=0; j<std::min(workers,job.roots); ++j) threads.emplace_back(work);
    for (auto& t:threads) t.join();
    require(done==job.roots,"incomplete run");
    std::cout<<"parameters "<<k<<' '<<b<<' '<<c<<' '<<d<<' '<<h<<' '<<job.anchors.size()<<'\n';
    for (U i=0; i<job.roots; ++i) {
        auto& result=records[i];
        require(result.live[h]==result.leaves.size(),"inconsistent leaf count");
        std::cout<<"root "<<i;
        for (U t=d; t<=h; ++t) std::cout<<' '<<result.live[t];
        std::cout<<'\n';
        for (L r:result.leaves) std::cout<<"leaf "<<i<<' '<<r<<'\n';
    }
    std::cout<<"end\n"<<std::flush;
    require(bool(std::cout),"write failed");
}
