// Candidate generator only. Every output is used as data in a kernel proof.
// Input is the list of (position, carry, slope) at a node, in increasing rank.
// Emit one hexadecimal certificate per descendant with 26 digits left.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using U = std::uint64_t;
using I = std::uint32_t;
constexpr I span = 4782969;
constexpr I width = 177147;
constexpr I modulus = width * 243;
constexpr U cap = 1350851717672992089ULL; // 3^38

class Bits {
  std::string hex;
  U word = 0;
  int len = 0;
public:
  void write(I x, int n) {
    if (x >= (1u<<n)) throw std::runtime_error("field overflow");
    word |= U(x) << len;
    len += n;
    while (len >= 4) {
      hex.push_back("0123456789abcdef"[word & 15]);
      word >>= 4;
      len -= 4;
    }
  }
  void print() {
    write(0,4);
    while (hex.size() > 1 && hex.back() == '0') hex.pop_back();
    std::reverse(hex.begin(),hex.end());
    std::cout << hex << '\n';
  }
};
struct Row { I p; U q,w; };
struct Atom { I q,w,index; bool late; };
struct Event { I r,s; };
struct Generator {
  std::array<std::vector<Row>,13> high;
  std::array<std::vector<Atom>,17> low;
  std::vector<std::vector<I>> indices;
  std::vector<Event> events;
  std::vector<bool> used;
  bool extra = false;

  // Count the longest subsequence of later-period hits followed by earlier
  // ones. The final hit must come from the earlier period.
  int take(int d, int n, I digit) {
    auto &next=low[d+1];
    int count=0, late=0, longest=0;
    bool possible=false;
    for (int j=0;j<n;j++) {
      auto a=low[d][j];
      const I q=a.q+a.w*digit;
      if (q%3==2) continue;
      a.q=q/3;
      next[count++]=a;
      if (a.late) longest=std::max(longest,++late);
      else if (++longest>=5) possible=true;
    }
    return possible ? count : 0;
  }

  bool witness(int d,int n,I stride,I &s) {
    if (d==16) return true;
    for (I k=0;k<3;k++) {
      const int m=take(d,n,k);
      if (m && witness(d+1,m,stride*3,s)) {
        s+=k*stride;
        return true;
      }
    }
    return false;
  }

  void visit(int d,int n,I r,I stride) {
    if (d==11) {
      for(int j=0;j<n;j++) indices[low[d][j].index].push_back(r);
      I s=0;
      if (witness(d,n,1,s)) extra=true;
      events.push_back({r,s});
      return;
    }
    for (I k=0;k<3;k++) {
      const int m=take(d,n,k);
      if (m) visit(d+1,m,r+k*stride,stride*3);
    }
  }

  bool separate(I slots) {
    used.assign(slots,false);
    for(auto e:events) {
      if(used[e.r%slots]) return false;
      used[e.r%slots]=true;
    }
    return true;
  }

  void encode(const std::vector<Row> &rows) {
    const std::size_t n=rows.size();
    for(auto &xs:low) xs.resize(n);
    indices.resize(n);
    events.clear();
    extra=false;
    for (I j=0;j<n;j++) {
      const auto a=rows[j];
      low[0][j]={I(a.q%modulus),I(a.w%modulus),j,a.p>=span};
      indices[j].clear();
    }
    visit(0,int(n),0,1);
    I slots=std::max(2u,I(events.size()));
    while (slots<65536 && !separate(slots)) ++slots;
    Bits code;
    code.write(slots,16);
    for(const auto &xs:indices) {
      if(xs.size()>1) code.write(width+I(xs.size()),18);
      for(I x:xs) code.write(x,18);
    }
    if(extra) {
      code.write(I(events.size()),16);
      for(auto e:events) {
        code.write(e.r,18);
        code.write(e.s,8);
      }
    }
    code.print();
  }

  void loop(int n) {
    if(n==0) return encode(high[0]);
    for(I k=0;k<3;k++) {
      auto &ys=high[n-1];
      ys.clear();
      for(auto a:high[n]) {
        const U q=a.q+a.w*k;
        if(q%3!=2) ys.push_back({a.p,q/3,a.w});
      }
      loop(n-1);
    }
  }
};
}

int main() {
  std::ios::sync_with_stdio(false);
  std::cin.tie(nullptr);
  Generator g;
  int n,count;
  while(std::cin>>n>>count) {
    if(n<0 || n>12 || count<0 || count>32768) return 1;
    auto &xs=g.high[n];
    xs.resize(count);
    for(auto &a:xs) {
      if(!(std::cin>>a.p>>a.q>>a.w) || a.p>=2*span || a.q>=cap || a.w>=cap)
        return 2;
    }
    g.loop(n);
  }
  return std::cin.eof() && std::cout ? 0 : 3;
}
