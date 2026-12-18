// Exact arithmetic test adapter. Exposes recurrences to the Python reference.
#define FOLD_LIBRARY
#include "rotations.cpp"

template<class V> static V read_word() {
    V v;
    for (auto& t:v.a) {
        std::cin >> t;
        check(t<V::b);
    }
    return v;
}
template<class V> static void emit(const V& v) {
    for (auto t:v.a) { check(t<V::b); std::cout<<t<<' '; }
    std::cout<<v.weight()<<' ';
}
template<class V> static void test(unsigned k) {
    V a=read_word<V>(), b=read_word<V>();
    U low,hi,lo;
    std::cin>>low>>hi>>lo;
    check(std::cin.good() && low<Q);
    emit(a.times(b));
    emit(a.tail(low));
    emit(V::power((W(hi)<<64)+lo));
    auto score=Scores<6>(a);
    for (U u:score.q) std::cout<<u<<' ';
    if constexpr (V::l*V::s%18==0) {
        auto longer=Scores<18>(a);
        for(U u:longer.q) std::cout<<u<<' ';
    }
    std::cout<<k<<'\n';
}
int main() {
    for(U i=1;i<P;++i) mass[i]=static_cast<unsigned char>(mass[i/3]+i%3);
    unsigned k;
    while(std::cin>>k) {
        if(k==72) test<A>(k);
        else if(k==78) test<B>(k);
        else if(k==54) test<C>(k);
        else if(k==108) test<Z>(k);
        else check(false);
    }
    check(std::cin.eof());
}
