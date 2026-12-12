// Exact conductor-41 split-contact certificate, n=(41*95941603)^2.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using U = std::uint64_t;
constexpr U N = 15473253984018352729ULL;
constexpr int LIMIT = 100000000;

U powmod(U a, U e, U p) {
    U r = 1;
    for (; e; e >>= 1, a = a*a%p)
        if (e&1) r = r*a%p;
    return r;
}

int main() {
    std::vector<bool> prime(LIMIT+1,true);
    prime[0] = prime[1] = false;
    for (int n=2; n*n<=LIMIT; ++n) if (prime[n])
        for (int i=n*n; i<=LIMIT; i+=n) prime[i] = false;
    int primes=0;
    for (U p=83; p<=LIMIT; p+=82) if (prime[p]) {
        ++primes;
        U P=1;
        while (P<=N/p) P*=p;
        const U b=N/P;
        U o=1;
        for (U a=2; o==1; ++a) o=powmod(a,(p-1)/41,p);
        std::vector<U> inv(b+1);
        std::array<U,41> S{};
        inv[1]=S[1]=1;
        for (U j=2; j<=b; ++j) {
            inv[j]=p-(p/j)*inv[p%j]%p;
            S[j%41]=(S[j%41]+inv[j])%p;
        }
        bool printed=false;
        U x=o;
        for (int k=1; k<=40; ++k,x=x*o%p) {
            U s=0;
            for (int j=40; j>=0; --j) s=(s*x+S[j])%p;
            if (s) continue;
            if (!printed) {
                std::cout<<"p="<<p<<" b="<<b<<" roots";
                printed=true;
            }
            std::cout<<" "<<x;
        }
        if (printed) std::cout<<"\n";
    }
    std::cout<<"primes="<<primes<<"\n";
}
