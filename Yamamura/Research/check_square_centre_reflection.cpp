// Exact checks for the square-cofactor harmonic centre. No floating-point arithmetic.
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <stdexcept>
#include <vector>

using Z = mpz_class;
static Z mod(const Z& a,const Z& m) {
  Z b; mpz_mod(b.get_mpz_t(),a.get_mpz_t(),m.get_mpz_t()); return b;
}
static Z inv(const Z& a,const Z& m) {
  Z b; if (!mpz_invert(b.get_mpz_t(),a.get_mpz_t(),m.get_mpz_t()))
    throw std::runtime_error("inverse of nonunit"); return b;
}
static bool prime(unsigned p) {
  if (p<2) return false;
  for (unsigned d=2; d<=p/d; ++d) if (p%d==0) return false;
  return true;
}
struct Series {
  unsigned p,T;
  std::vector<Z> P, coef;
  std::vector<unsigned> val, last;
  std::vector<std::vector<Z>> tail;
  // B(M) is the even antiderivative of the centred odd full-row polynomial.
  // The triangular solve can lose v_p(T!) digits, padded in advance.
  explicit Series(unsigned p,unsigned T): p(p),T(T),coef(T+1),val(T+1),last(T+1),
                                            tail(p,std::vector<Z>(T)) {
    if (!prime(p) || p<5 || T<4) throw std::runtime_error("need 5<=prime p and 4<=T");
    unsigned L=T;
    for (unsigned z=T/p;z;z/=p) L+=z;
    P.assign(L+1,1);
    for (unsigned k=1;k<=L;++k) P[k]=P[k-1]*p;
    for (unsigned r=1;r<p;++r) {
      Z u=inv(Z(r),P[T]), z=u;
      for (unsigned k=0;k<T;++k) {
        tail[r][k]=mod(tail[r-1][k]+z,P[T-k]);
        z=mod(z*u,P[T-k]);
      }
    }
    std::vector<Z> row(T);
    // Pair j and p-j: 1/(z+w)+1/(z-w)=-2 sum z^(2h+1)/w^(2h+2).
    // z=p(M+1/2), w=j-p/2.  Expand (2M+1)^k and use w=(2j-p)/2.
    std::vector<Z> powers(T);
    for (unsigned j=1;j<=p/2;++j) {
      Z u=inv(Z(2*j)-p,P[L]),u2=mod(u*u,P[L-1]),v=u2;
      for (unsigned k=1;k<T;k+=2) {
        powers[k]=mod(powers[k]+v,P[L-k]);
        if (k+2<T) v=mod(v*u2,P[L-k-2]);
      }
    }
    for (unsigned k=1;k<T;k+=2) {
      Z a=mod(-4*P[k]*powers[k],P[L]),bc=1;
      for (unsigned d=0;d<=k;++d) {
        row[d]=mod(row[d]+a*(bc<<d),P[L]);
        bc=bc*(k-d)/(d+1);
      }
    }
    // Delta M^k = sum_{d<k} binom(k,d) M^d.
    // By reflection symmetry all odd coefficients of the antiderivative vanish.
    unsigned prec=L;
    for (unsigned k=T;k>=1;--k) {
      unsigned u=k,v=0;
      while (u%p==0) {u/=p; ++v;}
      prec-=v;
      assert(mpz_divisible_p(row[k-1].get_mpz_t(),P[v].get_mpz_t()));
      coef[k]=mod((row[k-1]/P[v])*inv(Z(u),P[prec]),P[prec]);
      if ((k&1) && coef[k]!=0) throw std::runtime_error("non-even antiderivative");
      Z b=k;
      for (unsigned d=k-1;d>0;--d) {
        b=b*d/(k-d+1);
        row[d-1]=mod(row[d-1]-coef[k]*b,P[prec]);
      }
    }
    assert(prec==T);
    for (unsigned k=2;k<=T;k+=2) {
      val[k]=k-1-k/(p-1);
      assert(mpz_divisible_p(coef[k].get_mpz_t(),P[val[k]].get_mpz_t()));
      coef[k]=mod(coef[k],P[T])/P[val[k]];
    }
    for (unsigned t=1,k=0;t<=T;++t) {
      while (k+2<=T && val[k+2]<t) k+=2;
      last[t]=k;
    }
  }
  Z block(const Z& m,unsigned t) const {
    Z z=0,u=mod(m*m,P[t]);
    for (unsigned k=last[t];k>=2;k-=2) {
      z=mod(z+coef[k],P[t-val[k]]);
      z=z*u*P[val[k]-val[k-2]];
    }
    return mod(z,P[t]);
  }
  Z partial(const Z& m,unsigned r,unsigned t) const {
    Z z=0,u=-mod(m,P[t]);
    for (unsigned j=t;j>0;--j) z=mod(tail[r][j-1]+p*u*z,P[t-j+1]);
    return z;
  }
};
static Z directly(const Z& n,unsigned p,const Z& modulus) {
  Z s=0;
  for (Z i=1;i<=n;++i) if (!mpz_divisible_ui_p(i.get_mpz_t(),p)) s+=inv(i,modulus);
  return mod(s,modulus);
}
static void check_small() {
  unsigned rows=0;
  for (unsigned p: {5,7,11,13,19}) {
    Series a(p,p-1);
    for (unsigned t=1;t<p;++t)
      for (unsigned m=0;m<=14;++m)
        for (unsigned r=0;r<p;++r) {
          Z expected=directly(Z(p)*m+r,p,a.P[t]);
          assert(mod(a.block(Z(m),t)+a.partial(Z(m),r,t),a.P[t])==expected);
          assert(a.block(Z(m),t)==a.block(-Z(m),t));
          // Independent two-adic-free pairing identity, with no truncation.
          unsigned b=std::min(r,p-1-r);
          Z ksum=0;
          for (unsigned j=b+1;j<=p/2;++j)
            ksum+=inv((Z(p)*m+j)*(Z(p)*(m+1)-j),a.P[t]);
          assert(mod(a.partial(m,p-1-b,t)-a.partial(m,b,t),a.P[t])
                 ==mod(Z(p)*(2*m+1)*ksum,a.P[t]));
          ++rows;
        }
  }
  for (unsigned p: {5,7,11}) {
    Series a(p,3*p+2);
    for (unsigned m=0;m<=15;++m) {
      assert(a.block(Z(m),a.T)==directly(Z(p)*m,p,a.P[a.T]));
      assert(a.block(Z(m),a.T)==a.block(-Z(m),a.T));
      ++rows;
    }
  }
  std::cout << "direct exact checks=" << rows << std::endl;
}
struct Node { Z n,h; };
int main(int argc,char**argv) {
  if (argc==1) { check_small(); return 0; }
  if (argc!=3) return 2;
  unsigned p=std::stoul(argv[1]),T=std::stoul(argv[2]);
  Series a(p,T);
  std::vector<std::vector<unsigned>> bucket(p);
  std::vector<Node> v;
  for (unsigned r=0;r<p;++r) {
    const auto& h=a.tail[r][0];
    unsigned h0=mpz_fdiv_ui(h.get_mpz_t(),p);
    bucket[h0].push_back(r);
    if (r>0 && !h0) v.push_back({Z(r),h});
  }
  unsigned long rows=0,depth2=0,depth3=0,oddSquares=0;
  Z high=0;
  unsigned level=1;
  while (!v.empty() && level+2<=T) {
    const unsigned t=T-level;
    std::vector<Node> next;
    for (auto& [n,h]:v) {
      if (n>high) high=n;
      assert(mpz_divisible_ui_p(h.get_mpz_t(),p));
      ++rows;
      const bool s2=mpz_divisible_p(h.get_mpz_t(),a.P[2].get_mpz_t());
      const bool s3=mpz_divisible_p(h.get_mpz_t(),a.P[3].get_mpz_t());
      depth2+=s2; depth3+=s3;
      if (mpz_odd_p(n.get_mpz_t()) && mpz_perfect_square_p(n.get_mpz_t())) {
        ++oddSquares;
        std::cout << "square p="<<p<<" n="<<n<<" depth>=2 "<<s2
                  << " depth>=3 "<<s3<<" p-free="<<!mpz_divisible_ui_p(n.get_mpz_t(),p)<<std::endl;
      }
      Z d=h/p;
      const auto& b=bucket[(p-mpz_fdiv_ui(d.get_mpz_t(),p))%p];
      if (b.empty()) continue;
      Z head=mod(d+a.block(n,t),a.P[t]);
      for (unsigned r:b) {
        Z c=mod(head+a.partial(n,r,t),a.P[t]);
        assert(mpz_divisible_ui_p(c.get_mpz_t(),p));
        next.push_back({n*p+r,std::move(c)});
      }
    }
    if (level%25==0) std::cout<<"checkpoint p="<<p<<" level="<<level<<" total="<<rows<<" frontier="<<next.size()<<" depth2="<<depth2<<std::endl;
    ++level; v.swap(next);
  }
  std::cout << "p="<<p<<" T="<<T<<" classified_levels="<<level-1<<" positive="<<rows
            <<" count_v>=2="<<depth2<<" count_v>=3="<<depth3<<" odd_squares="<<oddSquares
            <<" next_frontier="<<v.size()<<" max="<<high<<std::endl;
}
