// Independent cyclotomic descent that does not multiply by a dense cubic root
#include <array>
// during wraparound. The baseline supplies controlled prime/root routines.
#define YAMAMURA_CONDUCTOR243_MAIN conductor243_base_main
#include "check_conductor243_blocked.cpp"

struct Cyclotomic {
  const Z& mod;
  const U h;
  const U cap;

  Z centered(Z a)const{
    bool neg=a<0;
    if(neg)a=-a;
    if(a>=mod)a=reduce(std::move(a),mod);
    if(2*a>mod)a-=mod;
    if(neg)a=-a;
    return a;
  }

  void deposit(V& o,U k,const Z& a,std::vector<bool>& touched)const{
    k%=3*h;
    if(k<2*h){
      o[k]+=a;
      touched[k]=true;
    }else{
      o[k-h]-=a;
      o[k-2*h]-=a;
      touched[k-h]=touched[k-2*h]=true;
    }
  }

  void normalize(V& o,const std::vector<bool>& touched)const{
    for(U j=0;j<2*h;j++)if(touched[j])o[j]=centered(std::move(o[j]));
  }

  V shift(V a,U offset)const{
    V o(2*h);
    std::vector<bool> touched(o.size());
    for(U i=0;i<a.size();i++)deposit(o,i+offset,a[i],touched);
    normalize(o,touched);
    return o;
  }

  V mul_direct(const V& a,const V& b)const{
    const U d=2*h,w=std::min(d,cap),nb=(d+w-1)/w;
    check(a.size()==d&&b.size()==d,"cyclotomic vector width");
    U ma=0,mb=0,extra=3;
    for(U j=0;j<d;j++){
      ma=std::max<U>(ma,mpz_sizeinbase(a[j].get_mpz_t(),2));
      mb=std::max<U>(mb,mpz_sizeinbase(b[j].get_mpz_t(),2));
    }
    for(U e=w;e;e>>=1)extra++;
    const U pitch=(ma+mb+extra+GMP_NUMB_BITS-1)/GMP_NUMB_BITS;
    const U width=pitch*GMP_NUMB_BITS;
    Z base,half;
    mpz_setbit(base.get_mpz_t(),width);
    mpz_setbit(half.get_mpz_t(),width-1);
    const auto pack=[&](const V& v,U start,U count){
      Z r;
      for(U k=start+count;k-->start;){
        mpz_mul_2exp(r.get_mpz_t(),r.get_mpz_t(),width);
        r+=v[k];
      }
      return r;
    };
    V o(d);
    const bool square=a.data()==b.data();
    for(U s=0;s<2*nb-1;s++){
      std::vector<bool> touched(d);
      for(U i=0;i<nb&&i<=s;i++){
        U j=s-i;
        if(j>=nb||(square&&j<i))continue;
        U ai=std::min(w,d-i*w),bj=std::min(w,d-j*w);
        const Z A=pack(a,i*w,ai);
        const Z packed=square&&i==j?A*A:A*pack(b,j*w,bj);
        const bool neg=packed<0;
        const U num=mpz_size(packed.get_mpz_t());
        const mp_limb_t* raw=mpz_limbs_read(packed.get_mpz_t());
        check(num<=(ai+bj-1)*pitch,"balanced product width");
        unsigned carry=0;
        for(U l=0;l<ai+bj-1;l++){
          Z lane;
          if(l*pitch<num){
            const U length=std::min(pitch,num-l*pitch);
            auto* dest=mpz_limbs_write(lane.get_mpz_t(),length);
            std::memcpy(dest,raw+l*pitch,length*sizeof(mp_limb_t));
            mpz_limbs_finish(lane.get_mpz_t(),length);
          }
          lane+=carry;
          carry=lane>=half;
          if(carry)lane-=base;
          if(neg)lane=-lane;
          if(square&&i!=j)lane*=2;
          deposit(o,s*w+l,lane,touched);
        }
        check(carry==0,"balanced convolution left over carry");
      }
      normalize(o,touched);
    }
    return o;
  }
  V mul(const V& a,const V& b)const{
    const U d=2*h,w=std::min(h,cap),nb=(h+w-1)/w;
    check(a.size()==d&&b.size()==d,"cyclotomic vector width");
    U ma=0,mb=0,extra=5;  // two added bits bound the two mixed-block sums
    for(U i=0;i<d;i++){
      ma=std::max<U>(ma,mpz_sizeinbase(a[i].get_mpz_t(),2));
      mb=std::max<U>(mb,mpz_sizeinbase(b[i].get_mpz_t(),2));
    }
    for(U e=w;e;e>>=1)extra++;
    const U pitch=(ma+mb+extra+GMP_NUMB_BITS-1)/GMP_NUMB_BITS;
    const U width=pitch*GMP_NUMB_BITS;
    Z base,half;mpz_setbit(base.get_mpz_t(),width);mpz_setbit(half.get_mpz_t(),width-1);
    const auto pack=[&](const V& v,U part,U start,U count){
      Z r;
      for(U k=start+count;k-->start;){
        mpz_mul_2exp(r.get_mpz_t(),r.get_mpz_t(),width);
        if(part!=1)r+=v[k];
        if(part!=0)r+=v[k+h];
      }
      return r;
    };
    V o(d);
    const bool square=a.data()==b.data();
    for(U s=0;s<2*nb-1;s++){
      std::vector<bool> touched(d);
      for(U part=0;part<3;part++)for(U i=0;i<nb&&i<=s;i++){
        const U j=s-i;
        if(j>=nb||(square&&j<i))continue;
        const U ai=std::min(w,h-i*w),bj=std::min(w,h-j*w);
        const Z A=pack(a,part,i*w,ai);
        const Z packed=square&&i==j?A*A:A*pack(b,part,j*w,bj);
        const bool neg=packed<0;
        const U num=mpz_size(packed.get_mpz_t());
        const mp_limb_t* raw=mpz_limbs_read(packed.get_mpz_t());
        check(num<=(ai+bj-1)*pitch,"three-product block width");
        unsigned carry=0;
        for(U l=0;l<ai+bj-1;l++){
          Z lane;
          if(l*pitch<num){
            const U length=std::min(pitch,num-l*pitch);
            auto* dest=mpz_limbs_write(lane.get_mpz_t(),length);
            std::memcpy(dest,raw+l*pitch,length*sizeof(mp_limb_t));
            mpz_limbs_finish(lane.get_mpz_t(),length);
          }
          lane+=carry;
          carry=lane>=half;
          if(carry)lane-=base;
          if(neg)lane=-lane;
          if(square&&i!=j)lane*=2;
          const U k=s*w+l;
          // y=X^h, y^2+y+1=0. If P0=A0B0, P1=A1B1, M=(A0+A1)(B0+B1),
          // then the actual product is (P0-P1) + y*(M-P0-2*P1).
          if(part==0){deposit(o,k,lane,touched);deposit(o,k+h,-lane,touched);}
          else if(part==1){deposit(o,k,-lane,touched);deposit(o,k+h,-2*lane,touched);}
          else deposit(o,k+h,lane,touched);
        }
        check(carry==0,"three-product block left over carry");
      }
      normalize(o,touched);
    }
    return o;
  }

};

static Z entire_norm(V a,const Z& mod,U cap,bool verbose){
  while(a.size()>2){
    const U d=a.size(),h=d/6;
    check(h>0&&d==6*h,"exact cubic degree");
    Cyclotomic ring{mod,h,cap};
    if(verbose)std::cout<<"unsplit level "<<3*d/2<<" -> "<<3*h<<std::endl;
    std::array<V,3> pieces;
    for(auto& x:pieces)x.resize(2*h);
    for(U i=0;i<d;i++)pieces[i%3][i/3]=std::move(a[i]);
    V o=ring.shift(ring.mul(ring.mul(pieces[0],pieces[1]),pieces[2]),1);
    for(Z& v:o)v=ring.centered(-3*v);
    if(verbose)std::cout<<"  mixed term done"<<std::endl;
    for(U j=0;j<3;j++){
      auto& x=pieces[j];
      V term=ring.shift(ring.mul(ring.mul(x,x),x),j);
      V().swap(x);
      for(U i=0;i<o.size();i++)o[i]=ring.centered(o[i]+term[i]);
      if(verbose)std::cout<<"  cube "<<j<<" done"<<std::endl;
    }
    a=std::move(o);
    struct rusage u{};
    if(verbose&&getrusage(RUSAGE_SELF,&u)==0)std::cout<<"  peak resident KiB="<<u.ru_maxrss<<std::endl;
  }
  check(a.size()==2,"final quadratic coordinates");
  return reduce(a[0]*a[0]-a[0]*a[1]+a[1]*a[1],mod);
}

static Z full_field(const V& coeff,U p){
  const U d=coeff.size(),r=root(p,d);
  U want=1;
  for(U j=1;j<d;j++)if(j%3){
    U x=power(r,j,p),v=0;
    for(U k=d;k-->0;)v=(v*x+mpz_fdiv_ui(coeff[k].get_mpz_t(),p))%p;
    want=want*v%p;
  }
  return Z(want);
}

static V compress_cyclo(const V& coeff,const Z& mod){
  const U h=coeff.size()/3;
  Cyclotomic ring{mod,h,1};
  V a(2*h);
  for(U j=0;j<2*h;j++)a[j]=ring.centered(coeff[j]-coeff[2*h+j%h]);
  return a;
}

static void unsplit_controls(){
  U count=0,leaf_pairs=0;
  for(U d:{3UL,9UL,27UL,81UL,243UL}){
    U p=d+1;while(!prime(p))p+=d;
    U q=p+d;while(!prime(q))q+=d;
    const Z mod=p*q;
    for(U w:{1UL,4UL,7UL,9UL,27UL}){
      Cyclotomic ring{mod,d/3,w};
      for(U j=0;j<4;j++){
        V a(2*d/3),b(2*d/3);
        for(U i=0;i<a.size();i++){
          a[i]=ring.centered(Z(long((i*i*137+i*419+j*31)%2741)-1370));
          b[i]=ring.centered(Z(long((i*i*41+i*17+j*137)%3989)-1994));
        }
        check(ring.mul(a,b)==ring.mul_direct(a,b),"three-product vs direct centered leaf");
        check(ring.mul(a,a)==ring.mul_direct(a,a),"three-product square vs direct centered leaf");
        leaf_pairs+=2;
      }
    }
    for(U w:{1UL,4UL,7UL,9UL,27UL})for(U j=0;j<6;j++){
      V a(d);
      for(U i=0;i<d;i++)a[i]=Z(long((i*i*137+i*419+j*31)%2741)-1370);
      const Z got=entire_norm(compress_cyclo(a,mod),mod,w,false);
      check(got%p==full_field(a,p)&&got%q==full_field(a,q),"unsplit norm versus direct roots");
      count+=2;
    }
  }
  std::cout<<count<<" independent primitive-root norm controls and "<<leaf_pairs<<" exact leaf comparisons passed"<<std::endl;
}
static V read_cyclo(const char* path,const Z& mod){
  U n,d;FILE* f=openfold(path,n,d);
  const U h=d/3;
  const Cyclotomic ring{mod,h,1};
  V a(2*h);
  for(Z& x:a)check(mpz_inp_raw(x.get_mpz_t(),f)>0,"read head of cyclotomic fold");
  Z x;
  for(U i=0;i<h;i++){
    check(mpz_inp_raw(x.get_mpz_t(),f)>0,"read tail of cyclotomic fold");
    a[i]=ring.centered(a[i]-x);
    a[i+h]=ring.centered(a[i+h]-x);
  }
  closefold(f);
  return a;
}

static void actual_unsplit_controls(const char* path){
  for(U p:{26047171UL,26049601UL,26053003UL}){
    U n,d; FILE* f=openfold(path,n,d);
    V residues(d);
    Z x;
    for(Z& v:residues){
      check(mpz_inp_raw(x.get_mpz_t(),f)>0,"read independent primitive-root input");
      v=mpz_fdiv_ui(x.get_mpz_t(),p);
    }
    closefold(f);
    const Z mod=p,expected=full_field(residues,p);
    const V reduced=read_cyclo(path,mod);
    for(U w:{3UL,7UL,13UL})
      check(entire_norm(reduced,mod,w,false)==expected,"actual 243 unsplit norm versus roots");
    std::cout<<"actual fold: unsplit/direct primitive-root agreement at "<<p<<std::endl;
  }
}

static void benchmark_blocks(U bits){
  check(bits>=64&&bits<=8000000,"synthetic benchmark bit bound");
  Z mod;
  mpz_setbit(mod.get_mpz_t(),bits);
  mod-=165;
  gmp_randclass rng(gmp_randinit_mt);
  rng.seed(24327);
  const Cyclotomic ring{mod,27,7};
  V a(54),b(54);
  for(U i=0;i<a.size();i++){
    a[i]=ring.centered(Z(rng.get_z_range(mod)));
    b[i]=ring.centered(Z(rng.get_z_range(mod)));
  }
  using Clock=std::chrono::steady_clock;
  for(bool square:{false,true}){
    const V& other=square?a:b;
    auto t0=Clock::now();
    const V x=ring.mul_direct(a,other);
    auto t1=Clock::now();
    const V y=ring.mul(a,other);
    auto t2=Clock::now();
    check(x==y,"large synthetic exact block check");
    std::cout<<(square?"square":"product")<<" mod bits="<<bits<<" direct="
             <<std::chrono::duration<double>(t1-t0).count()<<" s three-product="
             <<std::chrono::duration<double>(t2-t1).count()<<" s identical"<<std::endl;
  }
}
int main(int argc,char**argv){
  if(argc==3&&std::string(argv[1])=="--bench-blocks"){benchmark_blocks(std::stoul(argv[2]));return 0;}
  if(argc==3&&std::string(argv[1])=="--check-fold"){actual_unsplit_controls(argv[2]);return 0;}
  if(argc==2&&std::string(argv[1])=="--control"){unsplit_controls();return 0;}
  check(argc==4||argc==5,"usage: unsplit243 U FOLD243 lanes [--fast]");
  const Z U0=readone(argv[1]);
  const U cap=std::stoul(argv[3]);
  check(U0>1&&cap>=1&&cap<=27,"unsplit modulus / block width");
  std::unique_ptr<FixedReciprocal> fast;
  if(argc==5){
    check(std::string(argv[4])=="--fast","unsplit reciprocal flag");
    fast=std::make_unique<FixedReciprocal>(U0);fast_reduction=fast.get();
  }
  const Z r=entire_norm(read_cyclo(argv[2],U0),U0,cap,true);
  const Z g=gcd(r,U0);
  std::cout<<"full unsplit conductor 243 gcd_bits="<<mpz_sizeinbase(g.get_mpz_t(),2)<<(g==1?" UNIT":" NONUNIT")<<std::endl;
}
