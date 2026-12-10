// Restartable conductor-243 norm: includes the pinned baseline replay for
// its ring implementation and independent controls.
#define YAMAMURA_CONDUCTOR243_MAIN conductor243_basic_main
#include "check_conductor243_blocked.cpp"

// Included by the conductor replay after Ring and the finite-field controls.
#include <array>
#include <filesystem>
#include <fcntl.h>
#include <openssl/evp.h>
#include <sys/file.h>
#include <unistd.h>

struct CloseFile { void operator()(FILE* f)const { std::fclose(f); } };
using File = std::unique_ptr<FILE,CloseFile>;
using Hash = std::array<unsigned char,32>;

static Hash sha_prefix(FILE* f, std::uintmax_t n) {
  check(std::fseek(f,0,SEEK_SET)==0,"seek SHA input");
  std::unique_ptr<EVP_MD_CTX,decltype(&EVP_MD_CTX_free)> ctx(EVP_MD_CTX_new(),EVP_MD_CTX_free);
  check(ctx && EVP_DigestInit_ex(ctx.get(),EVP_sha256(),nullptr)==1,"SHA init");
  std::vector<unsigned char> block(1UL<<20);
  while(n){
    U m=std::min<std::uintmax_t>(n,block.size());
    check(std::fread(block.data(),1,m,f)==m,"truncated hash input");
    check(EVP_DigestUpdate(ctx.get(),block.data(),m)==1,"SHA update");
    n-=m;
  }
  Hash h{}; unsigned length=0;
  check(EVP_DigestFinal_ex(ctx.get(),h.data(),&length)==1&&length==h.size(),"SHA final");
  return h;
}

static std::string hex(const Hash& h){
  const char* dig="0123456789abcdef";
  std::string s;
  for(unsigned char c:h){s+=dig[c>>4];s+=dig[c&15];}
  return s;
}
static std::string file_hash(const std::string& path){
  File f(std::fopen(path.c_str(),"rb"));
  check(bool(f),"open bound input");
  return hex(sha_prefix(f.get(),std::filesystem::file_size(path)));
}

struct TermState {
  U d=0, next=0;
  std::array<V,3> coeff;
  V acc;

  static TermState start(V x) {
    TermState s;s.d=x.size();
    if(s.d==1){s.acc=std::move(x);return s;}
    check(s.d>1&&s.d%3==0,"input tower width");
    for(V& c:s.coeff)c.resize(s.d/3);
    for(U i=0;i<s.d;i++)s.coeff[i%3][i/3]=std::move(x[i]);
    return s;
  }
  bool done()const {return d==1;}
  void step(const Ring& ring){
    check(!done()&&next<4,"valid cubic term index");
    if(next==0){
      acc=ring.shift(ring.mul(ring.mul(coeff[0],coeff[1]),coeff[2]),1);
      for(Z& v:acc)v=reduce(-3*v,ring.U0);
    }else{
      V& a=coeff[next-1];
      V term=ring.shift(ring.mul(ring.mul(a,a),a),next-1);
      V().swap(a); // this coefficient block will never be read again
      for(U i=0;i<acc.size();i++)acc[i]=reduce(acc[i]+term[i],ring.U0);
    }
    if(++next==4)*this=start(std::move(acc));
  }
};

struct TermJournal{
  std::string path, context;
  const Z& modulus;
  static U columns(U d,U next,U j){
    if(d==1)return j==3?1:0;
    if(j==3)return next?d/3:0;
    return next<=j+1?d/3:0;
  }
  void validate(const TermState& s)const{
    check((s.d==81||s.d==27||s.d==9||s.d==3||s.d==1)&&s.next<4&&
           (s.d!=1||s.next==0),"invalid journal stage");
    for(U j=0;j<4;j++){
      const auto& v=j==3?s.acc:s.coeff[j];
      check(v.size()==columns(s.d,s.next,j),"invalid journal vector length");
      for(const Z& x:v)check(x>=0&&x<modulus,"invalid journal residue");
    }
  }
  void write(const TermState& s)const{
    validate(s);
    std::string tmp=path+".tmp.XXXXXX";
    int fd=mkstemp(tmp.data());
    check(fd>=0,"create atomic journal temporary");
    try{
      File f(fdopen(fd,"w+b"));
      if(!f){close(fd);throw std::runtime_error("open journal temporary");}
      check(std::fprintf(f.get(),"YAMACUB-1 %s %lu %lu\n",context.c_str(),s.d,s.next)>0,"journal header");
      for(U j=0;j<4;j++)for(const Z& x:j==3?s.acc:s.coeff[j])
        check(mpz_out_raw(f.get(),x.get_mpz_t())>0,"write journal coefficient");
      check(std::fflush(f.get())==0,"flush journal data");
      const long n=std::ftell(f.get());
      check(n>=0,"journal data length");
      const auto h=sha_prefix(f.get(),n);
      check(std::fseek(f.get(),n,SEEK_SET)==0&&std::fwrite(h.data(),1,h.size(),f.get())==h.size()
            &&std::fflush(f.get())==0&&fsync(fd)==0,"durable journal digest");
      FILE* stream=f.release();
      check(std::fclose(stream)==0,"close journal");
      check(std::rename(tmp.c_str(),path.c_str())==0,"atomic journal replacement");
      auto parent=std::filesystem::path(path).parent_path();
      if(parent.empty())parent=".";
      int dir=open(parent.c_str(),O_RDONLY|O_DIRECTORY);
      check(dir>=0,"open journal directory");
      bool ok=fsync(dir)==0; close(dir);
      check(ok,"persist journal replacement");
    }catch(...){std::remove(tmp.c_str());throw;}
  }
  TermState read()const{
    File f(std::fopen(path.c_str(),"rb"));
    check(bool(f),"open journal");
    const auto total=std::filesystem::file_size(path);
    const U max_raw=(mpz_sizeinbase(modulus.get_mpz_t(),2)+7)/8;
    check(total>32&&total<=512+120*(max_raw+4),"invalid journal file size");
    const auto expected=sha_prefix(f.get(),total-32);
    Hash actual{};
    check(std::fread(actual.data(),1,actual.size(),f.get())==actual.size()&&expected==actual,
          "journal digest mismatch");
    check(std::fseek(f.get(),0,SEEK_SET)==0,"rewind journal");
    char magic[16]{},identity[144]{};
    TermState s;
    check(std::fscanf(f.get(),"%15s %143s %lu %lu",magic,identity,&s.d,&s.next)==4&&std::fgetc(f.get())=='\n'
          &&std::string(magic)=="YAMACUB-1"&&identity==context,"journal input or branch mismatch");
    check((s.d==81||s.d==27||s.d==9||s.d==3||s.d==1)&&s.next<4&&
          (s.d!=1||s.next==0),"invalid journal stage");
    for(U j=0;j<4;j++){
      auto& v=j==3?s.acc:s.coeff[j];v.resize(columns(s.d,s.next,j));
      for(Z& x:v){
        std::array<unsigned char,4> h{};
        check(std::fread(h.data(),1,4,f.get())==4,"read raw coefficient boundary");
        U n=(U(h[0])<<24)|(U(h[1])<<16)|(U(h[2])<<8)|U(h[3]);
        check(n<=max_raw&&std::fseek(f.get(),-4,SEEK_CUR)==0&&mpz_inp_raw(x.get_mpz_t(),f.get())>0,
              "journal raw coefficient limit");
      }
    }
    check(std::ftell(f.get())>=0&&std::uintmax_t(std::ftell(f.get()))==total-32,"unexpected journal payload length");
    validate(s);return s;
  }
};

struct JournalLock{
  int fd=-1;
  explicit JournalLock(const std::string& p){
    fd=open((p+".lock").c_str(),O_RDWR|O_CREAT|O_NOFOLLOW,0600);
    check(fd>=0,"open journal lock");
    if(flock(fd,LOCK_EX|LOCK_NB)!=0){close(fd);fd=-1;throw std::runtime_error("journal already in use");}
  }
  ~JournalLock(){if(fd>=0)close(fd);}
  JournalLock(const JournalLock&)=delete;
  JournalLock& operator=(const JournalLock&)=delete;
};

static bool rejects(const TermJournal& j,const std::string& why){
  try{j.read();}
  catch(const std::runtime_error& e){return std::string(e.what())==why;}
  return false;
}

static void checkpoint_controls(){
  std::array<char,64> temp{};
  std::strcpy(temp.data(),"/tmp/yamacub-check-XXXXXX");
  check(mkdtemp(temp.data())!=nullptr,"create control directory");
  const std::filesystem::path p=temp.data();
  U comparisons=0,reopens=0;
  try{
    for(U d:{3UL,9UL,27UL,81UL,243UL}){
      U q=1+d;while(!prime(q))q+=d;
      const Z U0=q; const U r=root(q,d);
      for(U j:{1UL,2UL})for(U trial=0;trial<3;trial++){
        const Z z=power(r,d/3*j,q);
        V F(d); for(U i=0;i<d;i++)F[i]=Z(long((i*i*137+j*31+i*trial*419)%2741)-1370);
        V v(d/3);
        for(U i=0;i<v.size();i++)v[i]=reduce((F[i]-F[i+2*v.size()])+z*(F[i+v.size()]-F[i+2*v.size()]),U0);
        TermState s=TermState::start(std::move(v));
        const TermJournal journal{(p/"state").string(),"synthetic-A-1",U0};
        journal.write(s); s=journal.read(); reopens++;
        while(!s.done()){
          s.step(Ring{U0,z});
          journal.write(s); s=journal.read(); reopens++;
        }
        U want=1;
        for(U e=j;e<d;e+=3){
          U x=power(r,e,q),y=0;
          for(U k=d;k-->0;)y=(y*x+mpz_fdiv_ui(F[k].get_mpz_t(),q))%q;
          want=want*y%q;
        }
        check(s.acc[0]==want&&s.acc[0]==branch(F,z,U0),"resumed norm vs direct roots and ordinary descent");
        comparisons++;
      }
    }
    const Z m=99991;
    const auto path=(p/"state").string();
    check(rejects(TermJournal{path,"wrong",m},"journal input or branch mismatch"),
          "mismatched journal accepted");
    {
      File f(std::fopen(path.c_str(),"r+b"));
      check(bool(f)&&std::fseek(f.get(),-1,SEEK_END)==0,"seek control digest");
      const int octet=std::fgetc(f.get());
      check(octet!=EOF&&std::fseek(f.get(),-1,SEEK_END)==0&&std::fputc(octet^1,f.get())!=EOF
            &&std::fflush(f.get())==0,"corrupt control digest");
    }
    check(rejects(TermJournal{path,"synthetic-A-1",m},"journal digest mismatch"),
          "corrupted journal accepted");
    std::filesystem::resize_file(path,std::filesystem::file_size(path)-1);
    check(rejects(TermJournal{path,"synthetic-A-1",m},"journal digest mismatch"),
          "truncated journal accepted");
    {
      JournalLock lock(path);
      bool rejected=false;
      try{JournalLock competing(path);}
      catch(const std::runtime_error& e){rejected=std::string(e.what())=="journal already in use";}
      check(rejected,"concurrent journal writer accepted");
    }
    std::filesystem::remove_all(p);
  }catch(...){std::filesystem::remove_all(p);throw;}
  std::cout<<comparisons<<" root-product comparisons and "<<reopens<<" boundary reopens; "
           <<"wrong input, corrupt or truncated journal, and competing writer rejected"<<std::endl;
}

static void checkpoint_process_control(const std::string& path,U steps,U cap){
  check(steps<=16&&cap>=1&&cap<=27,"process control limits");
  lane_cap=cap;
  const Z mod=487;
  constexpr U d=243;
  check(prime(mod.get_ui()),"process control prime");
  const U r=root(mod.get_ui(),d);
  const Z z=power(r,d/3,mod.get_ui());
  U want=1;
  V F(d);
  for(U i=0;i<F.size();i++)F[i]=Z(long((i*i*137+i*419+23)%2741)-1370);
  for(U e=1;e<d;e+=3){
    U x=power(r,e,mod.get_ui()),y=0;
    for(U k=d;k-->0;)y=(y*x+mpz_fdiv_ui(F[k].get_mpz_t(),mod.get_ui()))%mod.get_ui();
    want=want*y%mod.get_ui();
  }
  const JournalLock lock(path);
  const TermJournal journal{path,"synthetic-process-A",mod};
  TermState s;
  if(std::filesystem::exists(path))s=journal.read();
  else{
    V a(d/3);
    for(U i=0;i<a.size();i++)a[i]=reduce((F[i]-F[i+2*a.size()])+z*(F[i+a.size()]-F[i+2*a.size()]),mod);
    s=TermState::start(std::move(a));journal.write(s);
  }
  for(U i=0;i<steps&&!s.done();i++){s.step(Ring{mod,z});journal.write(s);}
  if(s.done()){
    check(s.acc[0]==want,"restarted cross-process result vs direct roots");
    std::cout<<"DONE independent root product "<<want<<std::endl;
  }else{
    std::cout<<"PENDING "<<s.d<<" "<<s.next<<std::endl;
  }
}

int main(int argc,char**argv){
  if(argc==5&&std::string(argv[1])=="--check-journal-process"){checkpoint_process_control(argv[2],std::stoul(argv[3]),std::stoul(argv[4]));return 0;}
  if(argc==2&&std::string(argv[1])=="--check-journal"){checkpoint_controls();return 0;}
  if(argc==3&&std::string(argv[1])=="--check-fold"){actual_fold_controls(argv[2]);return 0;}
  if(argc==2&&std::string(argv[1])=="--control"){
    for(U cap:{1UL,7UL,14UL,27UL}){lane_cap=cap;controls();}
    return 0;
  }
  if(argc==3&&std::string(argv[1])=="--check-reciprocal"){
    reciprocal_control(readone(argv[2]));return 0;
  }
  check(argc>=4&&argc<=10,"usage: conductor243 U FOLD243 BRANCH [lanes] [--fast] [--journal PATH] [--steps N]");
  if(argc>=5)lane_cap=std::stoul(argv[4]);
  bool fast=false; std::string checkpoint;
  U budget=std::numeric_limits<U>::max();
  for(int i=5;i<argc;i++){
    const std::string arg=argv[i];
    if(arg=="--fast"&&!fast)fast=true;
    else if(arg=="--journal"&&checkpoint.empty()&&i+1<argc)checkpoint=argv[++i];
    else if(arg=="--steps"&&budget==std::numeric_limits<U>::max()&&i+1<argc){
      budget=std::stoul(argv[++i]);check(budget<=16,"step budget at most 16");
    }
    else check(false,"unknown or repeated replay option");
  }
  check(lane_cap>=1&&lane_cap<=27,"lane cap");
  const U which=std::stoul(argv[3]);
  check(which==1||which==2,"branch index");
  check(!checkpoint.empty()||budget==std::numeric_limits<U>::max(),"a step budget requires a journal");
  const auto U0=readone(argv[1]);
  check(U0>1&&power(mpz_fdiv_ui(U0.get_mpz_t(),7),3,7)==6,"pinned upper invariant");
  std::unique_ptr<FixedReciprocal> reciprocal;
  if(fast){
    reciprocal=std::make_unique<FixedReciprocal>(U0);
    fast_reduction=reciprocal.get();
  }
  auto z=canonical(argv[2],U0);
  if(which==2)z=reduce(-1-z,U0);
  std::cout<<"canonical cubic root; branch "<<which<<"; lane cap "<<lane_cap<<(fast?"; fixed reciprocal":"; GMP remainder")<<std::endl;
  Z value;
  if(checkpoint.empty())value=descent(stream_branch(argv[2],z,U0),Ring{U0,z},true);
  else{
    const JournalLock lock(checkpoint);
    const std::string id=file_hash(argv[1])+"-"+file_hash(argv[2])+"-"+std::to_string(which);
    const TermJournal journal{checkpoint,id,U0};
    TermState s;
    if(std::filesystem::exists(checkpoint)){
      s=journal.read();
      std::cout<<"resumed degree="<<s.d<<" next term="<<s.next<<std::endl;
    }else{
      s=TermState::start(stream_branch(argv[2],z,U0));
      journal.write(s);
    }
    for(U done=0;done<budget&&!s.done();done++){
      std::cout<<"degree="<<s.d<<" computing term="<<s.next<<std::endl;
      s.step(Ring{U0,z});
      journal.write(s);
      std::cout<<"checkpointed degree="<<s.d<<" next term="<<s.next<<std::endl;
    }
    if(!s.done()){
      std::cout<<"INCOMPLETE: no branch gcd yet"<<std::endl;
      return 0;
    }
    value=std::move(s.acc[0]);
  }
  const Z g=gcd(value,U0);
  std::cout<<"full conductor 243 branch "<<which<<" gcd_bits="<<mpz_sizeinbase(g.get_mpz_t(),2)
    <<(g==1?" UNIT":" NONUNIT")<<std::endl;
  struct rusage info{};
  if(getrusage(RUSAGE_SELF,&info)==0)
    std::cout<<"peak resident memory on Linux (KiB): "<<info.ru_maxrss<<std::endl;
}
