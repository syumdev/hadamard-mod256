// Reuse the exact uploaded mhcheck.cpp arithmetic; add a low-memory packed reader.
#define main mhcheck_original_main
#include "mhcheck.cpp"
#undef main
#include <limits>
int main(int argc,char** argv) {
 try {
  if(argc!=5) bad("usage: packed_check N ROWS.packed THREADS REPORT.json");
  size_t n=std::stoull(argv[1]); unsigned T=std::max(1,std::stoi(argv[3]));
  if(n==0 || n>1000000) bad("invalid order");
  size_t stride=(n+63)/64, bytes=(n+7)/8;
  std::ifstream f(argv[2],std::ios::binary);if(!f)bad("cannot open packed rows");
  std::vector<uint64_t> W(n*stride,0), WT(n*stride,0);
  std::vector<unsigned char> buf(bytes);
  for(size_t i=0;i<n;++i){
   if(!f.read(reinterpret_cast<char*>(buf.data()),bytes))bad("truncated packed rows");
   if(n%8 && (buf.back()>>(n%8)))bad("nonzero padding bits");
   for(size_t j=0;j<bytes;++j) W[i*stride+j/8]|=uint64_t(buf[j])<<(8*(j%8));
  }
  if(f.peek()!=std::ifstream::traits_type::eof())bad("extra packed data");
  // Form the transpose of the actual rows; do not trust a separate columns file.
  for(size_t ib=0;ib<n;ib+=64) for(size_t jb=0;jb<n;jb+=64)
   for(size_t i=ib;i<std::min(n,ib+64);++i){
    uint64_t v=W[i*stride+jb/64];
    while(v){unsigned bit=std::countr_zero(v);size_t j=jb+bit;if(j>=n)bad("invalid padding");WT[j*stride+i/64]|=uint64_t(1)<<(i%64);v&=v-1;}
   }
  std::vector<int64_t> ms={256};
  Side a=check_side(W,n,stride,ms,5,T),b=check_side(WT,n,stride,ms,5,T);
  uint64_t expected=uint64_t(n)*(n-1)/2;
  if(a.pairs!=expected||b.pairs!=expected)bad("incomplete pair count");
  bool ok=!a.mods[0].fails&&!b.mods[0].fails;
  std::ofstream out(argv[4]);if(!out)bad("cannot write report");
  out<<"{\"engine\":\"mhcheck.cpp/packed_adapter\",\"n\":"<<n<<",\"moduli\":[256],\"rows\":"<<side_json(a,n,true)<<",\"columns\":"<<side_json(b,n,true)<<",\"pass\":"<<(ok?"true":"false")<<"}\n";
  std::cout<<n<<": "<<(ok?"PASS":"FAIL")<<" rows gcd="<<a.gcd<<" cols gcd="<<b.gcd<<"\n";
  return ok?0:1;
 }catch(const Malformed&e){std::cerr<<e.msg<<'\n';return 2;}catch(const std::exception&e){std::cerr<<e.what()<<'\n';return 2;}
}
