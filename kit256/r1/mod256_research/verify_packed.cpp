// Exact row-pair verification of the packed binary matrix format from verify.py.
// Usage: ./verify_packed ORDER MODULUS FILE ; bit 1 means -1, little bit order.
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
int main(int argc,char**argv){
 if(argc!=4){std::cerr<<"usage: verify_packed ORDER MODULUS FILE\n";return 2;}
 const uint64_t n=std::stoull(argv[1]),mod=std::stoull(argv[2]);
 if(!n||!mod||n>1000000)return 2;
 const size_t bytes=(n+7)/8,words=(n+63)/64;
 std::ifstream f(argv[3],std::ios::binary);if(!f)return 2;
 std::vector<uint64_t> x(n*words);std::vector<unsigned char> row(bytes);
 for(uint64_t i=0;i<n;i++){
   if(!f.read(reinterpret_cast<char*>(row.data()),bytes)){std::cerr<<"truncated\n";return 2;}
   if(n%8 && (row.back()>>(n%8))){std::cerr<<"nonzero padding\n";return 2;}
   for(size_t j=0;j<bytes;j++)x[i*words+j/8]|=uint64_t(row[j])<<(8*(j%8));
 }
 if(f.peek()!=std::char_traits<char>::eof()){std::cerr<<"trailing bytes\n";return 2;}
 uint64_t total=0;
 for(uint64_t i=0;i<n;i++)for(uint64_t j=0;j<i;j++){
   uint64_t d=0;for(size_t k=0;k<words;k++)d+=std::popcount(x[i*words+k]^x[j*words+k]);
   int64_t dot=int64_t(n)-2*int64_t(d);
   if(dot%int64_t(mod)){std::cerr<<"FAIL "<<i<<","<<j<<" dot="<<dot<<"\n";return 1;}
   ++total;
 }
 if(total!=n*(n-1)/2)return 2;
 std::cout<<"FULL PASS "<<n<<" mod "<<mod<<" "<<argv[3]<<" pairs="<<total<<"\n";
}
