// Independent grammar translator. Does no search and shares no producer code.
// A semantic checker must still validate translated frames and canonical cuts.
#include <bits/stdc++.h>
using namespace std;
using U=uint64_t;
struct Reader{const vector<uint8_t>&b;size_t p=0;U read(unsigned n){if(n>b.size()-p)throw runtime_error("truncated field");U x=0;for(unsigned j=0;j<n;++j)x|=U(b[p++])<<(8*j);return x;}string magic(){string s;for(int j=0;j<4;++j)s+=char(read(1));return s;}};
static void var(vector<uint8_t>&b,U v){while(v>=128){b.push_back(uint8_t(v)|128);v>>=7;}b.push_back(uint8_t(v));}
static void le(ostream&o,U v,int n){for(int j=0;j<n;++j)o.put(char(v>>(8*j)));}
int main(int ac,char**av){try{
 if(ac!=4)throw runtime_error("usage: v3b1_translate CANONICAL_E.matrix INPUT OUTPUT");
 ifstream mf(av[1]);U m,k,n;if(!(mf>>m>>k>>n)||m<1||m>65536||n<1||n>65536)throw runtime_error("matrix dimensions outside V3B1");unsigned dw=m<=256?1:2;
 ifstream in(av[2],ios::binary);ofstream out(av[3],ios::binary);if(!in||!out)throw runtime_error("open");U frames=0,nodes=0,bytes=0;map<char,U>tags;map<char,U>maxima;
 while(in.peek()!=EOF){unsigned char h[8];in.read((char*)h,8);if(in.gcount()!=8)throw runtime_error("truncated frame length");U len=0;for(int j=0;j<8;++j)len|=U(h[j])<<(8*j);if(len<10||len>=U(1)<<31)throw runtime_error("frame size unsupported");vector<uint8_t>b(len);in.read((char*)b.data(),len);if(U(in.gcount())!=len)throw runtime_error("truncated frame");Reader r{b};if(r.magic()!="V3B1")throw runtime_error("bad V3B1 magic");vector<uint8_t>o{'T','L','1','B'};var(o,r.read(2));
 auto cols=[&](){U cnt=r.read(2);var(o,cnt);for(U j=0;j<cnt;++j){U c=r.read(2);if(c>=n)throw runtime_error("column out of range");var(o,c);}};cols();cols();
 auto det=[&](){U d=r.read(dw);if(d>=m)throw runtime_error("detector out of range");var(o,d);};
 while(r.p<r.b.size()){char t=r.read(1);o.push_back(t);++tags[t];++nodes;
  if(t=='B'||t=='K')det();
  else if(t=='E')var(o,r.read(2));
  else if(t=='W'||t=='Z'){}
  else if(t=='P'||t=='S'||t=='L'){U cnt=r.read(1);maxima[t]=max(maxima[t],cnt);var(o,cnt);for(U j=0;j<cnt;++j)det();
   if(t=='S'){U ns=r.read(2);maxima['s']=max(maxima['s'],ns);var(o,ns);for(U j=0;j<ns;++j){det();U ix=r.read(1);if(ix>=cnt)throw runtime_error("S domain index out of range");var(o,ix);}det();}
   if(t=='L'){U nz=r.read(2);maxima['l']=max(maxima['l'],nz);var(o,nz);for(U j=0;j<nz;++j)det();}}
  else throw runtime_error("unknown TASK opcode (X forbidden)");
 }
 le(out,o.size(),8);out.write((char*)o.data(),o.size());if(!out)throw runtime_error("write");++frames;bytes+=len+8;
 }
 out.close();if(!out)throw runtime_error("close");cout<<"{\"frames\":"<<frames<<",\"nodes\":"<<nodes<<",\"input_bytes\":"<<bytes<<",\"detector_width\":"<<dw<<",\"tags\":{";bool first=true;for(auto[t,c]:tags){cout<<(first?"":",")<<'"'<<t<<"\":"<<c;first=false;}cout<<"},\"max_counts\":{";first=true;for(auto[t,c]:maxima){cout<<(first?"":",")<<'"'<<t<<"\":"<<c;first=false;}cout<<"}}\n";
}catch(const exception&e){cerr<<"REJECT "<<e.what()<<'\n';return 1;}}
