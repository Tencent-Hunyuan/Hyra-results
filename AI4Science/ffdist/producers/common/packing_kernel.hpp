#pragma once
#include <bits/stdc++.h>
namespace fp {
using U=uint64_t;
struct V { std::array<U,3> a{};
 bool zero()const{return !(a[0]|a[1]|a[2]);}
 int high()const{for(int k=2;k>=0;--k)if(a[k])return 64*k+63-__builtin_clzll(a[k]);return -1;}
 void flip(int d){a[d/64]^=1ULL<<(d%64);}
 bool get(int d)const{return a[d/64]>>(d%64)&1;}
 V& operator^=(const V&b){for(int i=0;i<3;++i)a[i]^=b.a[i];return *this;}
 bool dot(const V&b)const{return __builtin_parityll(a[0]&b.a[0])^__builtin_parityll(a[1]&b.a[1])^__builtin_parityll(a[2]&b.a[2]);}
};
struct Cert { char tag=0; std::vector<int> ds,z; };
struct Kernel {
 int m,n; const std::vector<std::vector<int>>& supp; const std::vector<std::vector<int>>&touch;
 std::vector<V> cb; std::array<U,64> adj{}; U best=0; int bestn=0,target=0; size_t visits=0,totalvisits=0; int tries=0,maxtries=8,zopt=0,graph_mode=0;
 std::vector<std::vector<std::pair<int,int>>> pairtouch;
 const std::vector<uint8_t>* av=nullptr; const std::vector<uint8_t>*sy=nullptr; std::vector<int> odds; Cert result;
 Kernel(int mm,int nn,const std::vector<std::vector<int>>&s,const std::vector<std::vector<int>>&t):m(mm),n(nn),supp(s),touch(t),cb(nn){if(m>192)throw std::runtime_error("kernel supports at most 192 rows");pairtouch.resize(m);for(int c=0;c<n;++c)for(int d:supp[c]){cb[c].flip(d);for(int e:supp[c])if(e!=d)pairtouch[d].push_back({c,e});}}
 void mis(U cand,U chosen,int cnt){
   ++visits;
   if(cnt>bestn){bestn=cnt;best=chosen;if(bestn>=target)return;}
   if(!cand || cnt+__builtin_popcountll(cand)<=bestn || bestn>=target)return;
   int v=__builtin_ctzll(cand),deg=-1;
   for(U xs=cand;xs;xs&=xs-1){int x=__builtin_ctzll(xs),dg=__builtin_popcountll(adj[x]&cand);if(dg>deg){deg=dg;v=x;}}
   U bit=1ULL<<v;
   mis(cand&~(adj[v]|bit),chosen|bit,cnt+1);
   if(bestn<target)mis(cand&~bit,chosen,cnt);
 }
 std::vector<int> rows(U mask)const{std::vector<int>ds;for(;mask;mask&=mask-1)ds.push_back(odds[__builtin_ctzll(mask)]);return ds;}
 bool separator(U mask,std::vector<int>& zr){
   std::array<V,192> basis{};
   auto ds=rows(mask);
   for(int d:ds)for(int c:touch[d])if((*av)[c]){
     V v=cb[c];while(!v.zero()){int p=v.high();if(basis[p].zero()){basis[p]=v;break;}v^=basis[p];}
   }
   V residual;for(int d:odds)residual.flip(d);
   while(!residual.zero()){int p=residual.high();if(basis[p].zero())break;residual^=basis[p];}
   if(residual.zero())return false;
   if(zopt>=1)for(int p=m-1;p>=0;--p)if(residual.get(p)&&!basis[p].zero())residual^=basis[p];
   auto makez=[&](int f){V z;z.flip(f);for(int i=0;i<m;++i)if(!basis[i].zero()&&basis[i].dot(z))z.flip(i);return z;};
   auto weight=[](const V&v){return __builtin_popcountll(v.a[0])+__builtin_popcountll(v.a[1])+__builtin_popcountll(v.a[2]);};
   V z=makez(residual.high());
   if(zopt>=1)for(int f=0;f<m;++f)if(residual.get(f)){V q=makez(f);if(weight(q)<weight(z))z=q;}
   if(zopt>=2){std::vector<V>nulls;for(int f=0;f<m;++f)if(basis[f].zero()&&!residual.get(f))nulls.push_back(makez(f));for(int pass=0;pass<3;++pass){bool changed=false;for(const V&q:nulls){V v=z;v^=q;if(weight(v)<weight(z)){z=v;changed=true;}}if(!changed)break;}}
   zr.clear();for(int d=0;d<m;++d)if(z.get(d))zr.push_back(d);
   return true;
 }
 bool enum_pack(U cand,U chosen,int cnt,int rem){
   if(cnt==rem){if(chosen==best)return false;if(++tries>maxtries)return false;std::vector<int>zr;if(separator(chosen,zr)){result={'L',rows(chosen),zr};return true;}return false;}
   if(cnt+__builtin_popcountll(cand)<rem || tries>=maxtries)return false;
   while(cand){int v=__builtin_ctzll(cand);U bit=1ULL<<v;cand&=~bit;if(enum_pack(cand&~adj[v],chosen|bit,cnt+1,rem))return true;if(tries>=maxtries)return false;}
   return false;
 }
 Cert solve(const std::vector<uint8_t>&avail,const std::vector<uint8_t>&synd,int rem,int trial_limit=8){
   result={};tries=0;visits=0;maxtries=trial_limit;av=&avail;sy=&synd;odds.clear();for(int d=0;d<m;++d)if(synd[d])odds.push_back(d);
   if(rem<1 || odds.size()>63 || (int)odds.size()<rem)return result;
   std::vector<int>ix(m,-1);for(int i=0;i<(int)odds.size();++i)ix[odds[i]]=i;
   adj.fill(0);
   if(graph_mode==1){for(int i=0;i<(int)odds.size();++i)for(auto [c,e]:pairtouch[odds[i]])if(avail[c]&&ix[e]>=0)adj[i]|=1ULL<<ix[e];}
   else for(int c=0;c<n;++c)if(avail[c]){U bits=0;for(int d:supp[c])if(ix[d]>=0)bits|=1ULL<<ix[d];for(U q=bits;q;q&=q-1){int i=__builtin_ctzll(q);adj[i]|=bits&~(1ULL<<i);}}
   U all=(1ULL<<odds.size())-1;best=0;bestn=0;target=rem+1;mis(all,0,0);totalvisits+=visits;
   if(bestn>rem){result={'P',rows(best),{}};return result;}
   if(bestn<rem)return result;
   std::vector<int>zr;++tries;if(separator(best,zr)){result={'L',rows(best),zr};return result;}
   if(maxtries>1)enum_pack(all,0,0,rem);
   return result;
 }
 bool verify(const std::vector<uint8_t>&avail,const std::vector<uint8_t>&synd,int rem,const Cert&C)const{
   if(C.tag!='P'&&C.tag!='L')return false;
   if(C.tag=='P'&&(int)C.ds.size()<=rem)return false;
   if(C.tag=='L'&&(int)C.ds.size()!=rem)return false;
   std::vector<uint8_t>covered(n,0),seen(m,0);
   for(int d:C.ds){if(d<0||d>=m||seen[d]||!synd[d])return false;seen[d]=1;for(int c:touch[d])if(avail[c]){if(covered[c])return false;covered[c]=1;}}
   if(C.tag=='P')return true;
   V z;std::fill(seen.begin(),seen.end(),0);bool targetpar=false;
   for(int d:C.z){if(d<0||d>=m||seen[d])return false;seen[d]=1;z.flip(d);targetpar^=bool(synd[d]);}
   if(!targetpar)return false;
   for(int c=0;c<n;++c)if(covered[c]&&cb[c].dot(z))return false;
   return true;
 }
};
}
