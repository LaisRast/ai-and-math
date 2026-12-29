// examples: the single examples of the text, and the section-irreducible 3-polytopes with few edges.
#include "three.h"
static Poly fromHex(int n,const char*s){Poly P;P.n=n;istringstream f(s);string x;while(f>>x)P.F.push_back(stoull(x,0,16));return P;}
static Poly pyramid(const Poly&K){Poly P;P.n=K.n+1;for(u64 f:K.F)P.F.push_back(f|B(K.n));P.F.push_back(B(K.n)-1);return P;}
static void show(const Poly&P){printf("{");for(size_t i=0;i<P.F.size();i++){int v;if(i)printf(", ");FORB(v,P.F[i])printf("%d",v);}printf("}");}
static void finals(const Poly&P,int bound,vector<Poly>&out){auto st=star(P);auto A=graph(P,st);for(auto&s:sections(P,st))if(s.m<=bound){auto d=sides(P,A,s.S);finals(piece(P,s.S,d.first),bound,out);finals(piece(P,s.S,d.second),bound,out);return;}out.push_back(canon(P));}
static bool ready(const Poly&P){auto st=star(P);for(u64 f:P.F)if(pc(f)==4){int v;FORB(v,f)if(pc(st[v])==4)return true;}return false;}
static vector<Poly> flipClass(const Poly&P){vector<Poly>R{canon(P)};set<Poly>S{R[0]};for(size_t i=0;i<R.size();i++)for(auto&Q:flips4(Poly(R[i]))){Poly C=canon(Q);if(S.insert(C).second)R.push_back(C);}return R;}
static void info(const char*name,const Poly&P){auto st=star(P);int v4=0,t4=0;for(u64 x:st)v4+=pc(x)==4;for(u64 x:P.F)t4+=pc(x)==4;auto A=graph(P,st);printf("%s: f0=%d f3=%zu level %d g2=%d pyramid %d simple vertices %d tetrahedra %d, only flips %d, self-polar %d, flip class %zu\n   sections (m; vertices on the sides):",name,P.n,P.F.size(),lev(P),g2(P),isPyr(P),v4,t4,!ready(P),canon(P)==canon(dual(P)),flipClass(P).size());
  for(int d=0;d<2;d++){Poly Q=d?dual(P):P;auto s2=star(Q);auto A2=graph(Q,s2);if(d)printf(" | polar:");for(auto&s:sections(Q,s2)){auto e=sides(Q,A2,s.S);printf(" (%d;%d,%d)",s.m,pc(e.first),pc(e.second));}}puts("");}
static bool irr3(const Poly&K){for(int d=0;d<2;d++){Poly P=d?dual(K):K;auto st=star(P);vector<u64>nb(P.n,0);for(auto&e:edges3(P)){nb[e.first]|=B(e.second);nb[e.second]|=B(e.first);}
    for(int a=0;a<P.n;a++)for(int b=a+1;b<P.n;b++)if(st[a]&st[b])for(int c=b+1;c<P.n;c++)if((st[a]&st[c])&&(st[b]&st[c])&&!(st[a]&st[b]&st[c])){bool ok=false;u64 S=B(a)|B(b)|B(c);for(int v=0;v<P.n;v++)if(pc(st[v])==3&&nb[v]==S){ok=true;int j;FORB(j,st[v])if(pc(P.F[j])==3)ok=false;if(ok)break;}if(!ok)return false;}}return true;}
int main(){
  Poly O;O.n=6;for(int a=0;a<2;a++)for(int b=2;b<4;b++)for(int c=4;c<6;c++)O.F.push_back(B(a)|B(b)|B(c));
  Poly po=canon(pyramid(O)),cu=pyramid(dual(O)),si=canon(simplex4());
  // final pieces for m <= 3; names of [Fir20]
  for(auto x:{make_pair("7-11",fromHex(7,"f 2e 36 47 4b 56 6a 72 7d")),make_pair("7-12",fromHex(7,"f 17 2e 36 4d 55 6c 74 7b"))}){vector<Poly>e;finals(x.second,3,e);printf("%s: f0=%d f3=%zu, final pieces for m <= 3: %zu, simplices %ld, pyramids over the octahedron %ld\n",x.first,x.second.n,x.second.F.size(),e.size(),(long)count(e.begin(),e.end(),si),(long)count(e.begin(),e.end(),po));}
  // two crossing sections of 8-50 whose pieces B_1, B_2 are pyramids over the octahedron
  {Poly P=fromHex(8,"f 17 2e 76 8d ac d5 e4 fb");auto st=star(P);auto A=graph(P,st);auto S=sections(P,st);int c=0;for(auto&s:S)for(auto&t:S){auto d=sides(P,A,t.S);if(!(s.S&d.first)||!(s.S&d.second)||s.m>3||t.m>3)continue;auto e=sides(P,A,s.S);auto has=[&](const pair<u64,u64>&z,u64 T){return canon(piece(P,T,z.first))==po||canon(piece(P,T,z.second))==po;};if(has(d,t.S)&&has(e,s.S))c++;}printf("8-50: f0=%d f3=%zu pyramid %d, ordered pairs of crossing sections with m <= 3 and a piece pyr(octahedron) at each: %d\n",P.n,P.F.size(),isPyr(P),c);}
  info("7-4",fromHex(7,"f 17 3b 5d 6e 76 78"));
  // the hypersimplex and its polar
  {Poly h=dual(PU(0));info("hypersimplex",h);for(auto&Q:flipClass(h))if(!(Q==canon(h))){info("   the other member of its flip class",Q);bool first=true;for(int d=0;d<2;d++){Poly R=canon(d?dual(Q):Q);presentations(R,R,[&](const Poly&L,u64 D,const Pushed&){if(!first)return;first=false;printf("   %s = P(L,D), L = ",d?"its polar":"it");show(L);printf(", D = {");int v;FORB(v,D)printf(" %d",v);puts(" }");});}}}
  // elementary types with only flips that are not pyramids
  info("level 12, only flips, (10,12)",fromHex(10,"17 35 39 9b ca 134 16f 298 2c8 338 348 3d6"));
  info("level 12, only flips, (11,11)",fromHex(11,"56 5a 11a 24a 37c 38a 3a1 5b7 625 646 683"));
  info("level 12, only flips, (12,10)",fromHex(12,"8f 2c5 5f6 970 a6f a89 bc0 c32 c8a d90"));
  printf("(10,12) and (12,10) are polar: %d\n",canon(dual(fromHex(10,"17 35 39 9b ca 134 16f 298 2c8 338 348 3d6")))==canon(fromHex(12,"8f 2c5 5f6 970 a6f a89 bc0 c32 c8a d90")));
  // section-irreducible 3-polytopes
  auto A=all3(18);puts("section-irreducible 3-polytopes other than the tetrahedron, by number of edges:");for(int e=7;e<=18;e++){int k=0;for(auto&K:A[e])if(irr3(K)){if(!k)printf(" %d edges:",e);k++;printf(" (%d,%d,%zu)",K.n,e,K.F.size());}if(k)puts("");}
}
