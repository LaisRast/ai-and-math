// Checks the statements on pushed pyramids and on the polytopes P_U.
// pushed_test E MAXSUB : for all 3-polytopes L with at most E edges and all sets D (at most MAXSUB per L, random if more) of degree-3 vertices:
// polarity, list of sections, pyramid criterion, criterion on J, infinite families, numbers. Star condition required unless said.
#include "three.h"
static long viol=0;static map<string,long>cnt;
#define REQ(c) do{if(!(c)){printf("VIOLATION line %d L n=%d D=%llx:",__LINE__,L.n,(unsigned long long)D);for(u64 q:L.F)printf(" %llx",(unsigned long long)q);puts("");if(++viol>20)exit(1);}}while(0)
static bool irr3(const Poly&K){ // every triangular section has a side with one vertex lying on no triangle; same for K*
  for(int d=0;d<2;d++){Poly P=d?dual(K):K;auto st=star(P);auto deg3=[&](int v){return pc(st[v])==3;};vector<u64>nb(P.n,0);for(auto&e:edges3(P)){nb[e.first]|=B(e.second);nb[e.second]|=B(e.first);}
    for(int a=0;a<P.n;a++)for(int b=a+1;b<P.n;b++)if(st[a]&st[b])for(int c=b+1;c<P.n;c++)if((st[a]&st[c])&&(st[b]&st[c])&&!(st[a]&st[b]&st[c])){bool ok=false;u64 S=B(a)|B(b)|B(c);for(int v=0;v<P.n;v++)if(deg3(v)&&nb[v]==S){bool tri=false;int j;FORB(j,st[v])if(pc(P.F[j])==3)tri=true;if(!tri)ok=true;}if(!ok)return false;}}
  return true;}
static bool dual4conn(const Poly&L){ // L simple, graph of L* 4-connected: L* triangulation with > 4 vertices without separating 3-cycles
  auto st=star(L);for(u64 s:st)if(pc(s)!=3)return false;int f=L.F.size();if(f<6)return false;for(int a=0;a<f;a++)for(int b=a+1;b<f;b++)if(L.F[a]&L.F[b])for(int c=b+1;c<f;c++)if((L.F[a]&L.F[c])&&(L.F[b]&L.F[c])&&!(L.F[a]&L.F[b]&L.F[c]))return false;return true;}
static void test(const Poly&L,u64 D,bool irr,bool d4){
  Pushed R=pushed(L,D);cnt["pairs (L,D)"]++;if(!R.star){cnt["without star"]++;return;}cnt["with star"]++;
  const Poly&P=R.P;int a=P.n-1;int e=edges3(L).size();REQ(g2(P)==0);REQ(lev(P)==e-6+pc(D)+R.e);REQ(P.n==1+L.n+R.e);REQ((int)P.F.size()==1+(int)L.F.size()+pc(D));
  auto st=star(P);auto A=graph(P,st);int o;size_t i=0;FORB(o,D){REQ(pc(st[o])==4);u64 want=B(a);for(int q:R.N[i])want|=B(q);i++;REQ(A[o]==want);}
  // pyramid criterion
  bool pyr=false;for(size_t j=0;j<L.F.size();j++)if(pc(L.F[j])==L.n-1&&D==L.F[j])pyr=true;REQ(pyr==isPyr(P));if(pyr)cnt["pyramids"]++;
  // K = conv W : faces N(o) and R cap W with at least three points; K* ; D'
  Facets kf;vector<char>isD;for(auto&n:R.N){kf.push_back(B(n[0])|B(n[1])|B(n[2]));isD.push_back(1);}for(u64 x:R.rows)if(pc(x&~D)>=3){kf.push_back(x&~D);isD.push_back(0);}else{REQ(pc(x&~D)==2&&pc(x&D)==2);cnt["thin faces"]++;}
  {auto s2=kf;sort(s2.begin(),s2.end());REQ(unique(s2.begin(),s2.end())==s2.end());}
  Poly K=relabel(R.Wm,kf);REQ((int)(K.n+K.F.size())-2==(int)edges3(K).size());Poly Ks=dual(K);u64 Dp=0;for(size_t j=0;j<isD.size();j++)if(isD[j])Dp|=B(j);Pushed R2=pushed(Ks,Dp);REQ(R2.deg3&&R2.star);REQ(canon(R2.P)==canon(dual(P)));
  // sections of P and P*
  auto cof=[&](u64 s){for(u64 x:R.rows)if((s&~x)==0)return true;return false;};set<u64>want,got;int nv=R.nV;for(int p=0;p<nv;p++)if(R.Wm>>p&1)for(int q=p+1;q<nv;q++)if((R.Wm>>q&1)&&cof(B(p)|B(q)))for(int r=q+1;r<nv;r++)if((R.Wm>>r&1)&&cof(B(p)|B(r))&&cof(B(q)|B(r))&&!cof(B(p)|B(q)|B(r)))want.insert(B(a)|B(p)|B(q)|B(r));
  if(L.n==4){want.insert(15);cnt["L tetrahedron"]++;}for(auto&s:sections(P,st))got.insert(s.S);REQ(want==got);
  Poly PD=dual(P);want.clear();got.clear();int nf=L.F.size();for(int p=0;p<nf;p++)for(int q=p+1;q<nf;q++)if(R.rows[p]&R.rows[q]&R.Wm)for(int r=q+1;r<nf;r++)if((R.rows[p]&R.rows[r]&R.Wm)&&(R.rows[q]&R.rows[r]&R.Wm)&&!(R.rows[p]&R.rows[q]&R.rows[r]&R.Wm))want.insert(B(nf)|B(p)|B(q)|B(r));
  if(K.n==4){auto pd=star(PD);auto pa=graph(PD,pd);REQ(pc(pd[nf])==4);want.insert(pa[nf]);cnt["K tetrahedron"]++;}for(auto&s:sections(PD,star(PD)))got.insert(s.S);REQ(want==got);
  bool sp=secPrime(P);if(sp)cnt["section-prime"]++;
  // J: nodes W (0..nv-1) and faces nv+j
  int N=nv+nf;vector<u64>J(N,0);for(int j=0;j<nf;j++){int w;u64 m=R.rows[j]&R.Wm;FORB(w,m){J[w]|=B(nv+j);J[nv+j]|=B(w);}}
  set<u64>good;for(auto&n:R.N){u64 c=B(n[0])|B(n[1])|B(n[2]);c|=0;int o2=R.Dl[&n-&R.N[0]];for(int j=0;j<nf;j++)if(L.F[j]>>o2&1)c|=B(nv+j);REQ(pc(c)==6);good.insert(c);}
  auto stL=star(L);vector<u64>nb(L.n,0);for(auto&x:edges3(L)){nb[x.first]|=B(x.second);nb[x.second]|=B(x.first);}
  for(int z=0;z<L.n;z++)if(!(D>>z&1)&&pc(stL[z])==3&&!(nb[z]&D)){u64 c=nb[z];int j;FORB(j,stL[z])c|=B(nv+j);good.insert(c);}
  for(int j=0;j<nf;j++)if(!(L.F[j]&D)&&pc(L.F[j])==3){u64 c=L.F[j];int k;int v;FORB(v,L.F[j]){}for(k=0;k<nf;k++)if(k!=j&&pc(L.F[k]&L.F[j])==2)c|=B(nv+k);if(pc(c)==6)good.insert(c);}
  bool crit=true;for(int p=0;p<nv&&crit;p++)if(R.Wm>>p&1)for(int q=p+1;q<nv&&crit;q++)if(J[p]&J[q])for(int r=q+1;r<nv&&crit;r++)if((J[p]&J[r])&&(J[q]&J[r])){u64 x=J[p]&J[q]&~J[r],y=J[q]&J[r]&~J[p],z=J[p]&J[r]&~J[q];int i1,i2,i3;FORB(i1,x)FORB(i2,y)FORB(i3,z)if(!good.count(B(p)|B(q)|B(r)|B(i1)|B(i2)|B(i3)))crit=false;}
  if(crit){cnt["criterion on J holds"]++;REQ(sp);}else if(sp)cnt["criterion on J fails, section-prime"]++;
  bool indep=true;for(int v=0;v<L.n;v++)if((D>>v&1)&&(nb[v]&D))indep=false;
  if(irr&&indep){cnt["family (1): L section-irreducible, D independent"]++;REQ(sp&&!isPyr(P));}
  if(d4){cnt["family (2): L simple, polar 4-connected"]++;REQ(sp&&!isPyr(P));}
}
int main(int c,char**v){int E=atoi(v[1]),mx=atoi(v[2]);auto A=all3(E);printf("3-polytopes by edges:");for(int e=6;e<=E;e++)printf(" %zu",A[e].size());puts("");mt19937_64 r(7);
  for(int e=6;e<=E;e++)for(auto&L:A[e]){auto st=star(L);vector<int>d3;for(int i=0;i<L.n;i++)if(pc(st[i])==3)d3.push_back(i);if(d3.empty())continue;bool irr=L.n>4&&irr3(L),d4=dual4conn(L);u64 tot=1ull<<d3.size();auto mk=[&](u64 s){u64 D=0;for(size_t i=0;i<d3.size();i++)if(s>>i&1)D|=B(d3[i]);return D;};if(tot-1<=(u64)mx)for(u64 s=1;s<tot;s++)test(L,mk(s),irr,d4);else for(int k=0;k<mx;k++){u64 s=r()%(tot-1)+1;test(L,mk(s),irr,d4);}}
  printf("violations %ld\n",viol);for(auto&x:cnt)printf("   %s: %ld\n",x.first.c_str(),x.second);
  // cube and prisms with all D are included when E >= 12, 15, 18
  // P_U for all 1024 graphs
  set<Poly>types;int prime=0,pushedPU=0,bad=0;set<Poly>pt;for(int U=0;U<1024;U++){Poly P=PU(U);if(g2(P)||lev(P)!=10+__builtin_popcount(U))bad++;
    // the gluing sequence of the proof
    Poly Q=simplex4();auto idx=[](int i,int j){if(i>j)swap(i,j);int e=0;for(int a=0;a<5;a++)for(int b=a+1;b<5;b++,e++)if(a==i&&b==j)return e;return -1;};for(int i=0;i<5;i++){u64 S=31&~B(i);int t=find(Q.F.begin(),Q.F.end(),S)-Q.F.begin();if(t==(int)Q.F.size()){bad++;break;}int M=0,k=0,w;FORB(w,S){if(w<i&&!(U>>idx(i,w)&1))M|=1<<k;k++;}Poly R;if(!glueSimplex(Q,star(Q),t,M,R)){bad++;break;}Q=R;}
    auto f1=Q.F,f2=P.F;sort(f1.begin(),f1.end());sort(f2.begin(),f2.end());if(f1!=f2)bad++;
    for(auto&s:sections(P,star(P)))if(s.S>>5)bad++;
    Poly C=canon(P);if(!types.insert(C).second)continue;bool match=true;u64 us=0;int e=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,e++)if(U>>e&1){if(us&(B(i)|B(j)))match=false;us|=B(i)|B(j);}bool sp=secPrime(C);if(sp!=match)bad++;prime+=sp;if(sp&&presentations(C,C,[](const Poly&,u64,const Pushed&){}))pushedPU++;}
  printf("P_U: %zu types, %d section-prime, %d of these of the form P(L,D), %d problems   t=%.0fs\n",types.size(),prime,pushedPU,bad,clock()/1e6);}
