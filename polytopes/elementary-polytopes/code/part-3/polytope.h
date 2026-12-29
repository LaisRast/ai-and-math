// Polytopes as vertex-facet incidences. Every facet is a bit mask of vertices (at most 64 vertices).
#pragma once
#include <bits/stdc++.h>
using namespace std;
typedef uint64_t u64; typedef unsigned __int128 u128;
typedef vector<u64> Facets;               // facets of a polytope, vertices 0..n-1
struct Poly{int n; Facets F; bool operator<(const Poly&o)const{return n!=o.n?n<o.n:F<o.F;} bool operator==(const Poly&o)const{return n==o.n&&F==o.F;}};
static inline int pc(u64 x){return __builtin_popcountll(x);}
static inline u64 B(int i){return 1ull<<i;}
static inline u64 mixh(u64 x){x+=0x9e3779b97f4a7c15ull;x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;x=(x^(x>>27))*0x94d049bb133111ebull;return x^(x>>31);}
#define FORB(i,m) for(u64 _m##i=(m);_m##i&&((i=__builtin_ctzll(_m##i)),true);_m##i&=_m##i-1)
static Poly dual(const Poly&P){Poly D;D.n=P.F.size();D.F.assign(P.n,0);for(int j=0;j<D.n;j++){int v;FORB(v,P.F[j])D.F[v]|=B(j);}return D;}
// ---- canonical form: colour refinement on the incidence graph, individualisation of vertices or facets
struct Canon{
  const Poly&P;int n,f;vector<vector<int>>adj;Facets best;bool have=false;
  Canon(const Poly&p):P(p),n(p.n),f(p.F.size()),adj(n+f){for(int j=0;j<f;j++){int v;FORB(v,P.F[j]){adj[v].push_back(n+j);adj[n+j].push_back(v);}}}
  int cells(const vector<u64>&c){vector<u64>s(c);sort(s.begin(),s.end());return unique(s.begin(),s.end())-s.begin();}
  void refine(vector<u64>&c){int k=cells(c);while(true){vector<u64>d(n+f);for(int i=0;i<n+f;i++){u64 s=0;for(int j:adj[i])s+=mixh(c[j]*3+1);d[i]=mixh(c[i]*0x100000001b3ull+s);}int k2=cells(d);c=d;if(k2==k)break;k=k2;}}
  void rec(vector<u64>c){refine(c);map<u64,vector<int>>m;for(int i=0;i<n+f;i++)m[c[i]].push_back(i);
    const vector<int>*t=0;for(auto&x:m)if(x.second.size()>1&&(!t||x.second.size()<t->size()))t=&x.second;
    if(!t){vector<int>ord;for(auto&x:m)if(x.second[0]<n)ord.push_back(x.second[0]);vector<int>pos(n);for(int i=0;i<n;i++)pos[ord[i]]=i;
      Facets G(f);for(int j=0;j<f;j++){u64 g=0;int v;FORB(v,P.F[j])g|=B(pos[v]);G[j]=g;}sort(G.begin(),G.end());if(!have||G<best){best=G;have=true;}return;}
    for(int i:*t){vector<u64>d(c);d[i]=mixh(d[i]^0xabcdef1234567ull);rec(d);}}
  Poly run(){vector<u64>c(n+f);for(int i=0;i<n+f;i++)c[i]=mixh(i<n?1:2);rec(c);return Poly{n,best};}
};
static Poly canon(const Poly&P){return Canon(P).run();}
static Poly simplex4(){Poly S;S.n=5;for(int i=0;i<5;i++)S.F.push_back(31^B(i));return S;}
static int lev(const Poly&P){return P.n+(int)P.F.size()-10;}
static int g2(const Poly&P){int s=0;for(u64 x:P.F)s+=pc(x);return s-3*(P.n+(int)P.F.size())+10;}
static vector<u64> star(const Poly&P){return dual(P).F;}     // facet masks of the vertices
static bool isPyr(const Poly&P){for(u64 x:P.F)if(pc(x)==P.n-1)return true;return false;}
// adjacency of vertices: the common facets have exactly two common vertices
static vector<u64> graph(const Poly&P,const vector<u64>&st){vector<u64>A(P.n,0);for(int i=0;i<P.n;i++)for(int j=0;j<i;j++){u64 c=st[i]&st[j];if(pc(c)<3)continue;u64 m=~0ull;int k;FORB(k,c)m&=P.F[k];if(pc(m)==2){A[i]|=B(j);A[j]|=B(i);}}return A;}
struct Sec{u64 S;int m;u64 M[4];};
static vector<Sec> sections(const Poly&P,const vector<u64>&st){vector<Sec>R;int n=P.n;
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){u64 ab=st[a]&st[b];if(!ab)continue;for(int c=b+1;c<n;c++){u64 abc=ab&st[c];if(!abc)continue;for(int d=c+1;d<n;d++){
    u64 x=ab&st[d],y=st[a]&st[c]&st[d],z=st[b]&st[c]&st[d];if(!x||!y||!z||(abc&st[d]))continue;Sec s;s.S=B(a)|B(b)|B(c)|B(d);s.m=0;
    if(pc(abc)==1)s.M[s.m++]=B(a)|B(b)|B(c);if(pc(x)==1)s.M[s.m++]=B(a)|B(b)|B(d);if(pc(y)==1)s.M[s.m++]=B(a)|B(c)|B(d);if(pc(z)==1)s.M[s.m++]=B(b)|B(c)|B(d);R.push_back(s);}}}return R;}
static u64 sideOf(const Poly&P,const vector<u64>&A,u64 S,int v){u64 r=B(v),q=r;while(q){int i=__builtin_ctzll(q);q&=q-1;u64 w=A[i]&~S&~r;r|=w;q|=w;}return r;}
// the two sides; aborts if the graph without S does not have exactly two components
static pair<u64,u64> sides(const Poly&P,const vector<u64>&A,u64 S){u64 all=(P.n==64?~0ull:B(P.n)-1)&~S;u64 a=sideOf(P,A,S,__builtin_ctzll(all));u64 r=all&~a;if(!r){fprintf(stderr,"one component\n");abort();}u64 b=sideOf(P,A,S,__builtin_ctzll(r));if((a|b)!=all){fprintf(stderr,"three components\n");abort();}return{a,b};}
static Poly relabel(u64 V,const Facets&F){vector<int>pos(64,-1);int k=0,v;FORB(v,V)pos[v]=k++;Poly Q;Q.n=k;for(u64 x:F){u64 y=0;FORB(v,x)y|=B(pos[v]);Q.F.push_back(y);}return Q;}
static Facets pieceFacets(const Poly&P,u64 S,u64 side){Facets G{S};for(u64 x:P.F)if(x&side)G.push_back(x&(side|S));return G;}
static Poly piece(const Poly&P,u64 S,u64 side){return relabel(S|side,pieceFacets(P,S,side));}
// glue a simplex onto the tetrahedral facet number t; mask Mk: bit i = triangle opposite to the i-th vertex of T is merged
static bool glueSimplex(const Poly&P,const vector<u64>&st,int t,int Mk,Poly&Q){u64 T=P.F[t];int p[4],k=0,v;FORB(v,T)p[k++]=v;
  for(int i=0;i<4;i++)if(((Mk|(1<<i))==15)&&pc(st[p[i]])==4)return false;
  Q.n=P.n+1;Q.F.clear();vector<char>merged(P.F.size(),0);for(int i=0;i<4;i++){u64 tau=T&~B(p[i]);if(Mk>>i&1){u64 c=~0ull;int j;FORB(j,tau)c&=st[j];c&=~B(t);if(pc(c)!=1){fprintf(stderr,"bad triangle\n");abort();}merged[__builtin_ctzll(c)]=1;}else Q.F.push_back(tau|B(P.n));}
  for(int j=0;j<(int)P.F.size();j++)if(j!=t)Q.F.push_back(merged[j]?P.F[j]|B(P.n):P.F[j]);return true;}
// the vertex figure at a, a 3-polytope whose vertices are the neighbours of a
static Poly vfig(const Poly&P,const vector<u64>&A,int a){Facets G;for(u64 x:P.F)if(x>>a&1)G.push_back(x&A[a]);return relabel(A[a],G);}

struct PolyHash{size_t operator()(const Poly&P)const{u64 h=P.n;for(u64 x:P.F)h=mixh(h^x);return h;}};
// the result of a flip: a simplex is glued on with four merged triangles (type II), or the same for the polar (type I)
static vector<Poly> flips4(const Poly&P0){vector<Poly>R;for(int d=0;d<2;d++){Poly P=d?dual(P0):P0;auto st=star(P);for(int t=0;t<(int)P.F.size();t++)if(pc(P.F[t])==4){Poly Q;if(glueSimplex(P,st,t,15,Q))R.push_back(d?dual(Q):Q);}}return R;}
// All elementary types of level <= top, in canonical form. Every elementary type is reduced to the simplex by removal moves;
// so level l is found from the lower levels by gluing a simplex with 4 - q merged triangles, q >= 1, and then by flips and polarity.
static vector<vector<Poly>> allLevels(int top,vector<size_t>*seeds=0){vector<vector<Poly>>L(top+1);
  for(int l=0;l<=top;l++){unordered_set<Poly,PolyHash>S;deque<Poly>Q;auto add=[&](const Poly&P){Poly C=canon(P);if(S.insert(C).second)Q.push_back(C);};
    if(l==0)add(simplex4());
    for(int q=1;q<=4&&q<=l;q++)for(auto&P:L[l-q]){auto st=star(P);for(int t=0;t<(int)P.F.size();t++)if(pc(P.F[t])==4)for(int M=0;M<16;M++)if(__builtin_popcount(M)==4-q){Poly R;if(glueSimplex(P,st,t,M,R))add(R);}}
    if(seeds)seeds->push_back(S.size());
    while(l&&!Q.empty()){Poly P=Q.front();Q.pop_front();add(dual(P));auto st=star(P);for(int t=0;t<(int)P.F.size();t++)if(pc(P.F[t])==4){Poly R;if(glueSimplex(P,st,t,15,R))add(R);}}
    L[l].assign(S.begin(),S.end());sort(L[l].begin(),L[l].end());}
  return L;}
