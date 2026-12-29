// Pushed pyramids P(L,D) from the list of their facets, recognition of types P(L,D), and the polytopes P_U.
#pragma once
#include "polytope.h"
// L: 3-polytope as faces (masks). D: mask. ok3: every point of D has degree 3. star: condition (star).
struct Pushed{bool deg3,star;Poly P;int e;vector<u64>rows;/*V-sets of the faces*/ u64 Wm;int nV;vector<array<int,3>>N;vector<int>Dl;};
static vector<pair<int,int>> edges3(const Poly&L){auto st=star(L);vector<pair<int,int>>E;for(int i=0;i<L.n;i++)for(int j=i+1;j<L.n;j++)if(pc(st[i]&st[j])==2)E.push_back({i,j});return E;}
static Pushed pushed(const Poly&L,u64 D){Pushed R;auto st=star(L);auto E=edges3(L);R.e=0;R.deg3=true;int o;FORB(o,D)if(pc(st[o])!=3)R.deg3=false;
  vector<u64>V(L.F);int nv=L.n;vector<vector<int>>N(L.n);
  for(auto&e:E){bool a=D>>e.first&1,b=D>>e.second&1;if(a&&b){for(size_t j=0;j<L.F.size();j++)if((L.F[j]>>e.first&1)&&(L.F[j]>>e.second&1))V[j]|=B(nv);N[e.first].push_back(nv);N[e.second].push_back(nv);nv++;R.e++;}else if(a)N[e.first].push_back(e.second);else if(b)N[e.second].push_back(e.first);}
  R.star=true;for(size_t j=0;j<L.F.size();j++)if((L.F[j]&D)&&pc(V[j])<4)R.star=false;
  R.rows=V;R.nV=nv;R.Wm=(B(nv)-1)&~D;R.P.n=nv+1;for(u64 x:V)R.P.F.push_back(x|B(nv));R.P.F.push_back(R.Wm);
  if(R.deg3)FORB(o,D){u64 s=B(o);for(int q:N[o])s|=B(q);R.P.F.push_back(s);R.N.push_back({N[o][0],N[o][1],N[o][2]});R.Dl.push_back(o);}
  return R;}
// all presentations P = P(L,D) with (star): apex a, facet K. calls back with L, D
template<class Fn> static int presentations(const Poly&P,const Poly&canonP,Fn fn){auto st=star(P);auto A=graph(P,st);int cnt=0;
  for(int a=0;a<P.n;a++)for(u64 K:P.F)if(!(K>>a&1)){u64 rest=((B(P.n)-1)&~K)&~B(a);if(!rest)continue;bool ok=true;int s;FORB(s,rest)if(pc(st[s])!=4||!(A[a]>>s&1)){ok=false;break;}if(!ok)continue;
    int na=pc(st[a]);if((int)P.F.size()!=na+1+pc(rest))continue;Poly L=vfig(P,A,a);u64 D=0;int k=0,v;FORB(v,A[a]){if(rest>>v&1)D|=B(k);k++;}
    Pushed R=pushed(L,D);if(!R.deg3||!R.star)continue;if(R.P.n!=P.n||R.P.F.size()!=P.F.size())continue;if(canon(R.P)==canonP){cnt++;fn(L,D,R);}}
  return cnt;}
static Poly PU(int U){// U: mask on the ten edges of K5; vertices h_i = i, s_i = 5+i
  Poly P;P.n=10;int e=0;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,e++){u64 t=31&~B(i)&~B(j);if(U>>e&1){P.F.push_back(t|B(5+i));P.F.push_back(t|B(5+j));}else P.F.push_back(t|B(5+i)|B(5+j));}return P;}
// section-prime: every section of P and P* is the neighbour set of a simple vertex (one side has one vertex)
static bool allSimplexSide(const Poly&P){auto st=star(P);auto A=graph(P,st);auto S=sections(P,st);if(S.empty())return true;set<u64>N;for(int v=0;v<P.n;v++)if(pc(st[v])==4)N.insert(A[v]);for(auto&s:S)if(!N.count(s.S))return false;return true;}
static bool secPrime(const Poly&P){return allSimplexSide(P)&&allSimplexSide(dual(P));}
