// all 3-polytopes by number of edges: inverse steps (Steinitz) and polarity
#pragma once
#include "pushed.h"
static bool stack3(const Poly&P,const vector<u64>&st,int t,int M,Poly&Q){u64 T=P.F[t];int p[3],k=0,v;FORB(v,T)p[k++]=v;for(int i=0;i<3;i++)if((M|(1<<i))==7&&pc(st[p[i]])==3)return false;
  Q.n=P.n+1;Q.F.clear();vector<char>mg(P.F.size(),0);for(int i=0;i<3;i++){u64 e=T&~B(p[i]);if(M>>i&1){u64 c=~0ull;int j;FORB(j,e)c&=st[j];c&=~B(t);if(pc(c)!=1)abort();mg[__builtin_ctzll(c)]=1;}else Q.F.push_back(e|B(P.n));}
  for(int j=0;j<(int)P.F.size();j++)if(j!=t)Q.F.push_back(mg[j]?P.F[j]|B(P.n):P.F[j]);return true;}
static vector<vector<Poly>> all3(int E){vector<vector<Poly>>L(E+1);Poly T;T.n=4;for(int i=0;i<4;i++)T.F.push_back(15^B(i));L[6].push_back(canon(T));
  for(int e=7;e<=E;e++){unordered_set<Poly,PolyHash>S;deque<Poly>Q;auto add=[&](const Poly&P){Poly C=canon(P);if(S.insert(C).second)Q.push_back(C);};
    for(int q=1;q<=3&&e-q>=6;q++)for(auto&P:L[e-q]){auto st=star(P);for(int t=0;t<(int)P.F.size();t++)if(pc(P.F[t])==3)for(int M=0;M<8;M++)if(__builtin_popcount(M)==3-q){Poly R;if(stack3(P,st,t,M,R))add(R);}}
    while(!Q.empty()){Poly P=Q.front();Q.pop_front();add(dual(P));auto st=star(P);for(int t=0;t<(int)P.F.size();t++)if(pc(P.F[t])==3){Poly R;if(stack3(P,st,t,7,R))add(R);}}
    L[e].assign(S.begin(),S.end());sort(L[e].begin(),L[e].end());}
  return L;}
