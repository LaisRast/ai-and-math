// levels TOP [KINDS]: all elementary types of level at most TOP, and for each level
//   numbers of types, pyramids, section-prime and section-irreducible types and their classes,
//   types all of whose removal moves are flips, smallest number of flips before a move with q >= 1, flip classes;
//   for levels at most KINDS: the minimal sets of kinds of moves that reduce every type to the simplex.
#include "pushed.h"
typedef bitset<1024> Kinds;                       // a set of subsets of the ten kinds I0..I4, II0..II4
struct Move{int kind;Poly to;};                    // a removal move and its result, in canonical form
static vector<Move> removals(const Poly&P0){vector<Move>R;for(int d=0;d<2;d++){Poly P=d?dual(P0):P0;auto st=star(P);auto A=graph(P,st);
  for(int v=0;v<P.n;v++)if(pc(st[v])==4){int q=0,j;FORB(j,st[v])if(pc(P.F[j])==4)q++;u64 rest=((B(P.n)-1)&~A[v])&~B(v);if(!rest)continue;Poly Q=piece(P,A[v],rest);R.push_back({5*d+q,canon(d?dual(Q):Q)});}}return R;}
static bool ready(const Poly&P){auto st=star(P);for(u64 f:P.F)if(pc(f)==4){int v;FORB(v,f)if(pc(st[v])==4)return true;}return false;}
static bool onlyFlipSections(const Poly&P0){for(int d=0;d<2;d++){Poly P=d?dual(P0):P0;auto st=star(P);auto A=graph(P,st);set<u64>N;for(int v=0;v<P.n;v++)if(pc(st[v])==4)N.insert(A[v]);for(auto&s:sections(P,st))if(s.m<4||!N.count(s.S))return false;}return true;}
static int flipsNeeded(const Poly&P0){set<Poly>S{canon(P0)};vector<Poly>cur(S.begin(),S.end());for(int k=0;!cur.empty();k++){for(auto&P:cur)if(ready(P))return k;vector<Poly>nx;for(auto&P:cur)for(auto&Q:flips4(P)){Poly C=canon(Q);if(S.insert(C).second)nx.push_back(C);}cur.swap(nx);}return -1;}
static int maxq(const Poly&P){auto st=star(P);int b=0;for(int v=0;v<P.n;v++)if(pc(st[v])==4){int q=0,j;FORB(j,st[v])q+=pc(P.F[j])==4;b=max(b,q);}for(u64 f:P.F)if(pc(f)==4){int q=0,v;FORB(v,f)q+=pc(st[v])==4;b=max(b,q);}return b;}
static string kindSet(int U){const char*N[10]={"I0","I1","I2","I3","I4","II0","II1","II2","II3","II4"};string s="{";for(int i=0;i<10;i++)if(U>>i&1)s+=(s.size()>1?",":"")+string(N[i]);return s+"}";}
int main(int c,char**v){int top=atoi(v[1]),kt=c>2?atoi(v[2]):0;vector<size_t>seeds;auto L=allLevels(top,&seeds);
  map<Poly,string>other;for(int U=0;U<1024;U++){int e=0;u64 used=0;bool match=true;for(int i=0;i<5;i++)for(int j=i+1;j<5;j++,e++)if(U>>e&1){if(used&(B(i)|B(j)))match=false;used|=B(i)|B(j);}if(match){Poly P=PU(U);string b="P_U,|U|="+to_string(__builtin_popcount(U));other[canon(P)]=b;other[canon(dual(P))]=b+",polar";}}
  for(int l=0;l<=top;l++){int sp=0,py=0,pu=0,ot=0,pyr=0,bad=0,irrP=0,irrO=0,fo=0,foN=0,mq=0;map<string,int>names,irrN,flipN;map<int,int>K;
    for(auto&P:L[l]){if(g2(P)!=0||lev(P)!=l)bad++;bool y=isPyr(P);pyr+=y;
      bool r=l==0||ready(P);if(r)K[0]++;else{K[flipsNeeded(P)]++;fo++;if(!y){foN++;int v4=0,t4=0;for(u64 x:star(P))v4+=pc(x)==4;for(u64 x:P.F)t4+=pc(x)==4;flipN["f0="+to_string(P.n)+",f3="+to_string(P.F.size())+",simple "+to_string(v4)+",tetrahedra "+to_string(t4)]++;}}
      if(!r&&onlyFlipSections(P)){if(y)irrP++;else{irrO++;irrN[other.count(P)?other[P]:"UNKNOWN"]++;}}
      if(!secPrime(P))continue;sp++;mq=max(mq,maxq(P));if(y)py++;else if(presentations(P,P,[](const Poly&,u64,const Pushed&){})>0)pu++;else{ot++;names[other.count(P)?other[P]:"f0="+to_string(P.n)+",f3="+to_string(P.F.size())]++;}}
    // flip classes
    long cls=0;size_t big=0;{unordered_map<Poly,int,PolyHash>id;for(size_t i=0;i<L[l].size();i++)id[L[l][i]]=i;vector<char>seen(L[l].size(),0);if(l<=12)for(size_t i=0;i<L[l].size();i++)if(!seen[i]){cls++;size_t n=0;vector<int>st{(int)i};seen[i]=1;while(!st.empty()){int x=st.back();st.pop_back();n++;for(auto&Q:flips4(L[l][x])){int y=id.at(canon(Q));if(!seen[y]){seen[y]=1;st.push_back(y);}}}big=max(big,n);}}
    printf("level %d: types %zu, pyramids %d, violations %d; section-prime %d = pyramids %d + P(L,D) %d + other %d",l,L[l].size(),pyr,bad,sp,py,pu,ot);for(auto&x:names)printf(" [%s]x%d",x.first.c_str(),x.second);
    printf("; largest q of a move of these %d; section-irreducible: pyramids %d, other %d",mq,irrP,irrO);for(auto&x:irrN)printf(" [%s]",x.first.c_str());
    printf("; only flips %d, not pyramids %d",fo,foN);for(auto&x:flipN)printf(" [%s]x%d",x.first.c_str(),x.second);printf("; flips needed:");for(auto&x:K)printf(" k=%d:%d",x.first,x.second);if(l<=12)printf("; flip classes %ld, largest %zu",cls,big);printf("  (%.0f s)\n",clock()/1e6);fflush(stdout);}
  if(!kt)return 0;
  Kinds has[10],all;all.set();for(int k=0;k<10;k++)for(int U=0;U<1024;U++)if(U>>k&1)has[k].set(U);
  unordered_map<Poly,Kinds,PolyHash>R;R[L[0][0]]=all;Kinds good=all;long qge1=0,typeI=0,total=0;int Q1=0b1111011110,TI=0b11111;
  for(int l=0;l<=kt;l++){if(l){vector<vector<pair<int,int>>>fl(L[l].size());vector<Kinds>r(L[l].size());unordered_map<Poly,int,PolyHash>id;for(size_t i=0;i<L[l].size();i++)id[L[l][i]]=i;
      for(size_t i=0;i<L[l].size();i++)for(auto&m:removals(L[l][i])){if(m.kind%5)r[i]|=has[m.kind]&R.at(m.to);else fl[id.at(m.to)].push_back({(int)i,m.kind});}
      vector<int>st;for(size_t i=0;i<r.size();i++)st.push_back(i);while(!st.empty()){int x=st.back();st.pop_back();for(auto&e:fl[x]){Kinds n=r[e.first]|(r[x]&has[e.second]);if(n!=r[e.first]){r[e.first]=n;st.push_back(e.first);}}}
      for(size_t i=0;i<r.size();i++){R[L[l][i]]=r[i];good&=r[i];qge1+=r[i].test(Q1);typeI+=r[i].test(TI);}}
    else{qge1++;typeI++;}total+=L[l].size();
    printf("kinds, levels <= %d: %ld types, reduced with q>=1 only %ld, with type I only %ld; minimal sets:",l,total,qge1,typeI);
    for(int U=0;U<1024;U++)if(good.test(U)){bool mn=true;for(int k=0;k<10;k++)if(U>>k&1&&good.test(U&~(1<<k)))mn=false;if(mn)printf(" %s",kindSet(U).c_str());}printf("  (%.0f s)\n",clock()/1e6);fflush(stdout);}
}
