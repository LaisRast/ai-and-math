// Is there an elementary 2-simple and 2-simplicial 4-polytope with 5 + t vertices? (Proposition on 12 vertices: t = 7.)
// Compile: g++ -O2 -std=c++17 -o twelve_vertices twelve_vertices.cpp      Usage: twelve_vertices t
//
// The program follows the reduction in the proof of the proposition. lev[a] contains all types of 2-simplicial elementary
// 4-polytopes Q without piece Delta(5,2), with 5 + a vertices and y(Q) <= 6 (t - a), a <= 4. Then simplices are glued to
// t - a different tetrahedral facets of Q in all possible ways without losing an edge, and y = 0 is tested at the end.
// For t = 7 also a = 5 is needed; there all gluings Q of a block to a smaller polytope are used without an isomorphism
// test. The hypersimplex with two simplices is tested as well, although the text excludes it by hand.
// A polytope is the list of its facets (bit masks); the isomorphism test is exact.
#include <vector>
#include <algorithm>
#include <map>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <functional>
using namespace std;
typedef unsigned U;
typedef vector<U> P;
static inline int pc(U x) {
  return __builtin_popcount(x);
}
static int nv(const P&p) {
  U v=0;
  for(U f:p)v|=f;
  return pc(v);
}
// vertices always 0..n-1
static int deg(const P&p,U m) {
  int c=0;
  for(U f:p)c+=(f&m)==m;
  return c;
}
// facet across triangle t from tetra T (index); exactly one other facet contains t if t is a 2-face
static int across(const P&p,int T,U t) {
  int r=-1;
  for(int i=0;i<(int)p.size();i++)if(i!=T&&(p[i]&t)==t) {
    if(r>=0)return -2;
    r=i;
  }
  return r;
}
// glue q (facet S) to p (facet T); mp: vertex of q -> vertex of result; M: mask over the 4 vertices of T (vertex omitted by merged triangle)
// returns false if an edge of the seam is lost
static bool glue(const P&p,int T,const P&q,int S,const vector<int>&mp,U M,P&out) {
  vector<U> qq;
  for(U f:q) {
    U g=0;
    for(int i=0;f>>i;i++)if(f>>i&1)g|=1u<<mp[i];
    qq.push_back(g);
  }
  U s=p[T];
  if(qq[S]!=s)return false;
  out.clear();
  vector<char> up(qq.size(),0);
  vector<U> join(p.size(),0);
  for(int i=0;i<32;i++)if(M>>i&1) {
    U t=s&~(1u<<i);
    int a=across(p,T,t),b=across(qq,S,t);
    if(a<0||b<0) {
      fprintf(stderr,"across\n");
      abort();
    }
    join[a]|=qq[b];
    up[b]=1;
  }
  for(int i=0;i<(int)p.size();i++)if(i!=T)out.push_back(p[i]|join[i]);
  for(int i=0;i<(int)qq.size();i++)if(i!=S&&!up[i])out.push_back(qq[i]);
  for(U a=s;a;a&=a-1)for(U b=a&(a-1);b;b&=b-1) {
    U e=(a&-a)|(b&-b);
    if(deg(out,e)<3)return false;
  }
  return true;
}
static int yval(const P&p) {
  // sum over edges (deg-3); 2-simplicial: edge iff common facets intersect in the pair
  int n=nv(p),y=0;
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) {
    U m=1u<<i|1u<<j,c=~0u;
    int k=0;
    for(U f:p)if((f&m)==m) {
      c&=f;
      k++;
    }
    if(k>=3&&c==m)y+=k-3;
  }
  return y;
}
// colours by refinement (invariant), then backtracking isomorphism
static vector<unsigned long long> col(const P&p,unsigned long long&key) {
  int n=nv(p);
  vector<unsigned long long>c(n),d;
  for(int i=0;i<n;i++)c[i]=1;
  auto h=[](unsigned long long x) {
    x^=x>>31;
    x*=0x9E3779B97F4A7C15ull;
    x^=x>>29;
    x*=0xBF58476D1CE4E5B9ull;
    x^=x>>32;
    return x;
  };
  vector<unsigned long long> fc(p.size());
  for(int r=0;r<4;r++) {
    for(size_t j=0;j<p.size();j++) {
      fc[j]=pc(p[j]);
      for(int i=0;i<n;i++)if(p[j]>>i&1)fc[j]+=h(c[i]+17);
      fc[j]=h(fc[j]);
    }
    for(int i=0;i<n;i++) {
      unsigned long long s=c[i]*3;
      for(size_t j=0;j<p.size();j++)if(p[j]>>i&1)s+=h(fc[j]+5);
      c[i]=h(s);
    }
  }
  key=p.size();
  for(int i=0;i<n;i++)key+=h(c[i]);
  return c;
}
static bool iso(const P&p,const vector<unsigned long long>&cp,const P&q,const vector<unsigned long long>&cq) {
  int n=cp.size();
  if(q.size()!=p.size()||(int)cq.size()!=n)return false;
  P qs=q;
  sort(qs.begin(),qs.end());
  vector<int>mp(n,-1);
  // partial check: multiset of facets restricted to the first k vertices
  function<bool(int,U)> rec=[&](int k,U used)->bool {
    if(k) {
      U dom=(1u<<k)-1;
      vector<U>a,b;
      for(U f:p) {
        U g=0;
        for(U x=f&dom;x;x&=x-1)g|=1u<<mp[__builtin_ctz(x)];
        a.push_back(g);
      }
      for(U f:q)b.push_back(f&used);
      sort(a.begin(),a.end());
      sort(b.begin(),b.end());
      if(a!=b)return false;
    }
    if(k==n)return true;
    for(int j=0;j<n;j++)if(!(used>>j&1)&&cq[j]==cp[k]) {
      mp[k]=j;
      if(rec(k+1,used|1u<<j))return true;
    }
    return false;
  };
  return rec(0,0);
}
struct Rec {
  P p;
  int y;
  vector<unsigned long long>c;
};
struct Store {
  map<unsigned long long,vector<int>>ix;
  vector<Rec>v;
  bool add(const P&p,int y) {
    unsigned long long k;
    auto c=col(p,k);
    auto&b=ix[k];
    for(int i:b)if(iso(p,c,v[i].p,v[i].c))return false;
    b.push_back(v.size());
    v.push_back({p,y,c});
    return true;
  }
};
static P pyr(const vector<vector<int>>&tri,int n) {
  P r;
  r.push_back((1u<<n)-1);
  for(auto&t:tri) {
    U m=1u<<n;
    for(int i:t)m|=1u<<i;
    r.push_back(m);
  }
  return r;
}
static P cyc(int n) {
  vector<vector<int>>t;
  for(int i=0;i<n;i++)for(int a=0;a<2;a++)t.push_back({i,(i+1)%n,n+a});
  return pyr(t,n+2);
}
static Store lev[8];
static vector<pair<P,int>> blk; // block, a-value
static vector<int> tets(const P&p) {
  vector<int>r;
  for(int i=0;i<(int)p.size();i++)if(pc(p[i])==4)r.push_back(i);
  return r;
}
// all gluings of block q to p
template<class F>static void allglue(const P&p,const P&q,bool simplex,F f) {
  int n=nv(p),m=nv(q);
  auto tp=tets(p),tq=tets(q);
  if(simplex)tq.resize(1);
  for(int T:tp)for(int S:tq) {
    vector<int>vt,vs;
    for(int i=0;i<n;i++)if(p[T]>>i&1)vt.push_back(i);
    for(int i=0;i<m;i++)if(q[S]>>i&1)vs.push_back(i);
    vector<int>pe={0,1,2,3};
    do {
      vector<int>mp(m,-1);
      for(int i=0;i<4;i++)mp[vs[i]]=vt[pe[i]];
      int z=n;
      for(int i=0;i<m;i++)if(mp[i]<0)mp[i]=z++;
      for(int M=0;M<16;M++) {
        U MM=0;
        for(int i=0;i<4;i++)if(M>>i&1)MM|=1u<<vt[i];
        P o;
        if(glue(p,T,q,S,mp,MM,o))f(o);
      }
      if(simplex)break;
    }while(next_permutation(pe.begin(),pe.end()));
  }
}
// finish: glue simplices to l further facets (indices increasing by order in original Q), goal y=0
static long long nodes=0,found=0,cand=0;
static Store sol;
static void fin(const P&p,const vector<U>&T,size_t k,int l) {
  // T: tetra facets of Q still available from k
  nodes++;
  if(l==0) {
    if(yval(p)==0) {
      found++;
      sol.add(p,0);
    }
    return;
  }
  // prune: every edge e with r(e)>3 needs r-3 further leaves among T[k..] that contain it
  int n=nv(p);
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) {
    U m=1u<<i|1u<<j,c=~0u;
    int r=0;
    for(U f:p)if((f&m)==m) {
      c&=f;
      r++;
    }
    if(r>3&&c==m) {
      int a=0;
      for(size_t t=k;t<T.size();t++)a+=(T[t]&m)==m;
      if(min(a,l)<r-3)return;
    }
  }
  for(size_t t=k;t<T.size();t++) {
    if((int)(T.size()-t)<l)break;
    int ix=-1;
    for(int i=0;i<(int)p.size();i++)if(p[i]==T[t])ix=i;
    if(ix<0)continue;
    static const P S={15,23,27,29,30};
    vector<int>mp(5);
    int z=0;
    for(int i=0;i<n;i++)if(T[t]>>i&1)mp[z++]=i;
    mp[4]=n;
    for(int M=0;M<16;M++) {
      U MM=0;
      for(int i=0;i<4;i++)if(M>>i&1)MM|=1u<<mp[i];
      P o;
      if(glue(p,ix,S,0,mp,MM,o))fin(o,T,t+1,l-1);
    }
  }
}
static bool finQ(const P&q,int l) {
  vector<U>T;
  for(int i:tets(q))T.push_back(q[i]);
  cand++;
  fin(q,T,0,l);
  return true;
}
static int run(int t,int part,int nparts,double lim) {
  // f0(P)=5+t
  clock_t t0=clock();
  auto el=[&] {
    return double(clock()-t0)/CLOCKS_PER_SEC;
  };
  P S={15,23,27,29,30};
  blk.push_back({S,0});
  blk.push_back({cyc(4),2});
  blk.push_back({cyc(5),3});
  blk.push_back({cyc(6),4});
  {
    // second simplicial 3-polytope with 8 vertices, min degree 4, 4-connected: the snub disphenoid
    vector<vector<int>>t8={{0,1,2},{0,1,3},{0,2,4},{0,4,5},{0,3,5},{1,2,6},{1,6,7},{1,3,7},{2,4,6},{3,5,7},{4,5,6},{5,6,7}};
    blk.push_back({pyr(t8,8),4});
  }
  for(auto&b:blk)printf("block a=%d f0=%d f3=%zu y=%d\n",b.second,nv(b.first),b.first.size(),yval(b.first));
  lev[0].add(S,0);
  int amax=min(4,t-2);
  for(int a=1;a<=amax;a++) {
    for(auto&b:blk)if(b.second==a&&a>0) {
      int y=yval(b.first);
      if(y<=6*(t-a))lev[a].add(b.first,y);
    }
    for(auto&b:blk) {
      int a2=a-1-b.second;
      if(a2<0)continue;
      for(size_t i=0;i<lev[a2].v.size();i++) {
        P p=lev[a2].v[i].p;
        allglue(p,b.first,b.second==0,[&](const P&o) {
          int y=yval(o);
          if(y<=6*(t-a))lev[a].add(o,y);
        });
      }
    }
    printf("a=%d types %zu  %.1fs\n",a,lev[a].v.size(),el());
    fflush(stdout);
  }
  if(part<0) {
    for(int a=0;a<=amax;a++) {
      int l=t-a;
      if(l<2)continue;
      long long f0=found,c0=cand;
      for(auto&r:lev[a].v)finQ(r.p,l);
      printf("finish a=%d l=%d: Q %lld, solutions(labelled) %lld nodes %lld %.1fs\n",a,l,cand-c0,found-f0,nodes,el());
    }
  } else {
    // a=5, l=2 (t=7), without isomorphism reduction
    int cnt=0,done=0;
    long long kept=0;
    if(part==0&&t==7) {
      int id[5][5],c=0;
      for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)id[i][j]=id[j][i]=c++;
      P d;
      for(int i=0;i<5;i++) {
        U a=0,b=0;
        for(int j=0;j<5;j++)if(j!=i)a|=1u<<id[i][j];
        for(int j=0;j<5;j++)for(int k=j+1;k<5;k++)if(j!=i&&k!=i)b|=1u<<id[j][k];
        d.push_back(a);
        d.push_back(b);
      }
      printf("hypersimplex f0=%d f3=%zu y=%d\n",nv(d),d.size(),yval(d));
      long long f0=found;
      finQ(d,2);
      printf("hypersimplex with two leaves: solutions %lld\n",found-f0);
    }
    for(auto&b:blk) {
      int a2=4-b.second;
      if(a2<0)continue;
      for(size_t i=0;i<lev[a2].v.size();i++) {
        if(cnt++%nparts!=part)continue;
        if(el()>lim) {
          printf("TIME at %d\n",cnt);
          return 1;
        }
        P p=lev[a2].v[i].p;
        allglue(p,b.first,b.second==0,[&](const P&o) {
          int y=yval(o);
          if(y<=6*(t-5)) {
            kept++;
            finQ(o,t-5);
          }
        });
        done++;
      }
    }
    printf("a=5 part %d/%d COMPLETE bases %d of %d, Q (labelled) %lld, solutions %lld nodes %lld %.1fs\n",part,nparts,done,cnt,kept,found,nodes,el());
  }
  printf("t=%d solution types %zu\n",t,sol.v.size());
  for(auto&r:sol.v) {
    printf("  f0=%d f3=%zu:",nv(r.p),r.p.size());
    for(U f:r.p)printf(" %u",f);
    printf("\n");
  }
  fflush(stdout);
  return 0;
}
int main(int argc,char**argv) {
  int t=argc>1?atoi(argv[1]):7;
  run(t,-1,1,1e9);
  if(t==7) {
    for(auto&l:lev)l=Store();
    blk.clear();
    found=cand=nodes=0;
    run(7,0,1,1e9);
  }
  return 0;
}
