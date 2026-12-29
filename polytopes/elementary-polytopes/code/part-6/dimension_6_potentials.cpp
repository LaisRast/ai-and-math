// The potentials for the cone of the 3-simplicial elementary 6-polytopes.
// Usage: dimension_6_potentials [number of random steps for each form, default 200000]
//
// Notation of the text: a block B has the elements 0..6, J = {0..c-1}, K = {c..5}, v = 6. The state of (Q, T) consists of
// J and of the pairs and triples in S(Q, T). By the lemma on simple sets it is given by one graph on K for each j in J:
// N = the x with {j, x} in S(Q, T), E = the pairs {x, y} with {j, x, y} in S(Q, T); so E is a graph on N.
// An orbit is a class of states under the bijections of T.
//
// For each of the ten forms l = A N + Bm m + C q the program computes the largest function V on the states with V = 0 for the
// simplex and V(Q, T) <= sum of the V(Q_j, T_j) + A |J| + Bm m_B + C q_B in all cases of the lemma on admissible steps, by
// iteration from the simplex, until nothing changes. Then all inequalities hold. States with V = INF do not occur.
// At the end it takes the minimum over the last leaf and compares it with the last column of the table in the text.
// Children interact only through the pairs and triples that contain another child ("interfaces").
// Last, it tests V with random steps in which every condition is taken word by word from the lemmas.
#include <bits/stdc++.h>
#include <cassert>
using namespace std;
typedef long long ll;
const ll INF=1e15;
struct Gr {
  int N,E;
};
vector<Gr> G[7];                // G[k]: the possible graphs (N, E) for |K| = k
map<pair<int,int>,int> gid[7];  // the number of a graph in G[k]
int pb[7][6][6];                // the bit of a pair of elements of K in E
int no;                         // number of orbits
vector<int> tab[7];             // tab[c]: the orbit for each c-tuple of graphs
int nidx(int c,const int*g) {
  ll r=0;
  for(int i=c-1;i>=0;i--)r=r*G[6-c].size()+g[i];
  return r;
}
int orbit(int c,const int*g) {
  return tab[c][nidx(c,g)];
}
int pairid[7][7],tripid[7][7][7];
struct St {
  int J;
  int orb;
  ll S;
}; // S: bits 0..20 pairs, 21..55 triples of {0..6}
vector<St> lab; // labelled states on {1..6}
// a child: its interface, its orbit, the number of black pairs with K and of the sets that are lost because of them
struct Rec {
  int tgt,orb,nb,nl;
};
vector<Rec> rec[7];
int NI[7];
ll A,Bm,C;
vector<ll> M[7];
vector<vector<ll>> I[7];
// cost of the pair {i, j} in J for all pairs of interfaces (0 = the pair is not black)
void mkI() {
  for(int k=0;k<=5;k++) {
    int n=G[k].size()+1;
    I[k].assign(n,vector<ll>(n,INF));
    I[k][0][0]=0;
    for(int a=1;a<n;a++)for(int b=1;b<n;b++)if(!(G[k][a-1].E&G[k][b-1].E))I[k][a][b]=Bm+C*__builtin_popcount(G[k][a-1].N&G[k][b-1].N);
  }
}
// smallest value of a child for each interface
void mkM(const vector<ll>&V) {
  for(int c=1;c<=6;c++) {
    size_t n=G[6-c].size();
    for(int i=1;i<c;i++)n*=NI[c];
    M[c].assign(n,INF);
    for(auto&r:rec[c])if(V[r.orb]<INF/2) {
      ll x=V[r.orb]+A+Bm*r.nb+C*r.nl;
      if(x<M[c][r.tgt])M[c][r.tgt]=x;
    }
  }
}
// calls f(orbit,min cost) for every new state (J-ordered; for c>=4 only sorted tuples, the minimum is symmetric)
template<class F> void combine(F f) {
  {
    int one[1];
    for(size_t s=0;s<G[5].size();s++) {
      one[0]=s;
      f(orbit(1,one),M[1][s]);
    }
  }
  {
    int g=G[4].size(),n=NI[2];
    auto&m=M[2];
    vector<ll>t(g*n,INF);
    for(int s=0;s<g;s++)for(int a=0;a<n;a++)if(m[s*n+a]<INF/2)for(int b=0;b<n;b++)t[s*n+b]=min(t[s*n+b],m[s*n+a]+I[4][a][b]);
    for(int s=0;s<g;s++)for(int u=0;u<g;u++) {
      ll x=INF;
      for(int b=0;b<n;b++)x=min(x,t[s*n+b]+m[u*n+b]);
      int q[2]={s,u};
      f(orbit(2,q),x);
    }
  }
  for(int c=3;c<=6;c++) {
    int k=6-c,g=G[k].size(),n=NI[c];
    int ne=c*(c-1)/2;
    vector<vector<ll>> T(c,M[c]);
    size_t sz=M[c].size();
    vector<size_t> pw(c,1);
    for(int i=c-2;i>=0;i--)pw[i]=pw[i+1]*n; // interface number i (0-based) has weight pw[i+1]; s has pw[0]
    for(int j=0;j<c;j++)for(int o=j+1;o<c;o++) {
      int pos=o-1;
      size_t w=pw[pos+1];
      vector<ll>u(sz,INF);
      for(size_t x=0;x<sz;x++)if(T[j][x]<INF/2) {
        int a=(x/w)%n;
        for(int b=0;b<n;b++) {
          ll y=T[j][x]+I[k][a][b];
          ll&z=u[x+(b-a)*(ll)w];
          if(y<z)z=y;
        }
      }
      T[j]=u;
    }
    if(c==3) {
      // T0[s][b01][b02], T1[s][b01][b12], T2[s][b02][b12]
      vector<ll>H(g*g*n*n,INF);
      for(int s=0;s<g;s++)for(int t=0;t<g;t++)for(int p=0;p<n;p++)for(int q=0;q<n;q++) {
        ll x=INF;
        for(int r=0;r<n;r++)x=min(x,T[1][(s*n+p)*n+r]+T[2][(t*n+q)*n+r]);
        H[((s*g+t)*n+p)*n+q]=x;
      }
      for(int z=0;z<g;z++)for(int s=0;s<g;s++)for(int t=0;t<g;t++) {
        ll x=INF;
        for(int p=0;p<n*n;p++)x=min(x,T[0][z*n*n+p]+H[(s*g+t)*n*n+p]);
        int q[3]={z,s,t};
        f(orbit(3,q),x);
      }
    } else {
      vector<array<int,6>> tup;
      array<int,6> cur{};
      function<void(int,int)> rr=[&](int i,int lo) {
        if(i==c) {
          tup.push_back(cur);
          return;
        }
        for(int s=lo;s<g;s++) {
          cur[i]=s;
          rr(i+1,s);
        }
      };
      rr(0,0);
      vector<ll> best(tup.size(),INF);
      ll tot=1;
      for(int i=0;i<ne;i++)tot*=n;
      vector<array<size_t,2>> we;
      vector<array<int,2>> ed;
      for(int j=0;j<c;j++)for(int o=j+1;o<c;o++) {
        ed.push_back({j,o});
        we.push_back({pw[o],pw[j+1]});
      }
      for(ll e=0;e<tot;e++) {
        size_t off[6]={0};
        ll y=e;
        for(int i=0;i<ne;i++) {
          int b=y%n;
          y/=n;
          off[ed[i][0]]+=b*we[i][0];
          off[ed[i][1]]+=b*we[i][1];
        }
        ll val[6][5];
        bool dead=false;
        for(int j=0;j<c&&!dead;j++) {
          bool any=false;
          for(int s=0;s<g;s++) {
            val[j][s]=T[j][s*pw[0]+off[j]];
            if(val[j][s]<INF/2)any=true;
          }
          dead=!any;
        }
        if(dead)continue;
        for(size_t i=0;i<tup.size();i++) {
          ll x=0;
          for(int j=0;j<c;j++)x+=val[j][tup[i][j]];
          if(x<best[i])best[i]=x;
        }
      }
      for(size_t i=0;i<tup.size();i++)f(orbit(c,tup[i].data()),best[i]);
    }
  }
}
struct Form {
  ll a,b,c,minimum;
};
const vector<Form> forms={{0,0,1,0},{15,-5,1,0},{18,-5,0,3},{53,-12,-3,21},{21,-4,-2,11},{129,-21,-16,71},{372,-51,-56,214},{15,51,-56,15},{60,1359,-1390,60},{0,109,-110,0}};
int main(int ac,char**av) {
  auto t0=clock();
  int x=0;
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)pairid[i][j]=pairid[j][i]=x++;
  for(int i=0;i<7;i++)for(int j=i+1;j<7;j++)for(int k=j+1;k<7;k++) {
    int p[3]={i,j,k};
    sort(p,p+3);
    do tripid[p[0]][p[1]][p[2]]=x;
    while(next_permutation(p,p+3));
    x++;
  }
  for(int k=0;k<=6;k++) {
    int b=0;
    for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)pb[k][i][j]=pb[k][j][i]=b++;
    if(k<6)for(int N=0;N<1<<k;N++)for(int E=0;E<1<<b;E++) {
      bool g=true;
      for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)if(E>>pb[k][i][j]&1&&!((N>>i&1)&&(N>>j&1)))g=false;
      if(g) {
        gid[k][{N,E}]=G[k].size();
        G[k].push_back({N,E});
      }
    }
  }
  no=0;
  for(int c=0;c<=6;c++) {
    size_t n=1;
    int k=6-c,g=G[k].size();
    for(int i=0;i<c;i++)n*=g;
    tab[c].assign(n,-1);
    for(size_t start=0;start<n;start++)if(tab[c][start]<0) {
      vector<Gr>q;
      size_t y=start;
      for(int i=0;i<c;i++) {
        q.push_back(G[k][y%g]);
        y/=g;
      }
      vector<int>pk(k);
      iota(pk.begin(),pk.end(),0);
      do {
        int h[6];
        for(int i=0;i<c;i++) {
          int N=0,E=0;
          for(int a=0;a<k;a++)if(q[i].N>>a&1)N|=1<<pk[a];
          for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)if(q[i].E>>pb[k][a][b]&1)E|=1<<pb[k][pk[a]][pk[b]];
          h[i]=gid[k].at({N,E});
        }
        sort(h,h+c);
        do {
          int&t=tab[c][nidx(c,h)];
          assert(t==-1||t==no);
          t=no;
        }while(next_permutation(h,h+c));
      }while(next_permutation(pk.begin(),pk.end()));
      no++;
    }
  }
  printf("states up to bijections: %d\n",no);
  // labelled states on {1..6}
  for(int J=0;J<64;J++) {
    int c=__builtin_popcount(J);
    vector<int>j,k;
    for(int i=0;i<6;i++)((J>>i&1)?j:k).push_back(i+1);
    ll base=0;
    for(size_t a=0;a<k.size();a++)for(size_t b=a+1;b<k.size();b++) {
      base|=1ll<<pairid[k[a]][k[b]];
      for(size_t d=b+1;d<k.size();d++)base|=1ll<<tripid[k[a]][k[b]][k[d]];
    }
    int kk=6-c;
    for(size_t n=0;n<tab[c].size();n++) {
      size_t y=n;
      ll S=base;
      for(int i=0;i<c;i++) {
        Gr q=G[kk][y%G[kk].size()];
        y/=G[kk].size();
        for(int a=0;a<kk;a++) {
          if(q.N>>a&1)S|=1ll<<pairid[j[i]][k[a]];
          for(int b=a+1;b<kk;b++)if(q.E>>pb[kk][a][b]&1)S|=1ll<<tripid[j[i]][k[a]][k[b]];
        }
      }
      lab.push_back({J<<1,tab[c][n],S});
    }
  }
  printf("labelled states %zu\n",lab.size());
  ll raw=0,rej=0;
  static int GT[7][1<<15];
  for(int k=0;k<=5;k++)for(auto&z:gid[k])GT[k][z.first.first<<10|z.first.second]=z.second;
  for(int c=1;c<=6;c++) {
    int k=6-c;
    NI[c]=G[k].size()+1;
    size_t nt=G[k].size();
    for(int i=1;i<c;i++)nt*=NI[c];
    vector<bool>seen(nt*no*66);
    for(auto&s:lab)for(int AK=0;AK<1<<k;AK++) {
      int nb=0,nl=0;
      bool bad=false;
      int e[5],ne=0;
      for(int q=c;q<6;q++)if(AK>>(q-c)&1)e[ne++]=q;
      nb=ne;
      raw+=1<<(c-1);
      for(int a=0;a<ne;a++)for(int b=a+1;b<ne;b++) {
        if(s.S>>pairid[e[a]][e[b]]&1)nl++;
        for(int d=b+1;d<ne;d++)if(s.S>>tripid[e[a]][e[b]][e[d]]&1)bad=true;
      }
      if(bad) {
        rej+=1<<(c-1);
        continue;
      }
      auto gr=[&](int w) {
        int N=0,E=0;
        for(int a=0;a<ne;a++) {
          if(s.S>>pairid[w][e[a]]&1)N|=1<<(e[a]-c);
          for(int b=a+1;b<ne;b++)if(s.S>>tripid[w][e[a]][e[b]]&1)E|=1<<pb[k][e[a]-c][e[b]-c];
        }
        return GT[k][N<<10|E];
      };
      int g6=gr(6),go[6];
      for(int o=1;o<c;o++)go[o]=1+gr(o);
      for(int AJ=0;AJ<1<<(c-1);AJ++) {
        ll t=g6;
        for(int o=1;o<c;o++)t=t*NI[c]+((AJ>>(o-1)&1)?go[o]:0);
        size_t key=((size_t)t*no+s.orb)*66+nb*11+nl;
        if(!seen[key]) {
          seen[key]=true;
          rec[c].push_back({(int)t,s.orb,nb,nl});
        }
      }
    }
    printf("children c=%d: distinct records %zu (%.1fs)\n",c,rec[c].size(),double(clock()-t0)/CLOCKS_PER_SEC);
    fflush(stdout);
  }
  printf("(child state, black set) combinations %lld, excluded by statement (2) of the lemma %lld\n",raw,rej);
  ll ns=ac>1?atoll(av[1]):200000;
  mt19937_64 rng(12345);
  bool good_all=true;
  for(auto&form:forms) {
    A=form.a;
    Bm=form.b;
    C=form.c;
    mkI();
    vector<ll>V(no,INF);
    V[tab[0][0]]=0;
    int it=0;
    bool stable=false;
    while(!stable&&it<400) {
      it++;
      mkM(V);
      auto W=V;
      combine([&](int o,ll x) {
        if(x<INF/2&&x<W[o])W[o]=x;
      });
      stable=W==V;
      V=W;
    }
    int fin=0;
    for(ll x:V)fin+=x<INF/2;
    // closing step
    auto closing=[&](const vector<ll>&U) {
      ll mn=INF;
      for(auto&s:lab)if(U[s.orb]<INF/2)for(int Q=0;Q<64;Q++) {
        int nb=0,nl=0;
        bool bad=false;
        for(int a=1;a<=6&&!bad;a++)if(Q>>(a-1)&1) {
          nb++;
          for(int b=a+1;b<=6;b++)if(Q>>(b-1)&1) {
            if(s.S>>pairid[a][b]&1)nl++;
            for(int d=b+1;d<=6;d++)if((Q>>(d-1)&1)&&(s.S>>tripid[a][b][d]&1))bad=true;
          }
        }
        if(!bad)mn=min(mn,U[s.orb]+A+Bm*nb+C*nl);
      }
      return mn;
    };
    ll mn=closing(V);
    bool good_form=stable&&V[tab[0][0]]==0&&mn==form.minimum;
    printf("form (%lld,%lld,%lld): %d rounds, states that occur %d, minimum %lld %s\n",A,Bm,C,it,fin,mn,good_form?"as in the text":"DIFFERENT");
    // literal check of random steps, children taken as labelled states, every condition from the lemmas word by word
    if(ns) {
      vector<int>fs;
      for(size_t i=0;i<lab.size();i++)if(V[lab[i].orb]<INF/2)fs.push_back(i);
      ll adm=0,lv=0,mins=INF;
      ll per[7]={0};
      for(ll z=0;z<ns;z++) {
        int c=1+rng()%6;
        ll S[6];
        ll sum=0;
        ll bl=0;
        auto P=[&](ll S,int a,int b) {
          return S>>pairid[a][b]&1;
        };
        for(int j=0;j<c;j++) {
          auto&s=lab[fs[rng()%fs.size()]];
          sum+=V[s.orb]; // relabel {1..6} -> B-j by a random bijection
          int pm[7];
          int q=1;
          for(int i=0;i<7;i++)if(i!=j)pm[q++]=i;
          for(int i=6;i>1;i--)swap(pm[i],pm[1+rng()%i]);
          ll R=0;
          for(int a=1;a<7;a++)for(int b=a+1;b<7;b++) {
            if(P(s.S,a,b))R|=1ll<<pairid[pm[a]][pm[b]];
            for(int d=b+1;d<7;d++)if(s.S>>tripid[a][b][d]&1)R|=1ll<<tripid[pm[a]][pm[b]][pm[d]];
          }
          S[j]=R;
        }
        int dens=1+rng()%7;
        for(int j=0;j<c;j++)for(int y=j+1;y<6;y++)if((int)(rng()%8)<dens)bl|=1ll<<pairid[j][y];
        auto Bk=[&](int a,int b) {
          return bl>>pairid[a][b]&1;
        };
        auto T3=[&](int j,int a,int b,int d) {
          return S[j]>>tripid[a][b][d]&1;
        };
        bool good=true;
        ll nl=0;
        for(int j=0;j<c&&good;j++)for(int a=c;a<6;a++)for(int b=a+1;b<6;b++)if(Bk(j,a)&&Bk(j,b)) {
          if(P(S[j],a,b))nl++;
          for(int d=b+1;d<6;d++)if(Bk(j,d)&&T3(j,a,b,d))good=false;
        }
        for(int j=0;j<c&&good;j++)for(int k=j+1;k<c;k++)if(Bk(j,k))for(int a=c;a<6;a++)if(Bk(j,a)&&Bk(k,a)) {
          if(P(S[j],k,a)&&P(S[k],j,a))nl++;
          for(int b=a+1;b<6;b++)if(Bk(j,b)&&Bk(k,b)&&T3(j,k,a,b)&&T3(k,j,a,b))good=false;
        }
        if(!good)continue;
        adm++;
        per[c]++;
        int h[6];
        int kk=6-c;
        for(int j=0;j<c;j++) {
          int N=0,E=0;
          for(int a=c;a<6;a++) {
            if(Bk(j,a)&&P(S[j],a,6))N|=1<<(a-c);
            for(int b=a+1;b<6;b++)if(Bk(j,a)&&Bk(j,b)&&T3(j,a,b,6))E|=1<<pb[kk][a-c][b-c];
          }
          h[j]=gid[kk].at({N,E});
        }
        ll sl=sum+A*c+Bm*__builtin_popcountll(bl)+C*nl-V[orbit(c,h)];
        if(sl<0)lv++;
        mins=min(mins,sl);
      }
      good_form&=lv==0;
      printf("   literal random steps %lld, admissible %lld (c=1..6: %lld %lld %lld %lld %lld %lld), violations %lld, smallest slack %lld (%.1fs)\n",ns,adm,per[1],per[2],per[3],per[4],per[5],per[6],lv,mins,double(clock()-t0)/CLOCKS_PER_SEC);
      fflush(stdout);
    }
    good_all&=good_form;
  }
  puts(good_all?"all correct":"FAILED");
  return !good_all;
}
