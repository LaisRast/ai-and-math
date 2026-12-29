// The potentials for the cone A_5 (the large vectors for d = 5): checks all steps.
// Usage: dimension_5_potentials data/potential_321.txt   (or 336, 351, 573)
//
// Data file: first line the linear form l = (l_0, ..., l_3) and the number 100 theta; then one line for each orbit of states with
// a finite potential: the state as a number S and V(S). A state is a set of subsets D of T = {0, ..., 4}; bit D of S tells
// whether the subset with the bit mask D is in the state.
// The program checks V(state of the result) <= sum of the V of the parts + cost of the step for all steps at simplices, hs(6),
// pyr(hs(5)) and pyr^2(K), and computes the minimum over the last gluing. For pyr^2(K) with f_1(K) >= 15 this is done with the
// charges of the text; the octahedron is done case by case.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
typedef unsigned u;
const ll I=1e12;
#define pc __builtin_popcount
unordered_map<u,ll> V;
vector<pair<u,ll>> L;
ll l[4],w[4];
ll slack;
long cases;
bool in(u S,int D) {
  return S>>D&1;
}
void need(u S,ll val,const char*s) {
  if(val>=I/2)return;
  cases++;
  auto it=V.find(S);
  if(it==V.end()) {
    printf("NOVALUE %s %u\n",s,S);
    exit(1);
  }
  if(val<it->second) {
    printf("FAIL %s %u %lld<%lld\n",s,S,val,it->second);
    exit(1);
  }
  slack=min(slack,val-it->second);
}
void rep(const char*s) {
  printf("%s ok cases %ld minslack %lld\n",s,cases,slack);
  slack=I;
  cases=0;
}
void simplices() {
  for(int s=0;s<=5;s++) {
    // J={0..s-1}, K={s..4}; v=5. Child j lives on B-{j}; label positions: element e of B-j <-> position
    int K=31&~((1<<s)-1);
    if(!s) {
      need(0x7ffffffe,0,"s0");
      rep("simplex s=0");
      continue;
    }
    // signature of child j: bit list of X subset K (index X>>s) for v and for every k in J-j
    int nk=1<<(5-s);
    typedef vector<u> Sig;
    vector<vector<pair<Sig,ll>>> ch(s);
    for(int j=0;j<s;j++) {
      map<Sig,ll> M;
      int pos[6],t=0;
      for(int e=0;e<6;e++) if(e!=j) pos[e]=t++;
      auto conv=[&](int D) {
        int r=0;
        for(int e=0;e<6;e++)if(D>>e&1)r|=1<<pos[e];
        return r;
      };
      vector<int> cX(nk),cv(nk);
      vector<vector<int>> ck(s,vector<int>(nk));
      for(int X=0;X<nk;X++) {
        cX[X]=conv(X<<s);
        cv[X]=conv(X<<s|32);
        for(int k=0;k<s;k++)if(k!=j)ck[k][X]=conv(X<<s|1<<k);
      }
      for(auto&[S,v]:L) for(int a=0;a<nk;a++) {
        ll c=v+w[0]+w[1]*pc(a);
        bool ok=true;
        Sig g(s+1,0);
        for(int X=a;;X=(X-1)&a) {
          int n=pc(X)+1; // D'={j}+X
          if(n>=3&&in(S,cX[X])) {
            if(n==5)ok=false;
            else c+=w[n-1];
          }
          if(X&&pc(X)<=3&&in(S,cv[X]))g[s]|=1u<<X;
          for(int k=0;k<s;k++)if(k!=j&&X&&in(S,ck[k][X]))g[k]|=1u<<X;
          if(!X)break;
        }
        if(!ok)continue;
        auto it=M.find(g);
        if(it==M.end())M[g]=c;
        else it->second=min(it->second,c);
      }
      ch[j].assign(M.begin(),M.end());
    }
    auto pairc=[&](u x,u y) {
      ll q=w[1];
      for(int X=1;X<nk;X++)if((x&y)>>X&1) {
        int n=pc(X)+2;
        if(n==5)return 0LL;
        q+=w[n-1];
      }
      return min(q,0LL);
    };
    u base=0;
    for(int D=1;D<31;D++) if(!(D&~K)||pc(D)==1)base|=1u<<D;
    vector<int> id(s);
    function<void(int,ll,u)> go=[&](int j,ll c,u o) {
      if(j==s) {
        need(o,c,"simplex");
        return;
      }
      for(size_t i=0;i<ch[j].size();i++) {
        id[j]=i;
        auto&g=ch[j][i];
        ll q=c+g.second;
        for(int k=0;k<j;k++)q+=pairc(g.first[k],ch[k][id[k]].first[j]);
        u p=o;
        for(int X=1;X<nk;X++)if(g.first[s]>>X&1)p|=1u<<(X<<s|1<<j);
        go(j+1,q,p);
      }
    };
    go(0,0,base);
    char b[60];
    sprintf(b,"simplex s=%d (signatures %zu)",s,ch[0].size());
    rep(b);
  }
}
ll own(u S,int A,int skipmask3) {
  ll c=w[0]+w[1]*pc(A);
  for(int D=A;D;D=(D-1)&A) {
    int n=pc(D);
    if((n==2||n==3)&&in(S,D)&&!(n==3&&skipmask3&&!(D&1)))c+=w[n];
  }
  return c;
}
void hs6() {
  // child i=0..4, root 5; position of x_ij in T_i = rank of j
  vector<ll> best(32*5,I);
  vector<vector<ll>> B(5,vector<ll>(64,I));
  for(auto&[S,v]:L)for(int A=0;A<32;A++) {
    int f=0;
    for(int p=0;p<5;p++) {
      int D=31^(1<<p);
      if((D&~A)==0&&in(S,D))f|=1<<p;
    }
    ll c=v+own(S,A,0);
    for(int i=0;i<5;i++) {
      int g=0;
      for(int p=0;p<5;p++)if(f>>p&1)g|=1<<(p<i?p:p+1);
      B[i][g]=min(B[i][g],c);
    }
  }
  for(int i=0;i<5;i++)B[i][0]=min(B[i][0],0LL);
  u base=0;
  for(int D=1;D<31;D++)if(pc(D)<=3)base|=1u<<D;
  int f[5];
  function<void(int,ll,u)> go=[&](int i,ll c,u o) {
    if(i==5) {
      need(o,c,"hs6");
      return;
    }
    for(int g=0;g<64;g++)if(B[i][g]<I) {
      bool ok=true;
      for(int k=0;k<i;k++)if((g>>k&1)&&(f[k]>>i&1))ok=false;
      if(!ok)continue;
      f[i]=g;
      go(i+1,c+B[i][g],g>>5&1?o|1u<<(31^(1<<i)):o);
    }
  };
  go(0,90*l[2],base);
  rep("hs(6)");
}
void phs5() {
  // position 0 = o, 1+rank of j; child i=0..3, root 4
  vector<vector<ll>> B(4,vector<ll>(81*3,I));
  int p3[5]={1,3,9,27,81};
  for(auto&[S,v]:L)for(int A=0;A<32;A++) {
    ll c=v+own(S,A,1);
    int f[4];
    for(int p=0;p<4;p++) {
      int D=30^(2<<p);
      f[p]=0;
      if((D&~A)==0&&in(S,D)) {
        f[p]=1;
        if((A&1)&&in(S,D|1))f[p]=2;
      }
    }
    for(int i=0;i<4;i++) {
      int g=0;
      for(int p=0;p<4;p++)g+=f[p]*p3[p<i?p:p+1];
      B[i][g]=min(B[i][g],c);
    }
  }
  for(int i=0;i<4;i++)B[i][0]=min(B[i][0],0LL);
  u base=0;
  for(int D=1;D<31;D++)if(pc(D)<=2||(pc(D)==3&&(D&1)))base|=1u<<D;
  int f[4];
  map<u,ll> out;
  function<void(int,ll,u)> go=[&](int i,ll c,u o) {
    if(i==4) {
      auto it=out.find(o);
      if(it==out.end())out[o]=c;
      else it->second=min(it->second,c);
      return;
    }
    for(int g=0;g<243;g++)if(B[i][g]<I) {
      ll q=c+B[i][g];
      bool ok=true;
      for(int k=0;k<i;k++) {
        int x=g/p3[k]%3,y=f[k]/p3[i]%3;
        if(x==2&&y==2)ok=false;
        else if(x&&y)q+=w[3];
      }
      if(!ok)continue;
      f[i]=g;
      int r=g/81;
      u p=o;
      int D=30^(2<<i);
      if(r)p|=1u<<D;
      if(r==2)p|=1u<<(D|1);
      go(i+1,q,p);
    }
  };
  go(0,30*(l[1]+l[2]),base);
  for(auto&[S,c]:out)need(S,c,"phs5");
  rep("pyr(hs(5))");
}
void closing() {
  ll mu=I;
  set<u> seen;
  int orb=0;
  for(auto&[S,v]:L) {
    if(seen.count(S))continue;
    orb++;
    int p[5]={0,1,2,3,4};
    do {
      u t=0;
      for(int D=1;D<31;D++)if(in(S,D)) {
        int e=0;
        for(int i=0;i<5;i++)if(D>>i&1)e|=1<<p[i];
        t|=1u<<e;
      }
      seen.insert(t);
    }while(next_permutation(p,p+5));
    for(auto&[R,x]:L) {
      u C=S&R;
      for(int A=0;A<32;A++) {
        ll c=v+x+w[0]+w[1]*pc(A);
        bool ok=true;
        for(int D=A;D;D=(D-1)&A)if(in(C,D)) {
          int n=pc(D);
          if(n==4) {
            ok=false;
            break;
          }
          if(n==2||n==3)c+=w[n];
        }
        if(ok)mu=min(mu,c);
      }
    }
  }
  printf("closing: orbits %d min %lld\n",orb,mu);
}
// ---- E*K.  positions 0,1=E; 2,3,4 = corners of the triangle; edge i = opposite to corner i.  all numbers scaled by Z
const ll Z=12000;
ll TH;
int sing(int P) {
  return (P>>1&1)+(P>>2&1);
}
// profile = bitmask over X in {0,1,2,3}
ll h_(int P) {
  ll j3=w[1]+2*w[2]+w[3];
  if(P>>3&1||sing(P)==2)return Z/2*j3;
  if(sing(P)==1)return Z/2*w[1];
  return Z*w[1]-Z/2*j3;
}
ll econ(int P) {
  return w[1]+w[2]*sing(P)+w[3]*(P>>3&1);
}
ll vcon(int P) {
  return P&1?w[2]+w[3]*sing(P):0;
}
ll charge(int P) {
  ll m=min({0LL,(ll)w[2],vcon(P)});
  return P&1?m*(P>>3&1?100-TH:TH)*(Z/100):0;
}
struct Ty {
  int e[3],v[3];
  ll c;
};
vector<Ty> Tys;
// table: role code (3 roles base 3), special mask, query q: 0 none, 1..3 edge q-1, 4..6 corner q-4, profile
ll tab[27][8][7][16];
int cr2(int r) {
  int t=0;
  for(int i=0;i<3;i++) {
    t+=(r%3==1)?2:1;
    r/=3;
  }
  return t;
}
void pyr2() {
  int PE[]={1,3,5,7,15},PV[]={0,1,3,5,7,15};
  for(int P:PE)for(int Q:PE)if(h_(P)+h_(Q)>Z*econ(P&Q)) {
    puts("h charge FAIL");
    exit(1);
  }
  for(int P:PV)for(int Q:PV)if(!((P&Q)>>3&1)&&(P&Q&1)&&charge(P)+charge(Q)>Z*vcon(P&Q)) {
    puts("special charge FAIL");
    exit(1);
  }
  map<array<int,6>,ll> M;
  for(auto&[S,v]:L)for(int A=0;A<4;A++) {
    array<int,6>k;
    for(int i=0;i<3;i++) {
      int e=0,q=0;
      for(int X=0;X<4;X++)if(!(X&~A)) {
        if(in(S,X|4<<i))e|=1<<X;
        if(in(S,X|(28^(4<<i))))q|=1<<X;
      }
      k[i]=e;
      k[3+i]=q;
    }
    ll c=v+w[0]+w[1]*pc(A)+((A==3&&in(S,3))?w[2]:0);
    auto it=M.find(k);
    if(it==M.end())M[k]=c;
    else it->second=min(it->second,c);
  }
  for(auto&x:tab)for(auto&y:x)for(auto&z:y)for(auto&t:z)t=(ll)4e18;
  for(auto&[k,c0]:M)for(int r=0;r<27;r++) {
    int ro[3]={r%3,r/3%3,r/9};
    ll c=Z*c0;
    for(int i=0;i<3;i++)c+=ro[i]==1?Z*econ(k[i]):ro[i]==2?h_(k[i]):0;
    for(int m=0;m<8;m++) {
      bool ok=true;
      ll d=c;
      for(int i=0;i<3;i++)if(m>>i&1) {
        if(ro[(i+1)%3]!=1||ro[(i+2)%3]!=1)ok=false;
        else d+=charge(k[3+i]);
      }
      if(!ok)continue;
      auto up=[&](int q,int P) {
        tab[r][m][q][P]=min(tab[r][m][q][P],d);
      };
      up(0,0);
      for(int i=0;i<3;i++) {
        up(1+i,k[i]);
        up(4+i,k[3+i]);
      }
    }
  }
  const ll BIG=(ll)4e18;
  ll G=-BIG;
  for(int r=0;r<27;r++)for(int m=0;m<8;m++)if(tab[r][m][0][0]<BIG) {
    ll y=-2*tab[r][m][0][0],n=cr2(r);
    if(y%n)puts("rounding");
    G=max(G,y/n);
  }
  ll a=l[0]+2*l[1]+l[2],b=l[1]+2*l[2]+l[3];
  printf("types %zu gamma %.4f (a+b)/2 %.1f a %lld b %lld\n",M.size(),G/(double)Z,(a+b)/2.0,a,b);
  auto red=[&](int r,ll t) {
    return t+G/2*cr2(r);
  };
  if(G%2)puts("odd gamma");
  // outputs
  auto state=[&](int*e,int*v) {
    u o=1u<<3;
    for(int i=0;i<5;i++)o|=1u<<(1<<i);
    for(int i=0;i<3;i++)for(int X=0;X<4;X++) {
      if(e[i]<0||e[i]>>X&1)o|=1u<<(X|4<<i);
      if(v[i]>=0&&v[i]>>X&1)o|=1u<<(X|(28^(4<<i)));
    }
    return o;
  };
  auto chk=[&](u S,ll val,const char*s) {
    auto it=V.find(S);
    if(it==V.end()) {
      printf("NOVALUE %s\n",s);
      exit(1);
    }
    cases++;
    ll d=val-Z*it->second;
    if(d<0) {
      printf("FAIL %s\n",s);
      exit(1);
    }
    slack=min(slack,d);
  };
  // lemma: K not the octahedron
  ll rw=BIG,rhop=BIG,opn=BIG;
  map<int,ll> adj,opp;
  for(int r=0;r<27;r++) {
    int ro[3]={r%3,r/3%3,r/9};
    for(int m=0;m<8;m++) {
      ll t=tab[r][m][0][0];
      if(t>=BIG)continue;
      ll q=red(r,t);
      if(!ro[0]||!ro[1]||!ro[2])rw=min(rw,q);
      if(r!=13)rhop=min(rhop,q);
      for(int P=0;P<16;P++) {
        if(ro[0]==0&&tab[r][m][1][P]<BIG) {
          ll y=red(r,tab[r][m][1][P]);
          if(!adj.count(P)||y<adj[P])adj[P]=y;
        }
        if(ro[1]==1&&ro[2]==1&&!(m&1)&&tab[r][m][4][P]<BIG) {
          ll y=red(r,tab[r][m][4][P]);
          if(!(P&1))opn=min(opn,y);
          else if(!opp.count(P)||y<opp[P])opp[P]=y;
        }
      }
    }
  }
  ll per=(a+b)*Z/2,g=min({2*G,opn,G/2+rw,(a-b)*Z/2+min(G,2*rhop),(a-b)*Z+per-G});
  printf("g %.3f\n",g/(double)Z);
  vector<int> Ee{-1},Vv{-1};
  for(auto&x:adj)Ee.push_back(x.first);
  for(auto&x:opp)Vv.push_back(x.first);
  for(int e0:Ee)for(int e1:Ee)for(int e2:Ee)for(int v0:Vv)for(int v1:Vv)for(int v2:Vv) {
    int e[]={e0,e1,e2},v[]={v0,v1,v2};
    ll x=15*(per-G)-6*b*Z+3*G;
    bool ok=true;
    for(int i=0;i<3;i++) {
      if(e[i]>=0)x+=adj[e[i]]-G/2;
      bool fr=e[(i+1)%3]<0&&e[(i+2)%3]<0;
      if(v[i]>=0) {
        ok&=fr;
        x+=opp[v[i]];
      } else if(fr)x+=g;
    }
    if(ok)chk(state(e,v),x,"K");
  }
  printf("general K ok cases %ld slack %.3f\n",cases,slack/(double)Z);
  cases=0;
  slack=BIG;
  // octahedron: vertices 2i+s, faces by signs; root = 000
  long conf=0;
  int ed[12][2],ne=0;
  for(int x=0;x<6;x++)for(int y=x+1;y<6;y++)if(x/2!=y/2&&((x&1)||(y&1))) {
    ed[ne][0]=x;
    ed[ne++][1]=y;
  }
  if(ne!=9)puts("edges?");
  auto eid=[&](int x,int y) {
    if(x>y)swap(x,y);
    for(int k=0;k<9;k++)if(ed[k][0]==x&&ed[k][1]==y)return k;
    return -1;
  };
  for(int sm=0;sm<128;sm++) {
    vector<int> F;
    for(int f=1;f<8;f++)if(sm>>(f-1)&1)F.push_back(f);
    int cnt[9]={0},fe[8][3],fv[8][3];
    for(int f=1;f<8;f++)for(int i=0;i<3;i++)fv[f][i]=2*i+(f>>i&1);
    for(int f=1;f<8;f++)for(int i=0;i<3;i++)fe[f][i]=eid(fv[f][(i+1)%3],fv[f][(i+2)%3]);
    for(int f:F)for(int i=0;i<3;i++)if(fe[f][i]>=0)cnt[fe[f][i]]++;
    for(int B=0;B<512;B++) {
      bool ok=true;
      for(int k=0;k<9;k++)if((B>>k&1)&&!cnt[k])ok=false;
      if(!ok)continue;
      conf++;
      int rv[6]={0},bv[6]={0};
      for(int f:F)for(int i=0;i<3;i++)rv[fv[f][i]]++;
      for(int k=0;k<9;k++)if(B>>k&1) {
        bv[ed[k][0]]++;
        bv[ed[k][1]]++;
      }
      int e[3]={-1,-1,-1},v[3]={-1,-1,-1};
      struct Sl {
        int q,r,m;
      };
      vector<Sl> sl;
      ll x=6*a*Z;
      for(int f:F) {
        int r=0,p=1,m=0;
        for(int i=0;i<3;i++) {
          int k=fe[f][i],t=(k<0||!(B>>k&1))?0:cnt[k];
          r+=p*t;
          p*=3;
          int y=fv[f][i];
          if(bv[y]==4&&rv[y]==2)m|=1<<i;
        }
        int q=0;
        if(pc(f)==1)q=1+__builtin_ctz(f);
        else if(pc(f)==2) {
          int i=__builtin_ctz(7^f);
          if(rv[2*i]==1&&bv[2*i]==2)q=4+i;
        }
        if(q)sl.push_back({q,r,m});
        else x+=tab[r][m][0][0];
      }
      function<void(size_t,ll)> go=[&](size_t k,ll c) {
        if(k==sl.size()) {
          chk(state(e,v),c,"oct");
          return;
        }
        auto s=sl[k];
        for(int P=0;P<16;P++) {
          ll t=tab[s.r][s.m][s.q][P];
          if(t>=BIG)continue;
          int&z=s.q<4?e[s.q-1]:v[s.q-4];
          z=P;
          go(k+1,c+t);
          z=-1;
        }
      };
      go(0,x);
    }
  }
  printf("octahedron ok configurations %ld cases %ld slack %.3f\n",conf,cases,slack/(double)Z);
}
int main(int c,char**v) {
  if(c!=2) {
    puts("usage: dimension_5_potentials data/potential_321.txt");
    return 1;
  }
  ifstream f(v[1]);
  string s;
  getline(f,s);
  {
    stringstream q(s);
    for(int i=0;i<4;i++)q>>l[i];
    q>>TH;
  }
  w[0]=10*l[0];
  w[1]=6*l[1]-4*l[0];
  w[2]=l[0]-6*l[1]+3*l[2];
  w[3]=3*l[1]-6*l[2]+l[3];
  u S;
  ll x;
  slack=I;
  ll mn=I;
  while(f>>S>>x) {
    mn=min(mn,x);
    int p[5]={0,1,2,3,4};
    do {
      u t=0;
      for(int D=1;D<31;D++)if(in(S,D)) {
        int e=0;
        for(int i=0;i<5;i++)if(D>>i&1)e|=1<<p[i];
        t|=1u<<e;
      }
      auto it=V.find(t);
      if(it!=V.end()&&it->second!=x) {
        puts("inconsistent");
        return 1;
      }
      V[t]=x;
    }while(next_permutation(p,p+5));
    if(S&1u||S>>31) {
      puts("bad bits");
      return 1;
    }
  }
  for(auto&p:V)L.push_back(p);
  printf("form %lld %lld %lld %lld  w %lld %lld %lld %lld labelled %zu minV %lld V(simplex) %lld\n",l[0],l[1],l[2],l[3],w[0],w[1],w[2],w[3],L.size(),mn,V.at(0x7ffffffe));
  simplices();
  hs6();
  phs5();
  closing();
  pyr2();
  puts("all correct");
}
