"""
lk is non-degenerate, and the invariance and symmetry checks of invariance.py, on realizations of the
combinatorial types with g_2 >= 1, with lk_random.py.  Needs gmpy2 and the downloaded lists.

  python3 census.py MODE NMIN NMAX G2MAX TIMELIMIT [STEP]      MODE = full | light | dependent

  full        every type with NMIN..NMAX vertices and 1 <= g_2 <= G2MAX: all checks and the rank
  light       the same types: the rank, and one change of triangulations, paths and bounding chain
  dependent   as light, for the 126 realizations whose incidence equations are dependent
TIMELIMIT in seconds; STEP: every STEP-th type.  Used for the text:
  python3 census.py full 6 7 99 3600        16 types (3 s)
  python3 census.py full 8 8 99 3600        1054 types (5 minutes)
  python3 census.py dependent 6 9 99 3600   126 realizations (15 s)
"""
import sys, re, time, random, os, collections
from lk_random import *
from examples import rand_gl5, apply
import invariance
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import paths
HEAD = re.compile(r'^\((\d+), (\d+), (\d+), (\d+)\) (\d+) (\[\[.*\]\])\s*$')
def parse(line):
    m = HEAD.match(line)
    f = tuple(int(m.group(i)) for i in (1,2,3,4)); f03=int(m.group(5))
    s = re.sub(r'QQ\((\d+)\)', r'\1', m.group(6))
    pts = [[Q(x.strip()) for x in row.split(',')] for row in s[2:-2].split('], [')]
    return f, f03, pts
def light(V, seed):
    r = random.Random(seed)
    C0 = Cone(V); Ls=C0.stresses(); Ms=C0.dual_stresses(); A0=C0.lk_matrix(Ls,Ms)
    s=r.randint(1,10**6)
    C3 = Cone(V, seedT=s, seedTs=s+1, seedside=s+2)
    L3 = [psi(L, C0.planar_P(), C3.bars, C0.n) for L in Ls]
    M3 = [psi(M, C0.planar_Pstar(), C3.sbar_list, C0.m) for M in Ms]
    ok = C3.lk_matrix(L3, M3, rngY=random.Random(s)) == A0
    return C0, A0, ok
mode=sys.argv[1]; nmin=int(sys.argv[2]); nmax=int(sys.argv[3]); g2max=int(sys.argv[4]); TL=float(sys.argv[5])
step=int(sys.argv[6]) if len(sys.argv)>6 else 1
t0=time.time(); stats=collections.Counter(); stopped=False
want=None
if mode=='dependent':
    want=set()
    for ln in open(paths.data_file('dependent-incidence-equations.tsv')).read().split('\n')[1:]:
        c=ln.split('\t')
        if len(c)>4 and int(c[4])>0: want.add((int(c[0]),int(c[1])))
    print('dependent rows', len(want))
for n in range(nmin, nmax+1):
    with open(paths.firsching_file(n)) as fh:
        cnt=0
        for ln, line in enumerate(fh, 1):
            m = HEAD.match(line)
            f = tuple(int(m.group(i)) for i in (1,2,3,4)); f03=int(m.group(5))
            g2 = f03-3*(f[0]+f[3])+10
            if want is not None:
                if (n,ln) not in want: continue
            else:
                if g2<1 or g2>g2max: continue
                cnt+=1
                if cnt%step: continue
            if time.time()-t0>TL: stopped=True; break
            f,f03,pts = parse(line)
            V = cone_from_points(pts)
            if mode=='full':
                res, C0, A0 = invariance.invariance('n%d line %d'%(n,ln), V, nrep=1, seed=ln, verbose=False)
                assert C0.fvec==f and C0.g2==g2
                bad=[k for k in ('Y','side','T','Tstar','planarM','GLplus','GLminus','minusV') if not res[k]]
                okk = not bad; dual=res['dual']; rk=res['rank']; dt=res['det']
            else:
                C0, A0, okk = light(V, ln)
                assert C0.fvec==f and C0.g2==g2
                rk = rank(A0, g2); dt = matdet(A0); dual='-'; bad=[]
            stats['types']+=1; stats['g2=%d'%g2]+=1; stats['vertices=%d'%n]+=1
            stats['nondegenerate' if rk==g2 else 'DEGENERATE']+=1
            stats['invariance ok' if okk else 'INVARIANCE FAILED']+=1
            if mode=='full': stats['dual '+dual]+=1
            print(n, ln, f, 'g2', g2, 'rank', rk, 'det', dt, 'inv', okk, bad, dual, flush=True)
    if stopped: break
if stopped: print('STOPPED EARLY at', n, ln)
for k in sorted(stats): print('%s\t%d'%(k, stats[k]))
print('time %.1f'%(time.time()-t0))
N=stats['types']
ok = (not stopped) and N>0 and stats['nondegenerate']==N and stats['invariance ok']==N and (mode!='full' or stats['dual +transpose']==N)
print('census %s %d-%d: %d types, nondegenerate %d, invariance ok %d,%s complete: %s' % (mode, nmin, nmax, N, stats['nondegenerate'],
      stats['invariance ok'], (' dual +transpose %d,' % stats['dual +transpose']) if mode=='full' else '', ok))
sys.exit(0 if ok else 1)
