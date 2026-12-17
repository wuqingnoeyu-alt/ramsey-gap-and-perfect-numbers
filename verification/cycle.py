"""Compare the published labels against the actual graph on the new vertices."""
import re
from pathlib import Path
from extension import alpha, stable, check
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
paper = Path(__file__).resolve().parents[1] / 'paper'
labels = ['p0','q0','p1','q1']
def mask(cycle):
    assert len(cycle)==5 and cycle[0]==cycle[-1] and set(cycle)==set(labels)
    result = [0]*4
    for x,y in zip(cycle,cycle[1:]):
        i,j = labels.index(x),labels.index(y)
        result[i] |= 1<<j
        result[j] |= 1<<i
    return result

tex = (paper/'ramsey.tex').read_text()
cycle = re.findall('[pq][01]',tex.split('cycle $p_0')[-1].split('$')[0].replace('_',''))
cycle.insert(0,'p0')
assert mask(cycle)==[12,12,3,3]
diagram = tex.split(r'\begin{picture}')[1].split(r'\end{picture}')[0]
for xy,v,bxy,b in [('128,58','p_0','6,61','X_0'),('211,58','p_1','272,61','X_1'),
                   ('211,22','q_0','272,3',r'\{x_0\}\cup D_0'),
                   ('128,22','q_1','6,3',r'\{x_1\}\cup D_1')]:
    assert '('+xy+'){$'+v+'$}' in diagram
    assert '('+bxy+r'){\framebox(72,22){$'+b+'$}}' in diagram
for lang in ('EN','ZH'):
    html=(paper/f'Ramsey-{lang}.html').read_text()
    data=html.translate(str.maketrans('₀₁','01'))
    body=re.sub('<[^>]*>','',data.split('<svg')[0])
    seq=re.findall('[pq][01]',body)
    if lang=='ZH': seq.append(seq[0])
    assert mask(seq)==mask(cycle)
    assert re.findall(r'>([^<>]+)</text>',data.split('<svg')[1].split('</svg>')[0])==[
        'X0','p0','{x1} ∪ D1','q1','{x0} ∪ D0','q0','X1','p1']
print('PASS: TeX and both HTML cycles, corner labels and old neighborhoods.')
# v1.0 negative control. Vertices 0,...,7, c=2, original y=5, u=6, v=7.
# Common remote neighbor 3 switches roots to (2,6), auxiliaries to (7,3).
g=(40,80,224,193,130,5,14,28)
assert all(stable(g,row) for row in g) and alpha(g,255)==3 and check(g,2)==1
x,y,u,v=2,6,7,3
L=255 & ~(g[x]|g[y])
adj=[g[x]^(1<<y),(1<<x)|(L&g[u]),g[y]^(1<<x),(1<<y)|(L&g[v])]
for order, target in [(['p0','q1','p1','q0','p0'],5),(cycle,4)]:
    h=[row|sum(256<<j for j,a in enumerate(adj) if a>>i&1) for i,row in enumerate(g)]
    h.extend(a|(m<<8) for a,m in zip(adj,mask(order)))
    assert all(stable(h,row) for row in h)
    assert alpha(h,4095)==target
    assert stable(h,sum(1<<i for i in (0,2,4,8,10))) == (target==5)
    print(' '.join(order),'alpha =',target)
