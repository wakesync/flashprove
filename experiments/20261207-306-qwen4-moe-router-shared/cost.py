"""Independent shape ledger per token (not a constraint estimator)."""
from collections import Counter

layer = Counter()
for row in range(256):
    layer['router MAC'] += 2048
    layer['exp naive'] += 1
    layer['rank slots'] += 1
for expert in range(9):
    branch = 'shared' if expert == 8 else 'routed'
    for row in range(512):
        layer[f'{branch} MAC'] += 2*2048
        layer['SiLU'] += 1
        layer['SwiGLU products'] += 1
    for row in range(2048):
        layer[f'{branch} MAC'] += 512
        layer[f'{branch} broadcast'] += 1
    if expert < 8:
        layer['exp selected'] += 1
        layer['division'] += 1
layer.update({'shared gate MAC':2048,'sigmoid':1,'renorm sum additions':7})
assert layer == {'router MAC':524288,'exp naive':256,'rank slots':256,'routed MAC':25165824,'shared MAC':3145728,'SiLU':4608,'SwiGLU products':4608,'routed broadcast':16384,'shared broadcast':2048,'exp selected':8,'division':8,'shared gate MAC':2048,'sigmoid':1,'renorm sum additions':7}
assert 7+248+1 == layer['rank slots']
for name,count in layer.items():
    print(name,count,40*count,sep=' | ')
macs = sum(v for k,v in layer.items() if k.endswith(' MAC'))
assert macs == 28837888
print('MACs per layer, 40 layers, with Q4a:',macs,40*macs,40*macs+342360064)
table = 256*3*2048*512*2
assert table == 1536*(1<<20) and 40*table == 60*(1<<30)
print('Routed BF16 bytes, active per layer / full per layer / full 40:', table//32, table,40*table)
