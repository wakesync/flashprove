"""One fixed Q12/Q20 router; independent construction for each process."""
from decimal import Decimal, ROUND_HALF_UP, localcontext
import numpy as np
import sys
from inputs import OLD
sys.path.insert(0,str(OLD))
import inkcore as ic

LO, HI = -64*4096, 64*4096
Q = 2**20


class Reject(ValueError):
    def __init__(self, site, **details):
        self.site, self.details = site, details
        super().__init__(site)


def require(ok, site, **details):
    if not ok: raise Reject(site, **details)


def table():
    with localcontext() as ctx:
        ctx.prec=50
        one=Decimal(1); scale=Decimal(Q); grid=Decimal(4096)
        def entry(k):
            value=scale/(one+(-Decimal(k)/grid).exp())
            return int(value.to_integral_value(rounding=ROUND_HALF_UP))
        t=np.fromiter((entry(k) for k in range(LO,HI)),dtype='<u4',count=HI-LO)
    require(t.nbytes==2097152 and t[0]==0 and t[-1]==Q and t[-LO]==Q//2 and (t[1:]>=t[:-1]).all(),'table construction')
    return t


def shift(acc,k):
    # Python-integer bound before using the historical int64 rq implementation.
    mag=max(abs(int(acc.min())),abs(int(acc.max())))
    bound=(mag + (1 << (k-1))) if k>=1 else (mag << -k)
    require(bound<2**63 and k<63,'requantization overflow',shift=k)
    return ic.rq(acc,k)


def route(keys,bias,t):
    bad=(keys<LO)|(keys>=HI)
    if bad.any():
        i,j=np.argwhere(bad)[0]; raise Reject('router key domain',token=int(i),expert=int(j),events=int(bad.sum()),denominator=int(keys.size))
    scores=t[keys-LO].astype(np.int64)
    # F32 input is exactly representable in float64. 2^20 scales without loss.
    rounded=np.rint(bias.astype(np.float64)*Q)
    require(np.isfinite(rounded).all() and (np.abs(rounded)<2**62).all(),'bias conversion')
    bias_i=rounded.astype(np.int64); corrected=scores+bias_i[None,:]
    selected=ic.topk_lowest(corrected,8)
    s=np.take_along_axis(scores,selected,1); mass=s.sum(1,keepdims=True)
    if (mass<=0).any(): raise Reject('zero mass',token=int(np.flatnonzero(mass<=0)[0]),events=int((mass<=0).sum()),denominator=len(mass))
    require((mass<=8*Q).all(),'mass bound')
    weights=(2*8*8192*s+mass)//(2*mass)
    require((weights>=0).all() and (weights<=65536).all(),'weight bound')
    return selected,weights,corrected,bias_i


def fixtures(t):
    keys=np.zeros((1,128),dtype=np.int64); bias=np.zeros(128,dtype=np.float32)
    ids,w,_,_=route(keys,bias,t)
    require(ids.tolist()==[list(range(8))] and (w==8192).all(),'exact tie')
    bias[8]=1/Q
    ids,w,_,_=route(keys,bias,t)
    require(ids.tolist()==[list(range(7))+[8]] and (w==8192).all(),'weak margin')
    keys[0,:2]=[LO,HI-1]; route(keys,bias,t)
    rejected=[]
    for key,all_keys,site in [(LO-1,False,'router key domain'),(HI,False,'router key domain'),(LO,True,'zero mass')]:
        x=keys.copy()
        if all_keys: x.fill(key)
        else: x[0,0]=key
        try: route(x,bias,t)
        except Reject as err:
            require(err.site==site,'wrong fixture rejection'); rejected.append(dict(key=key,all_keys=all_keys,site=site,**err.details))
        else: raise Reject('invalid fixture accepted',key=key,expected_reject=site)
    return dict(exact_tie='lowest eight',weak_margin='ID 8 replaces 7, weights unchanged',valid_endpoints=[LO,HI-1],rejections=rejected)
