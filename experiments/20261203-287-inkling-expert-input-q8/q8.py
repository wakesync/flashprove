"""W compute with only expert conversion, associated guards and rescaling changed.
The reference, router, selected-unit accounting and scoring statements match W.
"""
from widened import (np, EXPERT_SITES, Q, base, convert, ic, load, project,
                     ratios, require, route, router_input, shift, value)


def expert_input(u):
    raw = convert(u, 8, 'expert input')
    m = np.clip(raw, -8188, 8188)
    return m, raw != m


def dot(m, weight, k, site):
    require(m.ndim == weight.ndim == 2 and m.shape[1] == weight.shape[1] == 2304,
            'expert contraction dimension')
    # The biased lookup index admits 0..16376; remaining seven codes invalid.
    require(m.min() >= -8188 and m.max() <= 8188 and np.max(np.abs(weight)) <= 4095,
            'expert dot operand range')
    bound = m.shape[1] * 8188 * 4095
    require(k == 13 and bound + (1 << (k-1)) < (1 << 37) < (1 << 53) < (1 << 63),
            'expert partial sum and rounding offset bound')
    return shift(ic.imatmul(m, weight.T, site), k)


def compute(data,which,t):
    held=which=='heldout'; td=data/('held-t' if held else 't')
    prompts=load(data/('heldout.json' if held else 'original-prompts.json'))['prompts']
    manifest=load(td/'embed_rows.json'); rows=ic.bf16((td/'embed_rows.bin').read_bytes(),(manifest['n'],2304)); rix={i:j for j,i in enumerate(manifest['ids'])}
    gain=ic.bf16(base.rd(td,'model.llm.embed_norm.weight'),(2304,))
    g=ic.bf16(base.rd(td,base.L0+'mlp_norm.weight'),(2304,))
    wr=ic.bf16(base.rd(td,base.L0+'mlp.gate.weight'),(128,2304)); bias=ic.f32(base.rd(td,base.L0+'mlp.gate.bias'),(128,))
    W=base.load_attn(td); us=[]; spans=[]; n=0
    for p in prompts:
        x=ic.rms(rows[[rix[i] for i in p['token_ids']]])*gain
        u,_=ic.layer0_mlp_input(x,W,base.CFG); us.append(u); spans.append((p['id'],n,n+len(u))); n+=len(u)
    U=np.concatenate(us); del W,us
    mf=U*g; sf=ic.sigmoid(mf@wr.T); fscore=sf+bias
    require(np.isfinite(mf).all() and np.isfinite(fscore).all(),'float router')
    fsel=ic.topk_lowest(fscore,8); sw=np.take_along_axis(sf,fsel,axis=1); fw=8.*sw/(sw.sum(1,keepdims=True)+1e-20)
    m,clipped=expert_input(U)
    ranges={'m_clamp':clipped.sum(1)}
    exs=base.Experts(td); wrp=base.rn32_gain(wr,g); mx=dict(r=float(np.max(np.abs(wrp))),g=0.,u=0.,d=0.)
    for i in range(128):
        gate,up,down=exs.get(i)
        for k,v in [('g',base.rn32_gain(gate,g)),('u',base.rn32_gain(up,g)),('d',down)]:
            mag=float(np.max(np.abs(v))); require(np.isfinite(mag),'nonfinite weight',matrix=k,expert=i); mx[k]=max(mx[k],mag)
    require(all(v>0 and np.isfinite(v) for v in mx.values()),'weight exponent')
    ex={k:ic.exponent_of(v) for k,v in mx.items()}; wr_i=convert(wrp,ex['r'],'Wr')
    kr=8+ex['r']-12; kg=8+ex['g']-8; ku=8+ex['u']-8; kd=ic.E_A+ic.E_B+ex['d']-12
    weight_den=dict(r=wr_i.size,g=0,u=0,d=0); outside=dict(r=int((np.abs(wr_i)>4095).sum()),g=0,u=0,d=0)
    require(not outside['r'],'router weight outside 13-bit',events=outside['r'],denominator=weight_den['r'])
    r=router_input(U); key=project(r,wr_i,kr); sel,w,score,bi=route(key,bias,t)
    ranges['router_domain']=np.zeros(n,dtype='i8')  # route rejects any miss before indexing
    for k in EXPERT_SITES: ranges[k]=np.zeros(n,dtype='i8')
    selected_units=np.zeros(n,dtype='i8'); out=np.zeros((n,2304),dtype='i8'); ref=np.zeros((n,2304)); attr=np.zeros_like(ref)
    for i in range(128):
        gate,up,down=exs.get(i); tf=np.nonzero((fsel==i).any(1))[0]; ti=np.nonzero((sel==i).any(1))[0]
        if len(tf):
            gg=mf[tf]@gate.T; uu=mf[tf]@up.T; ye=(ic.fA(gg)*ic.fB(uu))@down.T
            we=(fw[tf]*(fsel[tf]==i)).sum(1); ref[tf]+=we[:,None]*ye
        G=convert(base.rn32_gain(gate,g),ex['g'],'Wg'); V=convert(base.rn32_gain(up,g),ex['u'],'Wu'); D=convert(down,ex['d'],'Wd')
        for k,v in [('g',G),('u',V),('d',D)]:
            weight_den[k]+=v.size; c=int((np.abs(v)>4095).sum()); outside[k]+=c
            require(c==0,'expert weight outside 13-bit',matrix=k,expert=i,events=c,denominator=v.size)
        tu=np.union1d(tf,ti)
        if not len(tu): continue
        gw=dot(m[tu],G,kg,'gate'); uw=dot(m[tu],V,ku,'up')
        ka,gh=ic.key_of(gw); kb,uh=ic.key_of(uw); pi=np.flatnonzero(np.isin(tu,ti)); pf=np.flatnonzero(np.isin(tu,tf)); selected_units[ti]+=1152
        for k,events in [('gh_clamp',np.abs(gh[pi])>127),('gh_cond6',(gh[pi]<-16384)|(gh[pi]>16383)),('keyA_dom',(ka[pi]<-16384)|(ka[pi]>=16384)),('uh_clamp',np.abs(uh[pi])>127),('uh_cond6',(uh[pi]<-16384)|(uh[pi]>16383)),('keyB_dom',(kb[pi]<-16384)|(kb[pi]>=16384)),('uw_cond7',(uw[pi]<-32768)|(uw[pi]>32767))]: ranges[k][ti]+=events.sum(1)
        prod=ic.tab(ic.TA,ka)*ic.tab(ic.TB,kb); y=shift(ic.imatmul(prod,D.T,'down'),kd)
        if len(pi):
            require(8*65536*int(np.max(np.abs(y[pi])))<2**53,'weighted sum bound',expert=i)
            wi=(w[ti]*(sel[ti]==i)).sum(1); out[ti]+=wi[:,None]*y[pi]
        if len(pf):
            wei=(fw[tf]*(fsel[tf]==i)).sum(1); attr[tf]+=wei[:,None]*(y[pf]/2.**12)
    oi=shift(out,13); oi_f=oi/2.**12; err=oi_f-ref
    require(np.isfinite(ref).all() and np.isfinite(attr).all() and (selected_units==8*1152).all(),'output or selected unit denominator')
    flip=(fsel!=sel).any(axis=1)  # 228 topk_lowest returns sorted membership IDs
    gf=ic.kth_gap(fscore,8); gi=ic.kth_gap(score,8)/Q; per=[]; rels=[]
    def counters(a,b):
        return {k:{'events':int(v[a:b].sum()),'denominator':(b-a)*2304 if k=='m_clamp' else (b-a)*128 if k=='router_domain' else int(selected_units[a:b].sum())} for k,v in ranges.items()}
    for pid,a,b in spans:
        norm=np.linalg.norm(ref[a:b],axis=1); er=np.linalg.norm(err[a:b],axis=1); tok=ratios(er,norm)
        rel=float(ratios(np.linalg.norm(err[a:b]),np.linalg.norm(ref[a:b]))); rels.append(rel); pos=int(np.argmax(tok)); flips=int(flip[a:b].sum()); rc=counters(a,b)
        med=float(np.median(tok)); peak=float(tok[pos]); gates=dict(token_median=med<=.01,token_max=peak<=.05,choice_changes=100*flips<=b-a,zero_events=not any(v['events'] for v in rc.values()) and not any(outside.values()))
        per.append(dict(id=pid,n_tokens=b-a,rel_y=value(rel),token_median=value(med),token_max=value(peak),worst_position=pos,gap_float=float(gf[a+pos]),gap_integer=float(gi[a+pos]),flips=flips,zero_reference_norm=int((norm==0).sum()),zero_ref_nonzero_error=int(((norm==0)&(er!=0)).sum()),ranges=rc,gates=gates))
    med=float(np.median(rels)); peak=max(rels); flips=int(flip.sum()); hist=dict(median=value(med),maximum=value(peak),flips=flips,tokens=n,B1=med<=.01 and peak<=.05,B2=100*flips<=n,B3=counters(0,n))
    hashes=dict(m_router=base.sha(r),m_i=base.sha(m),router_key=base.sha(key),sel_i=base.sha(sel),w_i=base.sha(w),out_i=base.sha(oi),bias_i=base.sha(bi),corrected_scores=base.sha(score),table=base.sha(t))
    return dict(router_input_range=dict(events=0,denominator=r.size),historical=hist,prompts=per,weight_range={k:dict(events=outside[k],denominator=weight_den[k]) for k in ex},hashes=hashes,Em=8,weight_exponents=ex,shifts=dict(router=kr,gate=kg,up=ku,down=kd),reference_sha256=base.sha(ref),pooled_descriptive=dict(rel_y=value(ratios(np.linalg.norm(err),np.linalg.norm(ref))),float_set_and_weights=value(ratios(np.linalg.norm(attr-ref),np.linalg.norm(ref)))),passes=hist['B1'] and hist['B2'] and all(all(p['gates'].values()) for p in per))

