"""Run one unmodified PR 230 stage and compare before allowing the next.
Usage: baseline_gate.py {prompts,decode,A,B} PRIVATE_DATA_DIR
Each invocation runs the corresponding historical script in a fresh interpreter.
"""
import importlib.metadata
import os
import subprocess
import sys
from inputs import HERE, OLD, check, load, now, sha, store
from pathlib import Path


def run(stage, d):
    start = now()
    r = HERE / 'runs'
    receipt = r / ('gate-' + stage + '.json')
    check(not receipt.exists(), 'receipt already exists')
    before = {'prompts': 'original-inputs-b.json', 'decode': 'gate-prompts.json',
              'A': 'gate-decode.json', 'B': 'gate-A.json'}[stage]
    check(load(r / before)['status'] == 'PASS', 'prior gate did not pass')
    meta = dict(utc_start=start, stage=stage, status='STOP', checks=[])
    def test(name, ok):
        meta['checks'].append(dict(name=name, passed=bool(ok)))
        check(ok, name)
    def old(script, *args):
        subprocess.run([sys.executable, '-B', OLD / script, *args], check=True,
                       env=dict(os.environ, OPENBLAS_NUM_THREADS='6', OMP_NUM_THREADS='6', TOKENIZERS_PARALLELISM='false'))
    try:
        test('pinned packages', all(importlib.metadata.version(k) == v for k,v in [('numpy','2.3.5'),('tokenizers','0.22.1')]))
        if stage == 'prompts':
            target = d / 'original-prompts.json'
            old('prompts.py', HERE.parent/'20261109-8-qwen-real-weights/prompts.json', d/'tokenizer.json', target)
            actual = load(target)
            test('original prompt texts, order, lengths, ids and hashes', actual == load(OLD/'prompts-inkling.json'))
            meta.update(tokens=actual['total_tokens'], prompts=actual['n_prompts'], encoded_file_sha256=sha(target.read_bytes()))
        elif stage == 'decode':
            target = d / 'decode.json'
            old('decode_check.py', d/'t', target)
            actual = load(target)
            test('D1-D4 complete record', actual['pass'] and actual == load(OLD/'runs/decode-check.json'))
            meta.update(decode_file_sha256=sha(target.read_bytes()))
        else:
            old('run.py', 'run', d/'t', d/'original-prompts.json', d, stage)
            actual = load(d/f'result-{stage}.json'); expected = load(OLD/f'runs/result-{stage}.json')
            p = actual['pooled']; ranges=actual['ranges']; outside=actual['weights']['outside_13bit']
            meta.update(hashes=actual['hashes'], ranges=ranges, outside_13bit=outside, prompts=actual['prompts'], pooled=p, n_tokens=actual['n_tokens'], Em=actual['exponents']['Em'])
            for k in ('m_i','lr','sel_i','w_i','out_i'):
                test(k+' hash',actual['hashes'][k] == expected['hashes'][k])
            test('all per-prompt errors at published precision',[(v['id'],v['n_tokens'],round(v['rel_y'],5)) for v in actual['prompts']] == [(v['id'],v['n_tokens'],round(v['rel_y'],5)) for v in expected['prompts']])
            test('B1',round(p['rel_y_median_over_prompts'],5)==0.02181 and round(p['rel_y_max_over_prompts'],5)==0.03042)
            test('B2',p['set_diff_tokens']==91 and actual['n_tokens']==2426)
            test('B3',all(ranges[k]==0 for k in ('m_clamp','ly_clamp','ly_cond5','sig_out','gh_clamp','gh_cond6','keyA_dom','uh_clamp','uh_cond6','keyB_dom','uw_cond7')) and not any(outside.values()))
            test('fixed original exponent',meta['Em']==6)
        meta['status']='PASS'
    finally:
        meta['utc_end']=now(); store(receipt,meta)

if __name__=='__main__': run(sys.argv[1],Path(sys.argv[2]))
