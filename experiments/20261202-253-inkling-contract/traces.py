#!/usr/bin/env python3
"""Export named values from the original readers, not a sixth run. See --help."""
import argparse
from datetime import datetime, timezone
import hashlib
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
# Both experiments call their runner run.py. Load ours under a different name so
# candidate.py still imports the original #230 run module for Experts.get.
spec = importlib.util.spec_from_file_location('contract_runner', HERE / 'run.py')
R = importlib.util.module_from_spec(spec)
spec.loader.exec_module(R)
C, FX, O = R.C, R.FX, R.O
import candidate as B
import text as TX


def load(p):
    return json.loads(p.read_bytes())


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pinned(hub):
    pins = load(HERE / 'pinned-inputs.json')
    require(pins == load(HERE / 'runs/summary.json')['expected_values']['F0_pinned_file_sha256'], 'pin manifest')
    for rev in C.REVISIONS:
        for name in C.PINNED_FILES:
            require(sha(hub / rev / name) == pins[rev][name], f'pin mismatch: {rev}/{name}')
    return pins


class CacheLog(dict):
    """Observe the dict interface the unmodified toy readers use. Never invent KV or conv tensors."""
    def __init__(self):
        super().__init__()
        self.writes = []

    def __setitem__(self, slot, value):
        self.writes.append([slot, self.get(slot, 0.0), float(value)])
        super().__setitem__(slot, value)


def slot_trace(fn, fx, schedule, emb):
    cache = CacheLog()
    by_position, outputs = [], []
    for t in range(len(emb)):
        outputs.extend(fn(fx, schedule, emb, cache, [t]))
        require([row[0] for row in cache.writes] == [s['slot'] for s in schedule], 'cache visit order')
        by_position.append(cache.writes)
        cache.writes = []
    return by_position, outputs


def collect(hub, reg, start):
    pins = pinned(hub)
    t = {'label': 'Post-review trace artifact generated after the five registered runs; NOT a registered run.',
         'utc_start': start, 'contract': C.NAME, 'variant': 0, 'measurement_code': '9cccd018',
         'reference': 'runs/run-1.json', 'reference_sha256': sha(HERE / 'runs/run-1.json'),
         'pinned_file_sha256': pins, 'legend': 'Indices and positions are zero-based. Each site saves its two actual operands. Expected is not always an oracle: see the named self, literal and shared-tokenizer checks. Supplemental inputs and state have no separate registered error metric.',
         'axes_and_units': {}, 'inputs': {}, 'sites': {}, 'supplemental': {}}
    axes, inputs, extra = t['axes_and_units'], t['inputs'], t['supplemental']

    def site(name, expected, observed):
        t['sites'][name] = {'expected': expected, 'observed': observed}

    axes['F0'] = 'One request per revision. IDs indexed by prompt token position, length in tokens, booleans are contract checks. One shared tokenizer per revision.'
    ids = {}
    for rev in C.REVISIONS:
        r = TX.f0(str(hub / rev / 'tokenizer.json'))
        prefix = f'F0/{rev}/'
        site(prefix + 'ids_oracle_vs_candidate', r['oracle_ids'], r['candidate_ids'])
        for k, wanted, field in [('decode_equals_bytes', True, 'decode_equals_bytes'), ('no_bos', False, 'bos_present'), ('fits_positions', True, 'fits_positions')]:
            site(prefix + k, wanted, r[field])
        ids[rev] = r['candidate_ids']
    site('F0/stock_vs_edit_ids', ids['stock'], ids['edit'])

    axes['F1'] = 'One synthetic token (position 0), one expert. A.g and A.u: pre-cap float64 activation by gate/up row i=0..15. B.gw and B.uw: pre-table integer projection by the same row, units 2^-8. h, keyA/B, prod by row; y and m by model channel; Em, eg, eu, ed are binary exponents. Input codes [row,column], scales [row,block of 16 columns], vectors [channel]; gate/up are labelled BEFORE packing, gate stored at 2i and up at 2i+1. Down has axes [model channel,ff row].'
    fx = FX.f1(0, reg['fixtures']['F1']['attempt'])
    inputs['F1'] = fx
    ef, matrices = O.f1_float(fx)
    ei = O.f1_int(fx, *matrices)
    packed, scales = O.pack_w13(fx['gate_codes'], fx['gate_scales'], fx['up_codes'], fx['up_scales'])
    a, b = B.f1(fx, packed, scales, O.pack_rows(fx['down_codes']), fx['down_scales'])
    for arm, e, c in [('A', ef, a), ('B', ei, b)]:
        for k in e:
            site(f'F1/{arm}.{k}', e[k], c[k])

    axes['F2'] = 'One synthetic token at position 0. sel: eight zero-based expert IDs in ascending ID order, not rank order. w[j] is the unbiased normalised weight of sel[j]; float in route-scale units, int in units of 2^-13. Corrected scores, logits and sigmoid entries are indexed by expert; input router matrices [expert,channel].'
    fx = inputs['F2'] = FX.f2(0)
    for name, e, c in [('int', O.f2_int(fx), B.f2_int(fx)), ('float', O.f2_float(fx), B.f2_float(fx))]:
        for k in e:
            site(f'F2/{name}.{k}', e[k], c[k])

    axes['F3'] = 'Standalone arithmetic cases, no token axis. Exponent scalar; integer weights, shifted accumulators and float32 gain products indexed by case.'
    fx = inputs['F3'] = FX.f3(0)
    e, c = O.f3(fx), B.f3(fx)
    for k in c:
        site('F3/' + k, e[k], c[k])

    axes['F4'] = ('Each L<layer>.<conv> is a separate synthetic convolution, not a checkpoint tensor. x and x2 are request 1 and fresh request 2, both positions 0..6. Input/output [position,channel 0..7] in synthetic activation units. Histories [oldest..newest,channel] store the last three INPUT rows: after prefill positions 1..3; after whole or split 4..6; fresh positions -3..-1 (zeros). Split is 0..3 then 4..6; steps run each continuation token separately. Weights already in contract order: w[channel,tap oldest..current]; dynamic static_w[lag,channel], dyn/dyn2[position,head*4+lag], lag 0=current. req2 starts new positions; fresh_vs_whole_from_zero compares its output to the oracle from zero. The literal zero-history site is not a second reader.')
    fx = inputs['F4'] = FX.f4(0)
    oracle, candidate = O.f4(fx), B.f4(fx)
    extra['F4_inputs_returned_by_readers'] = {}
    for key, e in oracle.items():
        c = candidate[key]
        prefix = f'F4/{key}/'
        extra['F4_inputs_returned_by_readers'][key] = {'expected': e['input'], 'observed': c['input']}
        for k in ('output', 'history_after_prefill', 'history_after_whole', 'history_after_split', 'req2_start_history'):
            site(prefix + k, e[k], c[k])
        site(prefix + 'split_vs_whole(candidate)', c['output'], c['split_output'])
        site(prefix + 'steps_vs_whole(candidate)', c['output'], c['step_output'])
        site(prefix + 'split_vs_whole(oracle)', e['output'], e['split_output'])
        site(prefix + 'fresh_history_zero', O.zeros(C.K_CONV - 1, fx['C']), c['req2_start_history'])
        site(prefix + 'fresh_vs_whole_from_zero', e['req2_whole_from_zero'], c['req2_output'])

    axes['F5'] = ('Schedule [visit 0..47] repeats at each position. Tags give layer, pass_, physical slot, input stream, completed blocks, partial_block_reset, blocks_after and incoming message (bank blocks plus separate bank_out). Toy histories [position 0..2][visit 0..47][slot ID,previous slot input,current slot input written], in synthetic scalar activation units; prefill positions 0,1 then continuation 2. Zero if slot absent; req2 starts from a new empty dict. This single scalar stands in for BOTH KV and conv state, not two observed histories. Whole/split/req2 outputs indexed by position; slot lists contain physical IDs. Inputs: emb/emb2[position], coef[layer][input,history,blocks,messages].')
    fx = inputs['F5'] = FX.f5(0)
    e, c = O.f5(fx), B.f5(fx)
    for k in ('schedule', 'n_slots', 'slots_after_prefill', 'whole'):
        site('F5/' + k, e[k], c[k])
    site('F5/split_vs_whole(candidate)', c['whole'], c['split'])
    site('F5/fresh_slots_before', [], c['fresh_slots_before'])
    site('F5/fresh_req2', e['req2'], c['req2'])
    for request, emb in [('whole', fx['emb']), ('fresh_req2', fx['emb2'])]:
        state = extra['F5_state_' + request] = {}
        for side, fn, reader in [('expected', O.toy_forward, e), ('observed', B.toy, c)]:
            state[side], output = slot_trace(fn, fx, reader['schedule'], emb)
            require(output == t['sites']['F5/' + request][side], 'toy outputs with observed cache')

    axes['F6'] = 'Two one-step synthetic heads: scalar chosen vocabulary ID at last prompt position. Logit index = vocabulary ID; float64 cap. Stop cases record [number of emitted tokens,reason]. No real model logits. Background generator below describes the full input without storing 402048 numbers.'
    fx = FX.f6(0)
    inputs['F6'] = {k: v for k, v in fx.items() if k not in ('a', 'b')}
    inputs['F6'].update(background='Generate two consecutive arrays a then b, each of length 201024. Unsigned 64-bit state initially (seed*0x9E3779B97F4A7C15+1) mod 2^64. For each value: state=(6364136223846793005*state+1442695040888963407) mod 2^64; logit=(((state>>33)%8001)-4000)/256. Apply the overrides after generation.', seed=FX.seed_of('F6', 0), overrides={'a': {i: fx['a'][i] for i in (fx['lo_id'], fx['hi_id'])}, 'b': {i: fx['b'][i] for i in (fx['pad_id'], fx['gen_id'])}})
    for key in ('a', 'b'):
        site('F6/F6' + key + '.id', O.head_choice(fx[key])[0], B.head_choice(fx[key])[0])
    for name, seq, length in [('eos', fx['emitted'], fx['prompt_len']), ('length', [i for i in fx['emitted'] if i != C.EOS], C.MAX_POSITIONS - 4)]:
        a, b = O.stop_step(seq, length), B.stop_step(seq, length)
        site('F6/stop.' + name, [a['n_emitted'], a['reason']], [b['n_emitted'], b['reason']])
    return t


def verify(trace, reg):
    registered = dict(R.collect_sites(reg['fixtures']))
    require(trace['reference_sha256'] == sha(HERE / 'runs/run-1.json'), 'wrong registered record')
    require(trace['sites'].keys() == registered.keys(), 'trace site set differs from registered record')
    for name, record in registered.items():
        pair = trace['sites'][name]
        a, b = pair['expected'], pair['observed']
        if name == 'F5/schedule':
            a, b = R.sched_tags(a), R.sched_tags(b)
        calculated = dict(R.cmp(a, b, record['kind']), kind=record['kind'])
        require(calculated == record, f'{name}: saved values give {calculated}, registered {record}')
    # The following values were not compared at registration. Check their links
    # to the inputs and visits, without claiming they were independently frozen.
    for key, pair in trace['supplemental']['F4_inputs_returned_by_readers'].items():
        require(pair['expected'] == pair['observed'] == trace['inputs']['F4']['convs'][key]['x'], 'F4 input: ' + key)
    for name, emb in [('whole', 'emb'), ('fresh_req2', 'emb2')]:
        states = trace['supplemental']['F5_state_' + name]
        for side, rows in states.items():
            schedule = trace['sites']['F5/schedule'][side]
            memory = {}
            require(len(rows) == len(trace['inputs']['F5'][emb]), 'missing toy position')
            for i, writes in enumerate(rows):
                require([w[0] for w in writes] == [v['slot'] for v in schedule], 'missing toy visit')
                require(writes[0][2] == trace['inputs']['F5'][emb][i], 'embedding input')
                for slot, old, new in writes:
                    require(memory.get(slot, 0.0) == old, 'broken toy history')
                    memory[slot] = new
        require(R.cmp(states['expected'], states['observed'], 'float')['mismatches'] == 0, 'toy state divergence')
    return len(registered)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    export = modes.add_parser('export', help='check the pinned files, evaluate the readers, verify, then write once')
    export.add_argument('hub', type=Path)
    export.add_argument('output', type=Path)
    check = modes.add_parser('check', help='recompute comparisons from the saved trace without running fixtures')
    check.add_argument('file', type=Path)
    args = parser.parse_args()
    reg = load(HERE / 'runs/run-1.json')
    if args.mode == 'check':
        count = verify(load(args.file), reg)
    else:
        require(not args.output.exists(), 'refusing to overwrite ' + str(args.output))
        t = collect(args.hub, reg, datetime.now(timezone.utc).isoformat(timespec='seconds'))
        # Verify the JSON representation, not just the objects produced by the readers.
        serialized = json.dumps(t, indent=1, allow_nan=False) + '\n'
        count = verify(json.loads(serialized), reg)
        with args.output.open('x') as out:
            out.write(serialized)
    print(f'{count} saved site comparisons reproduce run-1 exactly')


if __name__ == '__main__':
    main()
