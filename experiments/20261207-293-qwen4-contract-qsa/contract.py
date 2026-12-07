"""Validate byte-pinned metadata and file:line predicates. Never load weights."""
import hashlib
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
STOCK = 'Qwen/Qwen4-35B-A3B@849378c8db0d4537b7c6731738147378729d8920'
EDIT = 'OpenUncensored/Qwen4-35B-A3B-Uncensored@15ce532f46dc7bf6a542b48f87fc869454c16046'
INDEX = '0e83dee470bca51ebfd44394ac57cd7136e3ce497660af7c47c171348242e947'
P = 'prover/common/parameter_file.h'
V = 'verifier/src/cp_verify.cpp'
F = 'verifier/src/vf_common.h'
PREDICATES = {
    P: {280: 'block_log = p.frame.block_log', 382: 'H * dh == d',
        402: 'log2_up(V) <= block_log', 496: 'dh == 32 || dh == 64 || dh == 128',
        507: '!experts || log2_up(fe) + log2_up(NE) >= block_log'},
    V: {1574: 'lkW = PS.frame.block_log', 1591: 'if ((u32)clog2(h.V) > lkW)',
        1593: 'wsLay.build(s, lkW)'},
    F: {706: '(theta0 == 10000 || theta0 == 500000) && dh <= 128 && lt <= 10'},
}


def require(ok, label):
    if not ok:
        raise ValueError(label)


def load(name, sha):
    raw = (HERE / 'inputs' / name).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == sha, name)
    return json.loads(raw)


def build():
    c = load('config.json', '14f1a7430d1af641c545ad54bff3c0541994dc5a8061cd58245ff6f484a0b1ba')['text_config']
    gen = load('generation_config.json', 'fd7aeda4b1c5c23c80381ab32a06bde66a1da9a0266a3ae75eff7395c83a09fc')
    wm = load('model.safetensors.index.json', INDEX)['weight_map']
    require(load('edited.index.json', INDEX)['weight_map'] == wm, 'edited index differs')
    fields = dict(num_hidden_layers=40, full_attention_interval=4, ple_layer_ids=[2], split_ngram_parts=128,
                  num_experts=256, num_experts_per_tok=8, moe_intermediate_size=512,
                  shared_expert_intermediate_size=512, hidden_size=2048, num_attention_heads=16,
                  num_key_value_heads=2, head_dim=256, hc_count=4, hc_lowrank=256, eos_token_id=248044,
                  indexer_budget=2048, indexer_compress_ratio=4, vocab_size=248320, tie_word_embeddings=False)
    for key, value in fields.items():
        require(c[key] == value, key)
    require(gen['eos_token_id'] == [248046, 248044] and gen['do_sample'], 'generation defaults')
    require(len(wm) == 1466 and set(wm.values()) == {f'model-{i:05}-of-00033.safetensors' for i in range(1,34)}, 'manifest')
    base = 'model.language_model.layers.'
    layers = {int(name.split('.')[3]) for name in wm if name.startswith(base)}
    require(layers == set(range(40)) and len(c['layer_types']) == 40, 'decoder layers')
    roles = []
    for i, kind in enumerate(c['layer_types']):
        prefix = f'{base}{i}.'
        names = {name[len(prefix):] for name in wm if name.startswith(prefix)}
        full = (i+1) % 4 == 0
        require(kind == ('full_attention' if full else 'linear_attention'), 'cadence')
        require(('self_attn.indexer.index_qk_proj.weight' in names) == full and
                ('linear_attn.in_proj_qkv.weight' in names) != full, 'index role')
        ple = i+1 in c['ple_layer_ids']
        require(any(name.startswith('ple.') for name in names) == ple, 'PLE placement')
        require({'mlp.shared_expert_gate.weight', 'mlp.shared_expert.down_proj.weight',
                 'mlp.shared_expert.up_proj.weight', 'mlp.shared_expert.gate_proj.weight',
                 'mlp.gate.weight', 'mlp.experts.down_proj', 'mlp.experts.gate_up_proj'} <= names, 'MoE')
        require(all(f'{site}_hyper_connection.block_inject_weight.weight' in names
                    for site in ('attn', 'mlp')), 'stream injection')
        roles.append(dict(layer=i, mixer='indexed_attention' if full else kind, ple=ple, tensor_count=len(names)))
    parts = {int(m[1]): shard for name, shard in wm.items() if
             (m := re.fullmatch(r'model\.language_model\.layers\.1\.ple\.ple_embedding\.ngram_embedding\.shard_(\d+)\.weight', name))}
    require(set(parts) == set(range(128)), 'partition numbers')
    require(set(parts.values()) == {f'model-{i:05}-of-00033.safetensors' for i in range(1,12)}, 'PLE files')
    for path, refs in PREDICATES.items():
        lines = (ROOT / path).read_text().splitlines()
        for lineno, text in refs.items():
            require(text in lines[lineno-1], f'{path}:{lineno}')
    ceil_log = lambda x: (x-1).bit_length()
    lower = ceil_log(c['vocab_size'])
    upper = ceil_log(c['moe_intermediate_size']) + ceil_log(c['num_experts'])
    require((lower, upper) == (18, 17), 'block bounds')
    return dict(stock=STOCK, edited=EDIT, index_sha256_both=INDEX, identical_indices=True,
                complete_manifest='inputs/model.safetensors.index.json#weight_map', tensor_names=len(wm),
                file_count=len(set(wm.values())), text_config=c, shipped_generation=gen, layers=roles,
                q_width=c['num_attention_heads']*c['head_dim'], shared_experts_per_layer=1,
                ple_partition_files=sorted(set(parts.values())), cpp_source_predicates=PREDICATES,
                min_vocab_block_log=lower, max_expert_block_log=upper,
                request=dict(input='token IDs in [0,248320); one unpadded sequence starting at position zero',
                             caches='reset at request boundary; lexical history starts with text EOS',
                             adapter='if encoding text use stock tokenizer-compat/tokenizer.json and tokenizer-compat/chat_template.jinja at stock pin',
                             decoding='greedy, lowest valid ID on tie; terminate on either shipped EOS',
                             excluded=['vision','MTP','packed batches','sampling','payload or numerical validation']))
