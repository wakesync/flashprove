"""F0: render the contract's text request and encode it (pinned tokenizers only; no template engine is run).

render(): our own rendering from contract.SEGMENTS (written from the template's rules, not by executing it).
oracle_ids(): specials from tokenizer.json `added_tokens` read as JSON, plain spans encoded alone, concatenated.
candidate_ids(): the whole rendered string through Tokenizer.encode(add_special_tokens=False)."""
import hashlib
import json

import contract as C


def render():
    return "".join(t for _, t in C.SEGMENTS)


def special_table(tokenizer_json_path):
    t = json.load(open(tokenizer_json_path, encoding="utf-8"))
    return {a["content"]: a["id"] for a in t["added_tokens"] if a.get("special")}


def oracle_ids(tok, tokenizer_json_path):
    sp = special_table(tokenizer_json_path)
    ids = []
    for kind, text in C.SEGMENTS:
        if kind == "special":
            ids.append(sp[text])
        else:
            ids.extend(tok.encode(text, add_special_tokens=False).ids)
    return ids


def candidate_ids(tok):
    return tok.encode(render(), add_special_tokens=False).ids


def f0(tokenizer_json_path):
    from tokenizers import Tokenizer  # pinned 0.22.1; ships no model code
    tok = Tokenizer.from_file(tokenizer_json_path)
    s = render()
    o = oracle_ids(tok, tokenizer_json_path)
    c = candidate_ids(tok)
    dec = tok.decode(c, skip_special_tokens=False)
    return dict(rendered_sha256=hashlib.sha256(s.encode("utf-8")).hexdigest(), rendered_bytes=len(s.encode("utf-8")),
                oracle_ids=o, candidate_ids=c, n_ids=len(c), decode_equals_bytes=(dec == s),
                bos_present=(len(c) > 0 and c[0] == special_table(tokenizer_json_path).get("<|begin_of_text|>")),
                fits_positions=len(c) < C.MAX_POSITIONS)
