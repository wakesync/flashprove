# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Where a commitment in int holds the fields of a member (spec/semantics/class.md): first its sizes, choices and numbers, then its weights."""

from itertools import count, takewhile

import numpy as np

from reference.opening import Weights

HEAD = GROUP = 128


def made(name, **fields):
    return {"is": name} | fields


def places(o, switch):
    """The layers that are live."""
    return [at for at in takewhile(lambda at: f"mask/{at}/{switch}" in o.words, map("layer{}".format, count())) if o.live(f"{at}/{switch}")]


def parts(o, mask):
    """Neurons come in so many parts of so many groups. An axis of one entry has no mask."""
    return [o.live(x) if "mask/" + x in o.words else 1 for x in (mask, mask + "_groups")]


def by_group(o, name, mask, *more):
    (p, g), room = parts(o, mask), len(o.words[x]) if (x := f"mask/{mask}_groups") in o.words else 1
    return o.word(name).reshape(-1, room, *more)[:p, :g].reshape(-1, *more)


def curves(o, name, mask):
    return made("piecewise_bits", coefs=by_group(o, name, mask, 3, o.word(name).shape[-1]))


def rope(o, family, table, tables, *shape):
    pair = lambda name, row: np.stack([o.word(f"model/{family}/{name}_{x}").reshape(tables, -1, *shape)[table, row] for x in ("cos", "sin")], -1)
    return made("RoPE", rotation=pair("within", 1), amplitude=pair("span", 0)[..., 0])


def ends(o, vocab, norm, layers):
    unused, D = o.lines("head/unused", 1, vocab)[0], o.digits("embedding/lines", 3 * vocab)
    return dict(d_model=D, used_tokens=unused, embedding=made("Embedding", norm=norm), head=made("Head", scale=o.word("model/gain")), layers=layers(D))


def int_transformer(o, vocab):
    word, K, room = o.word, 4 * o.live("head0"), 4 * len(o.words["mask/head0"])
    heads = lambda name, *more: word(name).reshape(-1, room, *more)[: o.live("query"), :K].reshape(-1, *more)
    outer = lambda at: made("RMSNorm", eps=word(at + "outer_eps"), residual_gain=word(at + "gain"))

    def mlp(at, mask):
        gates, counts = (by_group(o, at + key, mask) for key in ("times", "counts"))
        return made("MLP", hidden=GROUP * len(gates), gate_scale=96 // (1 + gates), act=curves(o, at + "silu", mask), down_scale=counts)

    def layer(name, D):
        at, warm = name + "/ints/", "model/ints/warm" in o.words and np.ptp(word("model/ints/warm"))
        first = made("Attention", heads=K * o.live("query"), kv_heads=K, norm=made("RMSNorm", eps=word(at + "inner_eps")))
        first |= dict(q_scale=heads(at + "q", 64), k_scale=heads(at + "k", 64), pv_scale=heads(at + "o"))
        first |= dict(score_scale=word(at + "boost"), out_scale=word(at + "weight"), pos=rope(o, "ints", 0, 1, 64) if word(at + "turns") else "none")
        first |= dict(mask=made("chunked") if o.live(at + "near") else "causal")
        first |= dict(temperature=made("log_position") if warm and not word(at + "turns") else "none")
        second = mlp(at, name + "/dense")
        if o.live(at + "experts"):
            second = made("MoE", experts=o.digits(at + "router", 2 * D), expert=mlp(at + "routed_", "routed0"), shared=second)
        return [first, second | dict(residual_scale=word(at + "keep"), norm=outer(at))]

    return ends(o, vocab, outer("start/ints/"), lambda D: [layer(x, D) for x in places(o, "ints/block")])


def int_hybrid(o, vocab):
    live = o.live

    def layer(at, D):
        row = lambda key, n: Weights(o, at + key, (n,)).whole()
        end = lambda key: dict(residual_scale=int(row(key + "_keep", 8)[0]), norm=made("RMSNorm", eps=row(key + "_least", 8)))
        if (wide := live(at + "wide")) or live(at + "narrow"):
            H, own = 2 * live("member0") * live("group"), end("wide_out" if wide else "out")
            own |= dict(dt_scale=row("step_scale", H), gate_scale=row("z_scale", 64 * H), state_floor=row("floor", H))
            yield made("Mamba2", heads=H, groups=live("group"), precision="high" if wide else "low", norm_eps=o.word("model/super/group_epsilon"), **own)
        if live(at + "attention"):
            return (yield made("Attention", heads=4 * live("query0") * live("key_head"), kv_heads=live("key_head"), **end("o")))
        E = o.digits(at + "router_scale", 1)
        expert = made("MLP", hidden=o.digits(at + "grade", E), up=made("CodedLinear", bytes=2 + live(at + "three_bytes")))
        shared = made("MLP", hidden=o.digits(at + "shared_up", 3 * D), out_scale=row("shared_down_scale", D))
        own = dict(router_scale=row("router_scale", E), gain=row("expert_scale", E), expert=expert, shared=shared)
        yield made("MoE", experts=E, top_k=live("pick"), **own, **end("shared_down"))

    first = made("RMSNorm", eps=o.word("model/super/start_epsilon"))
    return ends(o, vocab, first, lambda D: [[*layer(x + "/super/", D)] for x in places(o, "super/layer")])


def int_general(o, vocab):
    H, g, names = 4 * o.live("wide_head0"), o.live("wide_group"), [x + "/wide/" for x in places(o, "wide/block")]
    routed = [at for at in names if o.live(at + "chosen") * o.live(at + "experts")]

    def norm(at, name):
        return made("RMSNorm", eps=o.word(f"{at}{name}_eps"), min_rms=o.word(f"{at}{name}_floor"), residual_gain=o.word(at + "gain") if name == "outer" else "none")

    def layer(at, D):
        word, heads = lambda key: o.word(at + key), lambda key, *more: o.word(at + key).reshape(-1, *more)[:H]

        def further(x):
            if not o.live(at + x):
                return made("Scale", by=word("plain_" + x))
            own = dict(eps=word(x + "_eps"), target=word(x + "_target"))
            if x in "qk":
                return made("HeadNorm", **own, weight=heads(x + "_weights", HEAD), norm_groups=heads(x + "_together", 4 * len(o.words["mask/wide_head0"]))[:, :H])
            return made("OutNorm", **own, parallel=word("aside") if x == "o" else "none")

        far = np.flatnonzero(word("far")[:, 32:])
        first = made("Attention", heads=H, kv_heads=H, q_norm=further("q"), k_norm=further("k"), out_norm=further("o"), norm=norm(at, "inner"))
        first |= dict(q_scale=heads("q", 64), k_scale=heads("k", 64), pair_mixing=heads("join", 2), pv_scale=heads("o"))
        first |= dict(pos="none" if word("still") else rope(o, "wide", word("pick").argmax(), 2, 2, 64))
        first |= dict(mask=made("window", length=int(far[0])) if len(far) else "causal")
        gates, loudness = (by_group(o, at + key, at + "dense") for key in ("times", "loudness"))
        second = made("TiledMLP", dense_tiles=len(gates), gate_scale=96 // (1 + gates), tile_scale=loudness, act=curves(o, at + "silu", at + "dense"))
        second |= dict(top_k=0, out_norm=further("down"), residual_scale=word("keep"), norm=norm(at, "outer"))
        second |= dict(experts=o.digits(routed[0] + "router", 2 * D), expert_tiles=g) if routed else {}
        if at in routed:
            each = lambda key: word(key)[:, : o.live("wide_expert")].ravel()
            router = made("Router", logit_bias=each("bias"), logit_offset=word("lift"), sigmoid_rank_weight=word("by_sigmoid"), selection_bias=each("bonus"))
            second |= dict(top_k=o.live(at + "chosen"), router=router | dict(routing_coefs=word("rule")[:7]), expert_tile_scale=word("routed_loudness")[:g])
            second |= dict(expert_gate_scale=96 // (1 + word("routed_times")[:g]), expert_act=made("piecewise_bits", coefs=word("routed_silu")[:g]))
        return [first, second]

    found = ends(o, vocab, norm("start/wide/", "outer"), lambda D: [layer(x, D) for x in names])
    return found | dict(bias_block=int(o.word("model/wide/last")[: o.live("d0")].argmax()), block=found["d_model"] // o.live("d0"))


# Weights. Each function yields a construct, its place, and by name the format and shape of each array.


def coded(D, norm):
    return {"code9x3": 3 * D // 2, "code11x3": 3 * D}.get(norm["code"], 2 * D)


def int_transformer_weights(m):
    D, norm, folder = m["d_model"], m["embedding"]["norm"], "ints/" * (m["range_check"] != "keygen")
    for i, (a, b) in enumerate(m["layers"]):
        at, Q, K, own = f"layer{i}/{folder}", HEAD * a["heads"], HEAD * a["kv_heads"], a["qkv"]["weights"]
        lines = {key: (own, n, coded(D, norm)) for key, n in dict(q=Q, k=K, v=K).items()}
        yield a, at, lines | dict(first_k=(a["first_kv"], K), first_v=(a["first_kv"], K), o=(a["out"]["weights"], D, Q))
        for p, name, *E in [(b, "")] if b["is"] == "MLP" else [(b["shared"], ""), (b["expert"], "routed_", b["experts"])]:
            lines = (p["gate_up"]["weights"], *E, p["hidden"], coded(D, a["norm"]))
            if "coefs" in (act := p["act"]):  # Toys hold fewer than 27 low bits.
                low = np.shape(act["coefs"])[2] - 2 - sum(bits for bits, _ in act["steps"])
                act["coefs"] = np.insert(act["coefs"], [low + 1] * (27 - low), 0, 2)
            yield p, at + name, dict(gate=lines, up=lines, down=(p["down"]["weights"], *E, D, p["hidden"]))
        if b["is"] == "MoE":
            yield b, at, dict(router=(b["router"]["weights"], b["experts"], D))
        norm = b["norm"]
    yield m["head"], "head/", dict(lines=((own := m["head"]["proj"])["weights"], m["vocab"], D if own["is"] == "Linear" else coded(D, norm)))


def int_hybrid_weights(m):
    """Files may leave out digits that are 0."""
    D, free = m["d_model"], lambda **shapes: {key: (None, *x) for key, x in shapes.items()}
    for at, p in ((f"layer{i}/super/", p) for i, layer in enumerate(m["layers"]) for p in layer):
        if p["is"] == "Mamba2":
            H, X, BC = p["heads"], p["heads"] * p["head_dim"], 2 * p["groups"] * p["state"]
            own = {x + key: shape for x, n in dict(x=X, bc=BC).items() for key, shape in {"": (n, 3 * D), "_taps": (n, p["conv"]), "_bias": (n,)}.items()}
            own["wide_out" if p["precision"] == "high" else "out"] = D, X
            yield p, at, free(**own, z=(X, 3 * D), step=(H, 3 * D), step_bias=(H,), rate=(H,), skip=(H,))
        elif p["is"] == "Attention":
            yield p, at, free(q=(Q := HEAD * p["heads"], 3 * D), k=(K := HEAD * p["kv_heads"], D), v=(K, D), o=(D, Q))
        else:
            E, L, N, S = p["experts"], p["latent"], p["expert"]["hidden"], p["shared"]["hidden"]
            yield p, at, free(router=(E, D), bonus=(E,), latent=(L, D), routed_out=(D, L))
            yield p["expert"], at, free(up=(E, N, p["expert"]["up"]["bytes"] * L), grade=(E, N), down=(E, 5 * L // 4, N))
            yield p["shared"], at + "shared_", free(up=(S, 3 * D), down=(D, S))
    yield m["head"], "head/", free(lines=(m["vocab"], 3 * D))


def int_general_weights(m):
    D = m["d_model"]
    for i, (a, b) in enumerate(m["layers"]):
        at, Q, second = f"layer{i}/wide/", HEAD * a["heads"], lambda p, key, n: {key: (x["weights"], D, n) for x in [p["out_norm"].get("stats")] if x}
        own = dict.fromkeys("qkv", (a["qkv"]["weights"], Q, 3 * D)) | dict.fromkeys(("first_k", "first_v"), (a["first_kv"], Q))
        yield a, at, own | dict(o=(a["out"]["weights"], D, Q)) | second(a, "second_o", Q)
        own = second(b, "second_down", GROUP * b["dense_tiles"]) | (dict(router=(b["router"]["proj"]["weights"], b["experts"], D)) if b["top_k"] else {})
        for name, n, *E in [("", b["dense_tiles"]), ("routed_", b["expert_tiles"], b["experts"])][: 1 + bool(b["top_k"])]:
            own |= dict.fromkeys((name + "gate", name + "up"), (b["gate_up"]["weights"], *E, GROUP * n, 2 * D))
            own[name + "down"] = b["down"]["weights"], *E, D, GROUP * n
        yield b, at, own
    yield m["head"], "head/", dict(lines=(m["head"]["weights"], m["vocab"], D))


def weighted(m, o):
    digits = lambda x: x and (3 if x["is"] == "range" else (x["width"] + 7) // 8)
    for p, at, own in (m["embedding"], "embedding/", dict(lines=(m["embedding"]["weights"], m["vocab"], m["d_model"]))), *globals()[m["is"] + "_weights"](m):
        p["W"] = {key: Weights(o, at + key, tuple(shape), digits(form)) for key, (form, *shape) in own.items()}
    return m
