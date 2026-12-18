# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""door.py, call.py and board.py on a made-up site and spool, without proofs: python3 run/tests/door.py"""

import io
import json
import os
import shutil
import socket
import subprocess
import sys
import tarfile
import tempfile
import time
from argparse import Namespace
from contextlib import suppress
from contextlib import redirect_stdout
from pathlib import Path
from socketserver import TCPServer
from threading import Thread
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path[0] = str(ROOT)
import record
from own import No
from record import folder_sum
from run import ask, call, board, rooms, service, text, toy
from run import door as entry
from run.board import lay

TOY = "--toy", "--unkept"  # The made-up key is no toy's, and unlisted.


def run(name, *words, code=0, says=""):
    done = subprocess.run([sys.executable, ROOT / f"run/{name}.py", *map(str, words)], capture_output=True, text=True)
    assert (
        done.returncode == code
        and says in done.stderr
        and not any(x in done.stdout + done.stderr for x in tokens.values())
    ), (words, done)
    return done.stdout.split()


def raw(who, line, body=b"", more=None):
    with socket.create_connection(("127.0.0.1", int(url.split(":")[2]))) as link:
        link.sendall(
            f"{line} HTTP/1.1\r\nAuthorization: Bearer {tokens.get(who, who)}\r\n{more or f'Content-Length: {len(body)}'}\r\n\r\n".encode()
            + body
        )
        top, _, rest = link.makefile("rb").read().partition(b"\r\n\r\n")
    assert [x.split(b":")[0] for x in top.split(b"\r\n")[1:]] == [b"Content-Length", b"Cache-Control", b"Connection"]
    return int(top.split()[1]), rest


def begun(folder):
    folder.mkdir(mode=0o700)
    subprocess.run([sys.executable, ROOT / "own.py", folder], check=True)
    return folder


def site():
    made = top / "checkpoint"
    lay(made / "chat_template.jinja", toy.TEMPLATE.encode())
    lay(made / "config.json", json.dumps({"model_type": "llama4", "vocab_size": 1248, "eos_token_id": 7}).encode())
    toy.tokenizer(1248, {"<|begin|>": 5, "<|end|>": 7, "<|system|>": 12, "<|user|>": 13, "<|assistant|>": 14}, 9).save(
        str(made / "tokenizer.json")
    )
    public.mkdir(parents=True)
    text.make(made, public.parent / "text", 5)
    for stack in ask.STACKS:
        for end in "proof", "names":
            lay(public / f"keep/{stack}.{end}", b"made up")
    for name in "proof.thin", "facts":
        lay(top / "kit" / name, b"{}")
    with tarfile.open(public / "kit.txz", "w:xz") as packed:
        for name in "proof.thin", "facts":
            packed.add(top / "kit" / name, name)
    lay(top / "site/private/secret", b"secret")
    (public / "link").symlink_to("../private")
    for k in range(3):
        lay(spool / f"hands/{k}", "".join(os.urandom(32).hex() + "\n" for _ in range(4)).encode())
    return "1" * 64, "2" * 64, folder_sum(top / "kit"), ask.text_sum(public.parent / "text")


def turn(replies={}, batches=1, late=0, pace=600, **told):
    names = [os.urandom(32).hex() for _ in range(batches)]
    for name in names:
        for file in f"batches/{name}/proof", f"batches/{name}/keep/weights.names":
            lay(out / file, file.encode())
    for name, own in replies.items():
        lay(out / "replies" / name, "".join(json.dumps(x) + "\n" for x in own).replace("BATCH", names[0]).encode())
    ticks.append(ticks[-1] + pace + late)
    board.post(out, ticks[-1], pace, names, **{"withheld": 1 - batches, "taken": [], "dropped": []} | told)
    return names


def probed():
    """A small cap splits a draw, and one that holds no probe leaves the replies undrawn."""
    (hidden := public / "keep/.x.index.seal").touch()
    run("ask", other := top / "probed", "--open", public, *pins)
    assert hidden.name not in (other / "keep/sums").read_text() and not hidden.unlink()  # The road wouldn't see it.
    rows = [
        {
            "hand": f"{i:064}",
            "prompt": [5, 20 + i],
            "reply": [30, 7],
            "limit": 9,
            "temperature": 0,
            "state": "yes",
            "score": [0, 0, 1],
            "ending": "finished",
            "cut": False,
        }
        for i in range(3)
    ]
    ask.add(other / "asked/000000.a.b", rows)
    ask.add(other / "checked/b.000000", rows)
    lay(sheet := top / "sheet", "".join(os.urandom(32).hex() + "\n" for _ in rows).encode())
    run("ask", other, "--probe", top / "probes", "--hands", sheet, "--bytes", 99, code=1, says="fewer lines")
    assert (
        len(run("ask", other, "--probe", top / "probes", "--bytes", 500)) == 2
        and sum(len(ask.lines(x)) for x in (top / "probes").iterdir()) == 3
    )
    run("ask", other, "--probe", top / "probes", code=1, says="nothing to ask")
    lay(other / "kit/facts", b'{"rooms": {"a": 50, "b": 900}}')
    home = Namespace(path=top, rooms=rooms.of_home(other), asked=lambda: "b", checked=lambda name: [rows])
    for home.rooms[0].most, limit in (50, 1), (9, 8):
        assert {x["limit"] for x in ask.probes(home)[0]} == {limit}
    lay(sheet, os.urandom(32).hex().encode())
    for limit, code, says in (5, 1, "key a, which"), (99, 0, "key b"):
        run(
            "ask",
            other,
            top / "texts",
            top / "probes",
            "--hands",
            sheet,
            "--limit",
            limit,
            "--shut",
            "a c",
            code=code,
            says=says,
        )


def unpacked():
    """A large kit's files come packed one by one."""
    (given := top / "large/kit").mkdir(parents=True)
    rooms.pack(top / "kit/facts", given / "facts")
    lay(given / "plain", b"x")
    good = (given / "facts.xz").read_bytes()
    odd = {"plain.xz": good, "broken.xz": b"no packed file", "cut.xz": good[:-1], "twice.xz": 2 * good, "empty.xz": b""}
    for k, more in enumerate((None, *odd)):
        more and lay(given / more, odd[more])
        (kit := top / f"large/{k}").mkdir()
        try:
            rooms.fetch_kit(given.parent, kit)
            assert not more and {x.name: x.read_bytes() for x in kit.iterdir()} == {"facts": b"{}", "plain": b"x"}
        except (No, FileExistsError):
            (given / more).unlink()


def paced():
    """A client hears of ticks that were left out."""
    (out / "board").rename(top / "board")
    usual = ticks[-1]
    ticks.append(int(time.time()) - 1200)
    run("call", top / "paced", "open", url, top / "bob", *pins)
    for late in 0, 0, 60, 0:
        turn(late=late, pace=60)
        run("call", top / "paced", "fetch", says="left out ticks" * bool(late))
    (top / "board").rename(out / "board")
    ticks.append(usual)


def tests():
    unpacked()
    with patch.object(call, "token", "t" * 64, create=True):
        assert not any(map(call.heard, (b'{"x": 1e999}', b'{"TOKEN": 1, "%s": 2}' % (b"t" * 64)))) and call.heard(b'{"x": 1}')
        assert not call.heard(b"[" * 2**12 + b"]" * 2**12)
    fetch = lambda **x: run("call", home, "fetch", **x)
    run("call", home, "open", url, top / "ann", *pins)
    run("call", top / "other", "open", url, top / "ann", *pins[:3], code=3, says="missing")
    run("call", top / "other", "open", url, top / "ann", *pins[:3], "0" * 64, code=3, says="given digest")
    run("call", top / "other", "open", url, tokens["ann"], *pins, code=3, says="a file")
    run(
        "call",
        top / "other",
        "open",
        url.replace("//", "//daemon@" if os.geteuid() == 65534 else "//nobody@"),
        top / "ann",
        *pins,
        code=3,
        says="another account",
    )
    run("call", top / "other", "open", url + "x", top / "ann", *pins, code=3)
    run("call", top / "other", "open", "http://example.org", top / "ann", *pins, code=3)
    short = [SimpleNamespace(most=n) for n in (1001, 2025)]
    assert [rooms.usual(short, [0] * n, edge) for n in (9, 600, 1001) for edge in (1024, 8192)] == [
        992,
        992,
        401,
        *[1024] * 3,
    ]
    (texts := top / "texts").write_text("one\ntwo\nthree\nfour\nfive\n")
    [name] = run("call", home, "ask", texts, "--temperature", 0)
    body, own = (spool / "in" / (own := "ann-" + name)).read_bytes(), own
    assert (
        raw("ann", "PUT /asks/" + name, body) == (200, board.ticket(body).encode())
        and len([*(spool / "hands").iterdir()]) == 2
    )
    put = "PUT /asks/" + "a" * 16
    for code, *words in [
        (409, "ann", "PUT /asks/" + name, b"{}"),
        (400, "ann", put, b'{"a": 1, "a": 2}'),
        (400, "ann", put, b"[]"),
        (400, "ann", put),
        (429, "ann", put, b"{}\n{}"),
        (413, "bob", put, b"{}\n" * 7),
        (413, "bob", put, b"{}" + b" " * 2**17),
        (413, "ann", put, b"", "Content-Length: 99999999"),
        (400, "ann", put, b"{}", "Content-Length: 2\r\nContent-Length: 2"),
        (400, "ann", put, b"{}", "Content-Length: 2\r\nTransfer-Encoding: chunked"),
        (400, "ann", "PUT /board", b"{}"),
        (400, "bob", "PUT /asks/a", b"{}"),
        (401, "0" * 64, "GET /public"),
        (401, "old", "GET /public"),
        (401, "", "GET /x"),
        (200, "bob", "GET /public/text/chat.json"),
        (404, "ann", "GET /public/link/secret"),
        (404, "ann", "GET /public/../private/secret"),
        (404, "ann", "GET /public/keep"),
        (429, "bob", "GET /hands/7"),
        (200, "bob", "GET /hands/4"),
        (200, "bob", "GET /hands/4"),
        (503, "bob", "GET /hands/5"),
        (400, "ann", put, b'{"a": NaN}'),
        (501, "ann", "DELETE /board/0"),
        (404, "ann", "GET /board/99999999999999999999"),
    ]:
        assert raw(*words)[0] == code, words
    assert [len(raw(x, "GET /hands/1")[1].split()) for x in ("ann", "bob")] == [3, 4]

    reply = lambda *tokens, **more: {"share": "3" * 64, "reply": tokens, "proofs": [], "pending": True} | more
    proved = {"proofs": [{"batch": "BATCH"}], "pending": False}
    [first] = turn(
        {own: [reply(1), reply(2), {"refused": "spent"}, {}, {}]},
        taken=[(own, 0), (own, 1)],
        dropped=[(own, 2, "spent")],
    )
    lay(out / "openings" / first, b"left here")
    for who, path in (
        ("bob", "replies/" + name),
        ("bob", "replies/" + own),
        ("bob", "marks/" + own),
        ("ann", "openings/" + first),
    ):
        assert raw(who, "GET /" + path)[0] == 404
    assert board.logged((out / "board").read_text() + f"\n{'a' * 64}\n") == {first, "a" * 64}
    fetch(code=2, says="'waiting': 2, 'dropped': 1, 'waiting, not under a root': 2")
    with open(out / "board", "a") as file:
        file.write('{"torn')
    fetch(code=2)
    [batch] = turn(
        {
            own: [
                reply(1, **proved),
                reply(9, **proved),
                reply(3, **proved),
                reply(4, pending=False),
                reply(5, proofs=[{"batch": "../x"}], pending=False),
            ]
        },
        taken=[(own, 3), (own, 4)],
    )
    [place] = fetch(code=2, says="'here': 2, 'dropped': 1, 'dropped, but not on the board': 1, 'waiting': 1")
    assert ask.lines(Path(place, "replies"))[1]["reply"] == [2] and sorted(os.listdir(f"{place}/batches/{batch}")) == [
        "keep",
        "proof",
    ]
    waiting = subprocess.Popen([sys.executable, ROOT / "run/call.py", home, "fetch", "--wait", "60"])
    time.sleep(1)
    assert ask.lines(Path(place, "replies"))[2] == {"refused": "spent"}
    turn({own: [{}, {}, {}, reply(4), reply(5, **proved)]}, dropped=[(own, 3, "withheld")])
    assert waiting.wait() == 0 and fetch() == [place]
    texts.write_text("six\n" * 7)
    run("call", home, "ask", texts, code=3, says="caps")
    texts.write_text("six\n")
    assert raw("ann", "GET /most") == (200, b"98304")
    run("call", home, "ask", texts, "--bytes", 99, code=2, says="fewer lines")
    assert len([*(home / "asked").iterdir()]) == 1
    probed()
    paced()
    lay(top / "files/six", b"six")
    texts.write_text('{"file": "six", "text": "?"}\n')
    (home / "sent" / run("call", home, "ask", texts, "--files", top / "files")[0]).unlink()
    assert not run("call", home, "ask", texts, code=2, says="this waits")
    run("call", home, "fetch", code=2)
    turn(batches=0, withheld=2, late=-600)
    run("call", home, "fetch", "--due", 0, code=2, says="'overdue, not under a root': 1}\nturn 3 changes")
    lay(home / "board", (whole := (home / "board").read_bytes())[:-3] + b"9}\n")
    run("call", home, "fetch", code=3, says="own copy")
    lay(home / "board", whole)
    lay(out / "board", (out / "board").read_bytes().replace(b'"withheld": 2', b'"withheld": 1'))
    turn()
    run("call", home, "fetch", code=1, says="doesn't follow")
    run("call", top / "later", "open", url, top / "ann", *pins, "--earlier", home)
    assert (top / "later/notes").read_text() == "false board\n"
    root, paths = board.tree("seed", [str(i) for i in range(3000)])
    assert {*map(len, paths.values())} == {board.DEPTH}


def two_sites():
    """One door, token and home. Prompts of up to 100 tokens stay at the first site."""
    global url, out
    places, both = [], []
    for name, most in ("short", 200), ("long", 900):
        shutil.copytree(public.parent, site := top / name, symlinks=True)
        lay(path := site / "text/chat.json", json.dumps(json.loads(path.read_text()) | {"most": most}).encode())
        lay(
            begun(own := top / f"{name}.spool") / "hands/0",
            "".join(f"{name[0] < 'm':d}{i:063}\n" for i in range(9)).encode(),
        )
        places, both = [*places, site, own], [*both, "--next", *pins[:3], ask.text_sum(site / "text")]
    run("door", *places[2:], *places[:2], code=1, says="longer texts")
    run("door", *places[:3], places[1], code=2, says="of its own")
    for name, guard in ("record.json", b'{"safeguard": {"classifier": 9}}'), ("par", b"  judge_key = Key"):
        lay(record := places[0] / "public/record" / name, guard)
        run("door", *places, code=1, says="Site 2 lacks")
        run("door", *places, "--unguarded", "--add", "none", "nobody", says="Site 2 lacks")
        shutil.rmtree(record.parent)
    clock = SimpleNamespace(now=0.0, time=lambda: clock.now, sleep=lambda x: setattr(clock, "now", clock.now + x))
    with patch.object(entry, "time", clock):
        for start in range(1, 700):
            clock.now = start
            entry.behind_ticks([20, 35, 0])
            assert min(clock.now % 20, clock.now % 35) >= entry.TICK
    for k, facts in enumerate(('{"ahead": 9}', '{"ahead": 0, "judges": {}}')):
        lay(top / f"keyed{k}/kit/a.facts", facts.encode())
    with redirect_stdout(told := io.StringIO()):
        call.warn([top / "keyed0", top / "keyed1"])
    assert "Site 2 lacks the classifier" in told.getvalue()
    for kind, name, some in (
        ("client", "all", places),
        ("client", "first", places[:2]),
        ("client", "last", places[2:]),
    ):
        run("door", *some, "--add", kind, name, top / name)
        tokens[name] = (top / name).read_text()
    run("door", *places, "--add", "client", "last", top / "none", code=1, says="was in use")
    run("door", *places, "--add", "client", "last", top / "none", "--again", code=1, says="another token")
    words = sys.executable, ROOT / "run/door.py", *places, "--port", "0"
    with subprocess.Popen(words, stdout=subprocess.PIPE, text=True) as door:
        try:
            url = door.stdout.readline().strip()
            assert (places[3] / "in/.floor").read_text() == "100" and not (places[1] / "in/.floor").exists()
            got = [
                raw(x, f"GET /{at}public")[0] for x in ("all", "first", "last") for at in ("", "2/", "3/", "1/", "2/2/")
            ]
            assert got == [200, 200, 401, 404, 404, 200, 401, 401, 404, 401, *[401] * 5]
            run("door", *places[2:], "--port", 0, code=1, says="Another door")
            assert (places[3] / "in/.floor").exists()
            opened = lambda home, who, *words, **more: run("call", top / home, "open", url, top / who, *words, **more)
            opened("one", "all", *both[1:6], "3" * 64, *both[7:], code=3, says="other weights")
            for other in ("3" * 64, "--other-weights"), (both[6], "--other-function"):
                opened(
                    "one",
                    "all",
                    *both[1:6],
                    other[0],
                    *both[7:],
                    other[1],
                    "--vouched",
                    "me",
                    code=3,
                    says="to each site",
                )
                opened("one", "all", *both[1:6], other[0], *both[7:], other[1], "--vouched=me", code=3, says="to each site")
            words = *both[1:6], "3" * 64, *both[7:], "--other-weights", "--vouch", "me"
            opened("short.word", "all", *words, code=3, says="unrecognized arguments: --vouch")
            opened("one", "all", *both[6:], *both[:5], code=3, says="Site 1 isn't open")
            opened("one", "first", *both[1:], code=3, says="unknown at this site")
            opened("one", "first", *both[1:], "--earlier", top / "later", code=3, says="begun with other words")
            opened("one", "first", *both[1:], "--vouched", "nobody", code=3, says="begun with other words")
            opened("one", "all", *both[1:], code=3, says="other words")
            words = *both[1:7], "4" * 64, *both[8:]
            opened("guards", "all", *words, says="differs from site 1 in: safeguards\nPrompts of over 100 tokens can go")
            kept = (path := places[2] / "public/kit.txz").read_bytes()
            lay(shutil.copytree(top / "kit", kit := top / "variant") / "prove", b"prove M.V2\n")
            with tarfile.open(path, "w:xz") as packed:
                [packed.add(x, x.name) for x in kit.iterdir()]
            words = *both[1:8], folder_sum(kit), both[9]
            opened("two", "all", *words, code=3, says="other functions")
            opened("two", "all", *words, "--other-function")
            assert subprocess.run([sys.executable, ROOT / "run/ask.py", top / "two", "--vouched", "me"]).returncode
            opened("vouched", "all", *words, "--vouched", "me", code=3, says="in a new HOME")
            assert all('"nobody"' in (top / f"vouched/{x}/pins").read_text() for x in "12")
            lay(path, kept)
            kept = (path := places[2] / "text/bytes").read_bytes()
            lay(path, kept + b"\n")
            opened("bytes", "all", *both[1:-1], ask.text_sum(path.parent), says="differs from site 1 in: tokens")
            assert len({ask.Home.form.func(SimpleNamespace(path=top / "bytes" / x)) for x in "12"}) == 2
            lay(path, kept)
            assert "differs" not in said("call", top / "alike", "open", url, top / "all", *both[1:])[2]
            words = *both[1:6], "3" * 64, *both[7:], "--other-weights", "--vouched", "nobody"
            assert "to each site" not in said("call", top / "nobody", "open", url, top / "all", *words)[2]
            opened("taken", "all", *both[1:], "--earlier", "-", "--earlier", top / "later")
            run("call", top / "taken", "ask", top / "none", code=2, says="a no or an alarm")
            assert "false board" in (top / "taken/1/notes").read_text()
            opened("both", "all", *both[1:])
            (texts := top / "texts").write_text(
                "".join(
                    json.dumps({"text": "x " * n, "raw": True} | ({"limit": limit} if limit else {})) + "\n"
                    for n, limit in ((2, 0), (120, 0), (49, 700), (55, 700), (55, 9), (500, 0))
                )
            )
            run("call", home := top / "both", "ask", texts, code=2, says="line 6: site 2, prompt and reply")
            assert not any(home.glob("?/inbox/*"))
            texts.write_text("".join(texts.read_text().splitlines(True)[:5]))
            (places[3] / "SHUT").touch()
            run("call", home, "ask", texts, code=3, says="try later")
            (places[3] / "SHUT").unlink()
            a, b = run("call", home, "ask", texts, says="texts: 2 4")
            asked = [ask.lines(x / "in" / f"all-{name}") for x, name in zip(places[1::2], (a, b))]
            assert [[(r["limit"], r["hand"][0]) for r in x] for x in asked] == [
                [(195, "0"), (101, "0"), (9, "0")],
                [(659, "1"), (700, "1")],
            ], asked
            run("ask", home, texts, top / "probes", code=1, says="by run/call.py")
            run("ask", home, "--vouched", "nobody")
            assert all(b"nobody" in x.read_bytes() for x in home.glob("?/pins"))
            pinned = (home / "2/pins").read_bytes()
            other = [x | {"weights": "3" * 64} for x in ask.lines(home / "2/pins")]
            lay(home / "2/pins", "".join(json.dumps(x) + "\n" for x in other).encode())
            run("ask", home, "--vouched", "me", code=1, says="to each site")
            run("ask", home, "--vouched", "nobody")  # It only tightens.
            lay(home / "2/pins", pinned)
            reply = {"prompt": [5] * 150, "reply": [30, 7], "state": "yes", "word": "exact"}
            lay(found := home / f"1/checked/{a}.000000", json.dumps(reply).encode())
            texts.write_text(json.dumps({"text": "x " * 40, "after": f"{a}:1"}))
            assert (home / "2/sent" / run("call", home, "ask", texts)[0]).exists()  # A talk outgrows its site.
            lay(found, json.dumps(reply | {"word": "consistent"}).encode())
            run("call", home, "ask", texts, code=2, says="hasn't passed")
            found.unlink()
            lay(home / "2/notes", b"false board\n")
            assert len(run("call", home, "fetch", code=2)) == 3 and "false board" in (home / "1/notes").read_text()
            run("door", *places[:2], "--add", "none", "all")
            assert raw("all", "GET /2/public")[0] == 401
        finally:
            door.terminate()
            out = spool / "out"


def said(name, *words):
    """Exit code and output of a call whose code the case itself weighs."""
    done = subprocess.run([sys.executable, ROOT / f"run/{name}.py", *map(str, words)], capture_output=True, text=True)
    assert not any(x in done.stdout + done.stderr for x in tokens.values()), (words, done)
    return done.returncode, done.stdout, done.stderr


def pair(name):
    """Two sites behind one door, with a kit that check.py reads, and a token for both."""
    global url
    kit, places, both = top / name / "kit", [], []
    for file in "proof.thin", "facts":
        facts = dict(most=900, spans=1, ahead=0, judge=0, slots=1, vocabulary=1248, hottest=256, extra=0)
        lay(kit / file, json.dumps(facts).encode())
    for site_name, most in ("short", 200), ("long", 900):
        shutil.copytree(public.parent, site := top / name / site_name, symlinks=True)
        lay(path := site / "text/chat.json", json.dumps(json.loads(path.read_text()) | {"most": most}).encode())
        with tarfile.open(site / "public/kit.txz", "w:xz") as packed:
            for file in "proof.thin", "facts":
                packed.add(kit / file, file)
        hands = "".join(f"{site_name[0] < 'm':d}{i:063}\n" for i in range(30)).encode()
        lay(begun(own := top / name / f"{site_name}.spool") / "hands/0", hands)
        places, both = [*places, site, own], [*both, "--next", *pins[:2], folder_sum(kit), ask.text_sum(site / "text")]
    run("door", *places, "--add", "client", who := f"{name}all", top / who)
    tokens[who] = (top / who).read_text()
    door = subprocess.Popen(
        [sys.executable, ROOT / "run/door.py", *places, "--port", "0"], stdout=subprocess.PIPE, text=True
    )
    url = door.stdout.readline().strip()
    return door, places, both[1:]


def held_no():
    """Behind one door probes and unsent asks don't fall between sites."""
    door, places, pinned = pair("held")
    try:
        run("call", top / "held/ann", "open", url, top / "heldall", *pinned)
        # Earlier rows whose prompts belong to site 1 are no probes at site 2
        rows = [
            {
                "hand": f"{i:064}",
                "prompt": [5, 20 + i],
                "reply": [30, 7],
                "limit": 9,
                "temperature": 0,
                "state": "yes",
                "score": [0, 0, 1],
                "ending": "finished",
                "cut": False,
                "by": "earlier",
            }
            for i in range(2)
        ]
        ask.add(top / "held/ann/2/asked/000000.a.bb", rows)
        ask.add(top / "held/ann/2/checked/bb.000000", rows)
        before = {*(places[3] / "in").iterdir()}
        run("call", top / "held/ann", "probe", code=2, says="belong to the site ahead")
        assert {*(places[3] / "in").iterdir()} == before
        # Fetch sends an ask that waits in a closed group
        run("call", top / "held/bob", "open", url, top / "heldall", *pinned)
        (texts := top / "held/texts").write_text(json.dumps({"text": "x " * 150, "raw": True, "limit": 9}) + "\n")
        [name] = run("call", top / "held/bob", "ask", texts)
        assert (sent := top / "held/bob/2/sent" / name).exists()
        said("call", top / "held/bob", "check", *TOY, "--close", "--hours", "0")
        sent.unlink()
        said("call", top / "held/bob", "fetch")
        assert sent.exists()
        run("call", top / "held/bob", "ask", texts)
    finally:
        door.terminate()
        door.wait()


def erased():
    """An ask erased from a site's inbox leaves that site's word standing behind one door."""
    import check

    door, places, pinned = pair("erased")
    try:
        home = top / "erased/ann"
        run("call", home, "open", url, top / "erasedall", *pinned)
        (texts := top / "erased/texts").write_text(
            "".join(json.dumps({"text": "x " * n, "raw": True, "limit": 9}) + "\n" for n in (3, 250))
        )
        names = run("call", home, "ask", texts)
        for k, name in enumerate(names, 1):
            site = home / str(k)
            pinned_here = json.loads((site / "pins").read_text())
            build = record.tagged(
                f"{record.digest(check.ROAD)}{record.digest(check.VERIFIER)} {pinned_here['kit']} {json.dumps(pinned_here)}".encode()
            )
            [row] = ask.lines(next(site.glob("asked/*")))
            row |= {"reply": [30, 7], "state": "yes", "score": [0, 0, 1], "ending": "finished", "cut": False}
            row |= {"build": build, "toy": True, "seed": "1" * 64, "batches": [f"batch {k}"], "ask": name, "told": [{"piece": 1, "hits": "clear"}]}
            ask.add(site / f"checked/{name}.000000", [row])
        checks = lambda at: said("call", at, "check", *TOY, "--take-padded")
        first = checks(home)
        for word, code in ("NOT PASSED", 2), ("CONSISTENT, too few to judge", 6), ("PASSED", 0):  # A closed group keeps its word.
            lay(home / "2/notes", f"closed {names[1]} {word}\n".encode())
            now = checks(home)
            assert now[0] == code and now[1].splitlines()[-1].startswith(f"{word} [site 1: PASSED"), now
            lay(home / "1/notes", f"closed {names[0]} PASSED\n".encode())
            assert checks(home)[0] == 3  # Nothing is open.
            lay(home / "1/notes", b"")
        lay(home / "2/notes", b"alarm\n")
        run("call", home, "ask", texts, code=2, says="a no or an alarm")
        assert "alarm" in (home / "1/notes").read_text() and len([*home.glob("?/inbox/*")]) == 2
        [lay(x, b"") for x in home.glob("?/notes")]
        (home / "2/inbox" / names[1]).unlink()
        code, shown, _ = checks(home)
        alone = said("call", home / "2", "check", *TOY, "--take-padded")
        assert code != 0 and "site 2: PASSED" not in shown and alone[0] != 0, (first, shown, alone)
    finally:
        door.terminate()
        door.wait()


def restarted():
    """A door that comes back with fewer sites serves no home at the wrong one, and shows no empty board for a site that it lacks."""
    door, places, pinned = pair("again")
    ann, port = top / "again/ann", url.rpartition(":")[2]

    def anew(*some):
        door.terminate(), door.wait()
        words = sys.executable, ROOT / "run/door.py", *some, "--port", port
        return (new := subprocess.Popen(words, stdout=subprocess.PIPE)).stdout.readline() and new

    try:
        run("call", ann, "open", url, top / "againall", *pinned)
        run("door", *places[2:], "--add", "client", "alone", top / "alone")
        tokens["alone"] = (top / "alone").read_text()
        door = anew(*places[2:])
        assert [raw(x, "GET /public")[0] for x in ("againall", "alone")] == [401, 200]
        (texts := top / "again/texts").write_text("a\n")
        run("call", ann, "ask", texts, code=3, says="unknown at this site")
        assert not [*places[3].glob("in/[!.]*"), *ann.glob("?/inbox/*")]
        door = anew(*places[:2])
        assert raw("againall", "GET /2/board/0")[0] == 401
        door = anew(*places)
        for path in (x for spool in places[1::2] for x in spool.glob("in/.door/tokens/*")):  # as an older door wrote them
            lay(path, json.dumps({k: v for k, v in json.loads(path.read_text()).items() if k != "place"}).encode())
        assert [raw("againall", f"GET /{at}public")[0] for at in ("", "2/")] == [200, 401]
        for path in places[1].glob("in/.door/tokens/*"):
            lay(path, json.dumps(json.loads(path.read_text()) | {"kind": "reader"}).encode())
        assert raw("againall", "GET /public")[0] == 401
    finally:
        door.terminate()
        door.wait()


def faults():
    """A missing module is no "no", "nobody" at one site alone gives no verdict, and a stop doesn't hide a no."""
    door, places, pinned = pair("faults")
    try:
        run("call", home := top / "faults/ann", "open", url, top / "faultsall", *pinned)
        lacks = "import runpy, sys; sys.modules['tokenizers'] = None; del sys.argv[0]; runpy.run_path(sys.argv[0], run_name='__main__')"
        done = subprocess.run(
            [sys.executable, "-I", "-c", lacks, ROOT / "run/call.py", home, "check", "--once"], capture_output=True
        )
        assert done.returncode == 3 and b"tokenizers" in done.stderr, done
        run("ask", home / "1", "--vouched", "nobody")
        run("call", home, "check", *TOY, code=3, says="Only some")
        run("ask", home / "2", "--vouched", "me")
        run("call", home, "check", *TOY, code=3, says="Only some")
        run("call", home, "ask", top / "none", code=3, says="Only some")
        run("ask", home, "--vouched", "nobody")
        assert "Only some" not in said("call", home, "check", *TOY)[2]
        (texts := top / "faults/texts").write_text(
            "".join(json.dumps({"text": "x " * n, "raw": True, "limit": 9}) + "\n" for n in (3, 250))
        )
        run("call", home, "ask", texts)
        lay(places[1] / "out/board", b'{"turn": 5, "dropped": "' + b"0" * 64 + b'"}\n')
        words = sys.executable, ROOT / "run/call.py", home, "check", *TOY, "--wait", "99"
        with subprocess.Popen(words, stdout=subprocess.PIPE) as waiting:
            next(x for x in waiting.stdout if x.startswith(b"site 1: NO"))
            time.sleep(3), waiting.terminate()
            last = waiting.stdout.read().splitlines()[-1]
            assert last.startswith(b"NO [site 1: NO") and waiting.wait() == 1, last
    finally:
        door.terminate()
        door.wait()


def apart():
    """A home over two doors: lines go by their length, and alarms and failed groups cross on an unlisted commitment alone."""
    door, places, pinned = pair("apart")
    door.terminate(), door.wait()
    doors, at, failed = [], [], f"failed {'a' * 64} {'b' * 64}"
    try:
        for name, some in ("near", places[:2]), ("far", places[2:]):
            run("door", *some, "--add", "client", name, top / name)
            tokens[name] = (top / name).read_text()
            words = sys.executable, ROOT / "run/door.py", *some, "--port", "0"
            doors.append(subprocess.Popen(words, stdout=subprocess.PIPE, text=True))
            at += [[doors[-1].stdout.readline().strip(), top / name]]
        (texts := top / "apart/texts").write_text(
            "".join(json.dumps({"text": "x " * n, "raw": True, "limit": 9}) + "\n" for n in (3, 250))
        )
        listed = (ROOT / "client/kits.txt").read_text().split()[0]
        for home, crossed in (top / "apart/ann", {"alarm", failed}), (top / "apart/bob", set()):
            run("call", home, "open", *at[0], *pinned[:5], *at[1], code=3, says="as many digests")
            run("call", home, "open", *at[0], *pinned[:5], at[1][0] + "/2", at[1][1], *pinned[5:], code=3, says="own address")
            run("call", home, "open", *at[0], *pinned[:5], *at[1], *pinned[5:], *pinned[4:], code=3, says="own address")
            run("call", home, "open", *at[0], *pinned[:5], at[1][0], at[0][1], *pinned[5:], code=3, says="token of its own")
            run("call", home, "open", *at[0], *pinned[:5], *at[1], *pinned[5:])
            a, b = run("call", home, "ask", texts)
            assert (places[1] / f"in/near-{a}").exists() and (places[3] / f"in/far-{b}").exists()
            reply = {"prompt": [5] * 150, "reply": [30, 7], "state": "yes", "word": "exact"}
            lay(found := home / f"1/checked/{a}.000000", json.dumps(reply).encode())
            lay(talk := top / "apart/talk", json.dumps({"text": "x " * 40, "after": f"{a}:1"}).encode())
            run("call", home, "ask", talk, code=2, says="at another door")
            found.unlink()
            for path in [*home.glob("?/pins")] * (not crossed):
                lay(path, json.dumps(json.loads(path.read_text()) | {"weights": listed}).encode())
            lay(home / "1/notes", f"alarm\nfalse board\n{failed}\n".encode())
            run("call", home, "fetch", code=2)
            assert {*(home / "2/notes").read_text().splitlines()} - {""} == crossed
    finally:
        [x.terminate() or x.wait() for x in doors]


def broken_off():
    """A tick that stops ahead of its line, or behind it, is ended once."""
    (stage := spool / ".stage").mkdir()
    vars(service).update(
        o=Namespace(pace=0, hours=1, spool=spool), out=out, stage=stage, private=top, stock=lambda: None
    )
    for module, name in (board, "post"), (service.erase, "later"):
        before, real, batch = len(ask.lines(out / "board")), getattr(module, name), os.urandom(32).hex()
        lay(stage / f"batches/{batch}/proof", b"proof")
        setattr(module, name, None)
        with suppress(TypeError):
            service.hand_out(0, ["batches/" + batch], {"batches": [batch], "withheld": 0, "taken": [], "dropped": []})
        setattr(module, name, real)
        service.hand_out(), service.hand_out()
        assert [x["batches"] for x in ask.lines(out / "board")[before:]] == [[batch]] and (
            out / "batches" / batch
        ).exists()


def false_doors():
    sized = lambda body: b"HTTP/1.0 200 \r\nContent-Length: %d\r\n\r\n%s" % (len(body), body)
    for said in (
        sized(b'["../x"]'),
        sized(b'["/x"]'),
        sized(b'[".x"]'),
        sized(b'["a", "a/b"]'),
        sized(b"[]"),
        sized(b" " * 2**17),
        sized(b"[" * 9999),
        sized(b'["a"]')[:-1],
        b"HTTP/1.0 302 \r\nLocation: http://example.org\r\n\r\n",
        b'HTTP/1.0 200 \r\n\r\n["a"]',
        tokens["ann"].encode(),
        b"HTTP/1.0 500 %s\r\n\r\n" % tokens["ann"].encode(),
    ):
        answer = lambda link, *_: link.recv(9999) and link.sendall(said)
        with TCPServer(("127.0.0.1", 0), answer) as server:
            Thread(target=server.serve_forever, args=[0.01]).start()
            try:
                run(
                    "call",
                    top / "new/home",
                    "open",
                    f"http://127.0.0.1:{server.server_address[1]}",
                    top / "ann",
                    *pins,
                    code=3,
                )
            finally:
                server.shutdown()
        assert os.listdir(top / "new") == []


with tempfile.TemporaryDirectory() as top:
    top, tokens, ticks = Path(top), {}, [int(time.time()) - 1200]
    public, spool, home = top / "site/public", top / "spool", top / "home"
    os.environ["XDG_STATE_HOME"] = str(top / "state")
    out, pins = begun(spool) / "out", site()
    lay(spool / "hands/letter", b"no sheet")
    run("door", top / "site", top / "kit", "--add", "client", "ann", top / "none", code=1, says="wasn't begun")
    (begun(top / "linked") / "hands").symlink_to(top / "kit")
    run("door", top / "site", top / "linked", code=1, says="has links")
    run("door", top / "no site", spool, code=1, says="is missing")
    for kind, name, file in (
        ("client", "ann", "old"),
        ("client", "ann", "ann"),
        ("client", "bob", "bob"),
    ):
        run("door", top / "site", spool, "--add", kind, name, top / file, "--lines", 6, *["--again"] * (file == "ann"))
        tokens[file] = (top / file).read_text()
    run("door", top / "site", spool, "--add", "client", "bob", top / "none", code=1, says="was in use")
    run("door", top / "site", spool, "--add", "reader", "eve", top / "none", code=1, says="takes client")
    with subprocess.Popen(
        [sys.executable, ROOT / "run/door.py", top / "site", spool, "--port", "0"], stdout=subprocess.PIPE, text=True
    ) as door:
        try:
            url = door.stdout.readline().strip()
            tests()
        finally:
            door.terminate()
    run("call", home, "fetch", code=3)
    (top / "new").mkdir()
    false_doors()
    words = "toy", top / "all.py", "--spec", "fastest", "--length-keys", "all", "--longer", "256K", "--share", "alone"
    run("all", *words, code=3, says="--share alone")
    two_sites()
    held_no()
    erased()
    restarted()
    faults()
    apart()
    broken_off()
print("passed")
