# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Turns a client's texts into a file for the provider, and keeps the record.

    python3 run/ask.py HOME --open PUBLIC WEIGHTS SAFEGUARD VK TEXT [--vouched WHO]    once
    python3 run/ask.py HOME TEXTS INBOX [--hands SHEET...] [--temperature 0|1] [--limit TOKENS] [--exact] [--files FOLDER]
    python3 run/ask.py HOME --probe INBOX [--hands SHEET...]            asks again for the last token of up to 100 greedy and 100 drawn replies
    python3 run/ask.py HOME --remake CHECKPOINT                         compares the digest TEXT with the files of the model's maker

PUBLIC is the provider's folder, with the folder text in or beside it. The trusted digests are typed from a source apart: both commitments, the verifier key's digest (run/kit.py), and the sum of tokenizer and chat form.
Behind SAFEGUARD +NAME:DIGITS+NAME.prompt:DIGITS gives both commitments of a judge.
The file in INBOX is for the provider's eyes alone. One of over --bytes (64 MiB, as run/door.py), or for a length key among --shut "NAMES", isn't made, since it would count as missing.
A HOME for several sites (run/call.py) takes --remake for all of them, and --vouched too if all trust the same weights and function or it is "nobody" (else HOME/K takes it), and asks through the door.
SHEET comes from the provider (run/seeds.py), for this client alone, and lasts until its hands are used up.
TEXTS is a file, or a folder of plain files that each become an ask. A file has a text on each line, or {"text", and if wanted "system",
"temperature", "limit", "raw": true, "booked": true, "after": "NAME:LINE", "file": NAME}, where "after" continues a checked reply and a raw text goes without the chat form.
NAME is a plain file below FOLDER, whose text goes ahead of "text". If the provider has length keys (run/rooms.py), the limit picks the key together with the prompt. Unnamed it is 1,024, or what a shorter key leaves if the prompt takes at most half of it, and never so much that it leaves the keys with bars. With "booked" a short reply stays under that key, which hides its length.
With --exact only exact replies will pass. Then, or under --vouched nobody, "after" takes only such. It tests the last reply alone, so ask the whole talk so.
--vouched WHO, with --open or later, names someone apart from the provider who vouches for how the weights were made. With "nobody" a greedy reply passes only if it is exact.
--open takes the verifier's listed programs and, if klv is built, the files for it that the provider offers and run/lean.sums lists (run/lean.py accept), these but with --no-lean.
With --open, --earlier HOME takes over the asks and findings of an earlier home, so that they count against the group. A pass needs this home's own replies.
CHECKPOINT has config.json, tokenizer.json and the chat template, from the maker. It needs jinja2.
"""

import os
import sys

if (
    __name__ == "__main__" and os.environ.pop("PYTHONPATH", None) is not None
):  # No module comes from the caller's folders.
    os.execv(sys.executable, sys.orig_argv)
import argparse
import fcntl
import json
import re
import secrets
import tempfile
import time
from collections import Counter, defaultdict
from functools import cache, cached_property
from importlib import import_module
from itertools import pairwise
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from record import tagged
from own import STATE, No, begun, fence, handed, loads, private, sheltered, strangers, take
from run import rooms
from run.band import band
from run.seeds import H
from run.text import Chat, make_for

STACKS = "weights", "safeguard"
GUARDS = r"[0-9a-f]{64}(\+[\w.]{1,60}:[0-9a-f]{64})*"
TEXT = "text/tokenizer.json", "text/chat.json", "text/bytes"
TYPES = dict(text=str, system=str, temperature=int, limit=int, after=str, file=str, raw=bool, booked=bool)
KEPT = "prompt", "band", "probe", "sent", "exact"  # keys that stay in the home
STAYS = {"false board": "false board|closed .* NO", "alarm": "alarm|closed .* ALARM"}  # notes, by what they follow from


def text_sum(folder, read=handed):
    return H(9, b"".join(H(9, read(Path(folder).parent, name) or b"") for name in TEXT)).hex()


def lines(path):
    return [*map(json.loads, path.read_bytes().splitlines())]


def add(path, records):
    """Writes a new file, whole or not at all."""
    with open(
        part := path.with_name(f".{path.name}.{os.urandom(4).hex()}"), "x", opener=lambda *x: os.open(*x, 0o600)
    ) as file:
        file.writelines(json.dumps(r) + "\n" for r in records)
    os.link(part, path)
    part.unlink()


NOBODY = "", "nobody", "none", "noone", "no", "na"


def backer(pins, unsaid=None):
    """Who vouched for the weights, as client/src/road/groups.rs reads it."""
    who = pins.get("vouched", unsaid)
    return "nobody" if who and "".join(filter(str.isalnum, who.lower())) in NOBODY else who


def vouch(home, who):
    if not re.fullmatch(r"[\w .\-/&@']{1,79}", who.strip(), re.ASCII):
        raise No("--vouched takes a short name in plain letters, without commas or brackets")
    add(new := home / f".pins.{os.urandom(4).hex()}", [lines(home / "pins")[0] | {"vouched": who.strip()}])
    new.replace(home / "pins")
    print("Vouched for by", backer({"vouched": who.strip()}), file=sys.stderr)


def open_home(place, public, *pins, earlier=None, vouched=None, lean=True):
    """Whole or not at all."""
    if os.path.lexists(place):
        raise No(f"{place} exists")
    with tempfile.TemporaryDirectory(dir=place.parent, prefix=".") as part:
        fill(home := Path(part, "home"), public, pins)
        if vouched is None and earlier and backer(lines(earlier / "pins")[0]) == "nobody":
            vouched = "nobody"
        vouched is None or vouch(home, vouched)
        earlier and take_over(home, Home(earlier))
        home.rename(place)
    take(sheltered(place))
    (lean or Path(public, "lean").exists()) and offered(place, lambda name: handed(public, name, 2**28), lean)


def offered(home, get, lean=True):
    """The verifier's programs, and Lean's small files."""
    proved = import_module("proved.door").accept(home, get)
    if not lean:
        return proved
    try:
        from run.lean import accept
    except (Exception, SystemExit) as why:
        return print("No files for Lean are taken:", why, file=sys.stderr) or proved
    return accept(home, get) or proved


def typed(ids):
    """The first two trusted words."""
    more = (f"+{key}:{x}" for key, x in ids.get("judges", {}).items())
    return ids.get("weights") or ids["root"], ids["safeguard"] + "".join(more)


def guards(word):
    """The commitments in the second one."""
    if not re.fullmatch(GUARDS, word, re.A):
        raise No("a digest has 64 hex digits")
    first, *more = word.split("+")
    found = {"safeguard": first}
    for key, x in (x.split(":") for x in more):
        found.setdefault("judges", {})[key] = x
    return found


def fill(home, public, pins):
    if len(pins) != 4 or not all(re.fullmatch("[0-9a-f]{64}", pin) for pin in pins[:1] + pins[2:]):
        raise No("a digest has 64 hex digits")
    named, own = ["root" if (handed(public, "keep/root.id") or b"").hex() == pins[0] else "weights"], guards(pins[1])
    ids = {named[0]: pins[0], "safeguard": own["safeguard"]}
    if any((handed(public, f"keep/{name}.id") or bytes.fromhex(pin)).hex() != pin for name, pin in ids.items()):
        raise No("the provider names other commitments than these")
    if named[0] == "weights" and handed(public, "keep/root.id"):
        raise No("this provider's seeds follow the root's commitment, so give that, from your voucher and not from the provider")
    keep = [f"keep/{stack}.{end}" for stack in STACKS for end in ("proof", "names")]
    keep += [
        f"keep/{name}"
        for name in "twin.proof twin.names twin.receipt root.proof root.names".split() * ("root" in named)
    ]
    several = rooms.names(public := Path(public))
    files = {
        name: handed(public.parent if name in TEXT and not (public / "text").exists() else public, name)
        for name in (*TEXT, *keep)
    }
    files |= {
        "keep/judge." + name[5:]: handed(public, "judge/" + name)
        for name in keep[:4] * os.path.lexists(public / "judge")
    }
    seals = [x.name for x in public.glob("keep/*index.seal") if re.fullmatch(r"[\w-][\w.-]*", x.name, re.A)]
    files |= {f"keep/{x}": handed(public, f"keep/{x}", 2**20) for x in sorted(seals)[:32]}  # for makers of keys alone
    if None in files.values():
        raise No("a file is missing")
    files |= rooms.for_makers(public) if several else {}
    for folder in "", "text", "keep", "kit", "asked", "checked", "record":
        (home / folder).mkdir(mode=0o700)
    rooms.fetch_kit(public, home / "kit")
    for name, content in files.items():
        (home / name).write_bytes(content)
    (home / "keep/sums").write_text(
        "".join(f"{name} {tagged(x)}\n" for name, x in files.items() if name.startswith("keep/"))
    )  # So an own fault isn't taken for the provider's.
    if pins[2] != rooms.kit_sum(home / "kit") or pins[3] != text_sum(home / "text"):
        raise No("the verifier key, or tokenizer and chat form, don't have the given digest")
    if pins[2] not in Path(__file__).resolve().parents[1].joinpath("client/kits.txt").read_text():
        print(
            "client/kits.txt doesn't list this verifier key, so read what it proves (fp spec HOME/kit). Checks give a verdict on it only once you have made it yourself and Lean has kept it (fp index --from), or with --unkept.",
            file=sys.stderr,
        )
    add(
        home / "pins", [{named[0]: pins[0]} | own | dict(kit=pins[2], text=pins[3], salt=os.urandom(16).hex())]
    )  # The salt is for the rule, and secret.


def sites(path):
    """The homes for the sites of one door, the shortest first."""
    return [path / x for x in (handed(path, "sites") or b".").decode().split()]


class Home:
    def __init__(self, path):
        self.path, [self.pins], self.lock = begun(path, new=False), lines(path / "pins"), os.open(path, os.O_RDONLY)
        if strangers(path.stat()):
            sys.exit(f"Other accounts can look into {path}. Its owner can close it (chmod go=).")
        try:
            fcntl.flock(self.lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            print("Waiting for another call on this home.", file=sys.stderr, flush=True)
            fcntl.flock(self.lock, fcntl.LOCK_EX)

    @cached_property
    def chat(self):
        if text_sum(self.path / "text") != self.pins.get("text"):
            raise ValueError("tokenizer and chat form have no given digest, or have changed")
        return Chat(self.path / "text")

    @cached_property
    def form(self):
        """Homes with the same form make the same tokens."""
        chat = loads((self.path / TEXT[1]).read_text()) | {"most": 0}
        return tagged(b"".join((self.path / x).read_bytes() for x in TEXT[::2]) + json.dumps(chat).encode())

    @cached_property
    def rooms(self):
        return rooms.of_home(self.path)

    def asked(self):
        return {path.suffix[1:]: path for path in sorted((self.path / "asked").glob("[!.]*"))}

    def labels(self):
        return {path.suffix[1:]: path.name[7:] for path in (self.path / "asked").glob("[!.]*")}

    def checked(self, name):
        """The newest findings on an ask."""
        found = sorted((self.path / "checked").glob(f"{name}.*"))
        return lines(found[-1]) if found else None, self.path / f"checked/{name}.{len(found):06}"


def take_over(home, earlier):
    """What is still open there counts as missing. A talk goes on only in the same tokens."""
    other = {} if earlier.form == Home.form.func(argparse.Namespace(path=home)) else {"word": None}
    for name, path in earlier.asked().items():
        add(home / "asked" / path.name, asked := lines(path))
        found = earlier.checked(name)[0] or [r | {"reply": []} for r in asked]
        add(
            home / f"checked/{name}.000000",
            [
                r
                | {"by": "earlier"}
                | other
                | ({} if r.get("state") in ("yes", "no") else {"state": "missing", "why": "its home was left"})
                for r in found
            ],
        )
    notes = (handed(earlier.path, "notes") or b"").decode()
    with open(home / "notes", "a", opener=lambda *x: os.open(*x, 0o600)) as file:
        file.writelines(x + "\n" for x, words in STAYS.items() if re.search(f"^({words})$", notes, re.M))
        file.writelines(re.findall("^failed [0-9a-f ]+\n", notes, re.M))


def rules_of(home):
    return rooms.rules(home.path / "kit")


def edge(home, name="edges.txt", usual=1024):
    """The longest room for which the rule has bars, as in the road. By ties.txt, how far rooms score alike."""
    return rooms.edge(home.path / "kit", name, usual)


def lower(home, own, room):
    """Whether a smaller room may seat the request, which then shows that the reply is short."""
    whole = rooms.by_length(home.path / "kit") and all(
        json.loads(path.read_text())["spans"] == 1
        for path in home.path.glob("kit/*.facts")
        if "judge-" not in path.name
    )
    return whole and "booked" not in own and home.rooms[0].most < room.most <= edge(home, "ties.txt", 0)


def remake(home, checkpoint):
    with tempfile.TemporaryDirectory() as folder:
        kit, ahead = home.path / "kit", [f"{x.name}." for x in home.rooms]
        held = next((x for x in ahead if any(kit.glob(f"{x}proof.*"))), "")
        make_for(
            rooms.verifier(kit, "proof", held)[1],
            checkpoint,
            made := Path(folder, "text"),
            *kit.glob("*judge-*.proof.thin"),
            longest=ahead and json.loads((kit / f"{ahead[-1]}facts").read_text()),
        )
        if text_sum(made) != home.pins["text"]:
            raise No("the maker's files give another tokenizer or chat form")
        moved = [*map((chat := Chat(made)).words.id_to_token, chat.moved)]
        if moved and " far " in rules_of(home):
            raise No("two tokens have changed numbers, which these weights never do")
    print("Tokenizer and chat form are the maker's.")
    moved and print(f"But {ascii(moved)} have changed numbers. The commitment doesn't show that the weights' rows did so too: ask who vouches.")


def probes(home):
    """Each draw takes from the replies that no earlier one has seen, and the hands that it saw."""
    seen, found = {*(home.path / "drawn").read_text().split()} if (home.path / "drawn").exists() else set(), {}
    new = {
        r["hand"]: r
        for name in home.asked()
        for r in home.checked(name)[0] or ()
        if r["state"] == "yes" and r["hand"] not in seen and "probe" not in r
    }
    for r in secrets.SystemRandom().sample([*new.values()], len(new)):
        if r["score"] and r["ending"] == "finished" and not r["cut"] and 1 < len(r["reply"]) < r["limit"]:
            found.setdefault("drawn" if r["temperature"] else "greedy", {}).setdefault(tuple(r["prompt"]), r)

    def again(r):
        """A probe stays in its reply's room, since a smaller one may be shut."""
        before = r["prompt"] + r["reply"][:-1]
        stays = rooms.book(home.rooms, before, 1) == rooms.book(home.rooms, r["prompt"], r["limit"])
        kept = {key: r[key] for key in r.keys() & {"booked"}}
        return kept | {"before": before, "limit": 1 if stays else r["limit"] - len(r["reply"]) + 1}

    return [
        {"text": "", "raw": True, "temperature": 0, "probe": kind} | again(r)
        for kind, own in found.items()
        for r in [*own.values()][:100]
    ], [*new]


def sent(asked):
    return [{key: x for key, x in r.items() if key not in KEPT} for r in asked]


def size(asked):
    return sum(len(json.dumps(r)) + 1 for r in sent(asked))


def unspent(home):
    with open(home.path / "hands", "ab") as file:
        file.writelines(
            x + b"\n"
            for sheet in o.hands
            for x in re.findall(rb"\b[0-9a-f]{64}\b", handed(sheet.parent, sheet.name) or b"")
        )
    used = {line["hand"] for path in home.asked().values() for line in map(json.loads, path.open("rb"))}
    return iter(
        dict.fromkeys(
            x for x in (home.path / "hands").read_text().split() if re.fullmatch("[0-9a-f]{64}", x) and x not in used
        )
    )


def ask(homes, door):
    """A refusal leaves all unasked. DOOR lays so many hands in a home, and names the bytes and the shut length keys of its site."""
    for home in homes:
        home.inbox = home.path / "inbox" if door else o.inbox
        home.inbox.mkdir(mode=0o700, exist_ok=True)
    door or fence(home.path, home.inbox, shared=())
    wanted, seen, asks = defaultdict(list), {}, defaultdict(list)
    if o.probe:
        for home, ahead in zip(homes, [None, *homes]):
            drawn, seen[home] = probes(home)
            floor, short = ahead and rooms.floor(ahead.chat.most), 0
            for own in drawn:
                fits = (prompt := home.chat.of(own)) and not home.rooms or rooms.book(home.rooms, prompt, own["limit"])
                if fits and floor and len(prompt) <= floor:  # The service refuses it: it belongs to the site ahead.
                    short += 1
                elif fits:
                    wanted[home].append((None, 0, own, prompt))
            if unfit := len(drawn) - len(wanted.get(home, ())) - short:
                print(f"No length key holds {unfit} of the probes.", file=sys.stderr)
            if short:
                print(
                    f"{short} probes are left out at site {home.path.name}: their prompts belong to the site ahead.",
                    file=sys.stderr,
                )
    else:
        for texts in sorted(o.texts.glob("[!.]*")) if o.texts.is_dir() else [o.texts]:
            for home, *line in requests(homes, texts):
                wanted[home].append((texts, *line))
    if not wanted:
        raise No("there is nothing to ask")
    for home, some in wanted.items():
        most, shut = door(home.path, len(some)) if door else (None, [])
        home.bytes, home.shut = o.bytes or most or 2**26, shut if o.shut is None else o.shut.split()
        hands, room = unspent(home), 0
        for texts, number, own, prompt in some:
            place = f"{texts} line {number}: " + f"site {home.path.name}, " * bool(homes[1:])
            r = handed_over(home, own, prompt, hands, place * bool(number))
            if o.probe and (room := room - size([r])) < 0:  # All go, in as many asks as it takes.
                part, room = Path(f"probes-{len(asks)}"), home.bytes - size([r])
            asks[home, texts or part].append(r)
    for (home, texts), asked in asks.items():
        if size(asked) > home.bytes:
            raise No(
                f"{texts} makes an ask of {size(asked):,} bytes, and the provider takes {home.bytes:,}: ask for fewer lines at a time"
            )
    bands = Counter(
        (home, max(12, (len(r["prompt"]) - 1).bit_length()) * (len(r["prompt"]) > 1024), r["temperature"])
        for (home, _), x in asks.items()
        for r in x
    )
    if len(bands) > 1 and min(bands.values()) < 30 and not o.probe:
        print(
            "A pass takes 30 prompts of each length (up to 1K, 4K, 8K, 16K ...), temperature and site, unless replies are exact. Beside one with 30, a temperature with fewer may go unjudged up to 1K.",
            file=sys.stderr,
        )
    for (home, texts), asked in asks.items():
        name = os.urandom(8).hex()
        add(home.path / f"asked/{len(home.labels()):06}.{texts.name}.{name}", asked)
        add(home.inbox / name, sent(asked))
        print(name, flush=True)
        if homes[1:] and not o.probe:
            numbers = (x[1] for x in wanted[home] if x[0] == texts)
            print(f"{name} counts anew. It has these lines of {texts}:", *numbers, file=sys.stderr)
    for home in seen.keys() & wanted.keys():
        with open(home.path / "drawn", "a", opener=lambda *x: os.open(*x, 0o600)) as file:
            print(*seen[home], file=file)


def requests(homes, texts):
    """Each line's home, number, fields and prompt."""
    for number, text in enumerate(
        (texts.read_bytes() if texts == o.texts else handed(o.texts, texts.name))
        .decode("utf-8-sig")
        .removesuffix("\n")
        .split("\n"),
        1,
    ):
        try:
            own = {"temperature": o.temperature, **({} if o.limit is None else {"limit": o.limit})} | (
                loads(text) if re.match(r'\s*{\s*"', text) else {"text": text.removesuffix("\r")}
            )
            typed = all(type(x) is TYPES.get(key) and (type(x) is not str or x.encode()) for key, x in own.items())
        except (ValueError, RecursionError):
            typed = False
        if (
            not typed
            or own["temperature"] not in (0, 1)
            or own.get("limit", 1) < 1
            or not own.get("text")
            or own.get("raw")
            and "system" in own
            or not re.fullmatch(r"(\w+:\d+)?", own.get("after", ""), re.A)
        ):
            raise No(f"{texts} line {number} is malformed")
        if file := own.pop("file", None):
            if not (found := o.files and "/." not in "/" + file and handed(o.files, file)):
                raise No(f"{texts} line {number} names a file that is hidden, or isn't below the folder of --files")
            print("Sends", ascii(file), file=sys.stderr)
            own["text"] = f"{found.decode().strip()}\n\n{own['text']}"
        if after := own.pop("after", None):
            name, at = after.split(":")
            after = next((x for x in homes if x.checked(name)[0]), homes[0])
            earlier = dict(enumerate(after.checked(name)[0] or (), 1)).get(int(at), {})
            strict = o.exact or earlier.get("exact") or backer(after.pins) == "nobody"
            if earlier.get("state") != "yes" or earlier.get("word") not in ("exact", *["consistent", "too short to tell"] * (not strict)):
                raise No(f"{texts} line {number} continues a reply that hasn't passed" + ", or isn't exact" * bool(strict))
            own = {key: earlier[key] for key in earlier.keys() & {"booked"}} | own
            own["before"] = earlier["prompt"] + earlier["reply"]
        own.get("booked") or own.pop("booked", None)
        home, prompt = routed(homes, own)
        if after and backer(home.pins) == "nobody" and earlier["word"] != "exact":
            raise No(f"{texts} line {number} continues a reply that isn't exact, at site {home.path.name}")
        if after and after.form != home.form:
            raise No(f"{texts} line {number} goes to site {home.path.name}, which has other tokens than its start")
        if after and len({(handed(x.path, "door") or b"").partition(b" ")[2].strip() for x in (after, home)}) > 1:
            raise No(f"{texts} line {number} would take its talk to site {home.path.name}, at another door")
        yield home, number, own, prompt


def routed(homes, own):
    """The first home whose verifier key has place for prompt and limit, or behind which the prompt is too short, and the prompt."""
    found = {}
    of = lambda home: found.get(home.form) or found.setdefault(home.form, home.chat.of(own))
    for home, longer in pairwise(homes):
        prompt, some = of(home), home.rooms or [home.chat]
        limit = own.get("limit", rooms.usual(some, prompt, edge(home)))
        if len(prompt) + limit <= some[-1].most or len(of(longer)) <= rooms.floor(home.chat.most):
            return home, prompt
    return homes[-1], of(homes[-1])


def handed_over(home, own, prompt, hands, place):
    if why := home.chat.refuses(prompt):
        raise No(place + why)
    own = {"limit": rooms.usual(home.rooms, prompt, edge(home))} | own
    if home.rooms and not (room := rooms.book(home.rooms, prompt, own["limit"])):
        raise No(f"{place}no length key holds its {len(prompt):,} tokens")
    if home.rooms and room.name in home.shut:
        raise No(
            f"{place}its {len(prompt):,} tokens and limit book the length key {room.name}, which the provider hasn't opened. Ask the provider to open it, or send a short request to a site with short ones."
        )
    if home.rooms and place:
        print(
            f"{place}{len(prompt):,} tokens, limit {min(own['limit'], room.most - len(prompt)):,}, length key {room.name}"
            + " or a smaller one" * lower(home, own, room)
            + ", which weighs faint tokens roughly or not at all"
            * (room.most > 8193 and any(x in rules_of(home) for x in (" joined ", " dealt ")))
            + ", and old tokens may count for nothing" * (room.most > 8193 and " dealt " in rules_of(home))
            + "; there only an exact reply passes, and another keeps its group from passing"
            * (room.most > edge(home) + 1),
            file=sys.stderr,
        )
    if not (hand := next(hands, None)):
        raise No("the hands are used up")
    return own | {
        "temperature": 256 * own["temperature"],
        "limit": max(1, min(own["limit"], (room if home.rooms else home.chat).most - len(prompt))),
        "hand": hand,
        "mine": os.urandom(32).hex(),
        "prompt": prompt,
        "band": band(own["text"]),
        "sent": int(time.time()),
        "exact": o.exact,
    }


def main(words, door=None):
    """Why it is refused, or nothing."""
    global o
    parser = argparse.ArgumentParser(usage=__doc__, allow_abbrev=False)
    parser.add_argument("home", type=Path)
    for name in "texts", "inbox", "--probe", "--remake", "--earlier", "--files":
        parser.add_argument(name, type=Path, nargs="?")
    parser.add_argument("--open", nargs="+")
    parser.add_argument("--hands", type=Path, nargs="+", default=[])
    parser.add_argument("--temperature", type=int, default=1)
    parser.add_argument("--exact", action="store_true")
    parser.add_argument("--no-lean", action="store_true")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--bytes", type=int)
    parser.add_argument("--shut")
    parser.add_argument("--vouched")
    o = parser.parse_args(words)
    homes = cache(lambda: [*map(Home, sites(begun(o.home, new=False)))])
    try:
        if o.open:
            o.inbox or o.probe or fence(o.home.absolute().parent, private(STATE), shared=())
            open_home(o.home, *o.open, earlier=o.earlier, vouched=o.vouched, lean=not o.no_lean)
        elif o.vouched is not None:
            o.inbox or o.probe or o.remake or fence(begun(o.home, new=False), shared=())
            if o.vouched != "nobody" and len({(x.pins.get("weights") or x.pins["root"], rooms.variant(x.path / "kit")) for x in homes()}) > 1:
                raise No("these sites have other weights or functions, so give --vouched to each site: run/ask.py HOME/K --vouched WHO")
            [vouch(home.path, o.vouched) or home.pins.update(vouched=o.vouched) for home in homes()]
        if o.remake:
            o.inbox or o.probe or fence(begun(o.home, new=False), shared=())
            [remake(home, o.remake) for home in homes()]
        if o.inbox or o.probe:
            o.inbox = o.inbox or o.probe
            if homes()[1:] and (o.hands or not door):
                raise No("this home gets its hands and asks by run/call.py")
            ask(homes(), door)
            [os.close(home.lock) for home in homes()]
    except (No, ValueError, OSError, KeyError, TypeError, RecursionError) as why:
        return f"refused: {why}"


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
