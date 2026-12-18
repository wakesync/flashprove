# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Keeps this tree's programs to their own files.

    python3 own.py FOLDER                   takes a folder as this account's own, after a move
    python3 own.py FOLDER... -- COMMAND     runs a command that can write only below these folders
    python3 own.py --scratch FOLDER         begins a test's folder, or finds it again; the path must be plain
    python3 own.py --test SCRIPT WORD...    runs a test's script behind a fence

A program that imports this writes through no link, no second name of a file and no file of another account, and changes nothing in folders that others own or all can change. It and its children leave no memory in core files.
It replaces or removes a file only in a folder that these programs began. It removes whole folders only below out/, a test's folder, or a temporary folder that it made. A test writes into no folder that is otherwise in use.
"""

import os
import sys

if __name__ == "__main__" and not sys.flags.isolated:  # No module comes from the caller's folders.
    os.execv(sys.executable, [sys.executable, "-I", *sys.argv])
import ctypes
import grp
import json
import pwd
import re
import resource
import signal
import stat
import struct
import tempfile
from contextlib import suppress
from hashlib import blake2b
from pathlib import Path

STATE = Path(os.environ.get("XDG_STATE_HOME") or Path.home() / ".local/state") / "proved-inference"
ROOT = Path(__file__).resolve().parent
os.umask(os.umask(0o77) | 0o22)  # What is built here is closed to the group.
SCRATCH = [ROOT / "out", *filter(None, [os.environ.get("JOB_FOLDER")])]
CHANGES = "os.mkdir", "os.remove", "os.rename", "os.rmdir", "os.symlink", "os.link", "shutil.rmtree"
MADE, NEW = set(), json.loads(os.environ.get("NEW_FOLDERS", "[]"))
TRUSTED, LOOKED = {0, os.geteuid(), os.stat("/").st_uid, ROOT.stat().st_uid}, set()
GIVEN = {}  # the paths that a test was given, and whether they held files
TAKE = "If you moved your own folder, own.py takes it."
WRITES = os.O_WRONLY | os.O_RDWR | os.O_TRUNC | os.O_APPEND

if sys.stderr:  # No message steers a terminal.
    sys.stderr.write = lambda x, write=sys.stderr.write: write(re.sub("[^\t\n -~\xa0-\u1fff]", "?", x.replace("\r", "\n")))


class No(Exception):
    def __str__(self):
        return re.sub("[^ -~]", "?", super().__str__())[:999]


def usage(words):
    """Ends a call that asked for help (0), or was wrong (3)."""
    print(words)
    sys.exit(0 if {"-h", "--help"} & {*sys.argv} else 3)


def planned(path):
    """The links that planners lay among their own files."""
    near = (
        path.is_symlink()
        and not path.readlink().is_absolute()
        and path.resolve().is_relative_to(path.parent.resolve().parent)
    )
    return (
        near
        and path.suffix in (".jsonl", ".class", ".thin", ".bound")
        and path.resolve().suffix == path.suffix
        and path.exists()
    )


class Lasting:
    """A stream whose reader may have left. The program still ends in order."""

    def __init__(self, stream):
        self.stream = stream

    def __getattr__(self, name):
        def quiet(*words):
            with suppress(OSError, RuntimeError):
                return own(*words)

        own = getattr(self.stream, name)
        return quiet if name in ("write", "flush") else own


def outlast():
    """Returns the signals that ask for an end. Behind nohup a lost terminal doesn't."""
    sys.stdout, sys.stderr = (x and Lasting(x) for x in (sys.stdout, sys.stderr))
    return signal.SIGINT, signal.SIGTERM, *[signal.SIGHUP] * (signal.getsignal(signal.SIGHUP) != signal.SIG_IGN)


def refuse(why):
    raise PermissionError(why)


def within(path):
    return any(Path(path).resolve().is_relative_to(os.path.realpath(x)) for x in SCRATCH)


def replaceable(path):
    """It lies in a folder that these programs began, that was empty when they were given it, or among caches."""
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
    caches = (
        STATE,
        cache / STATE.name,
        cache / "torch",
        Path.home() / ".triton",
        *([os.environ["WRITER_BUILD"], tempfile.gettempdir(), "/dev/shm"] if os.environ.get("WRITER_BUILD") else []),
    )
    return (
        path.name == ".own"
        or "__pycache__" in path.parts
        or any(map(path.is_relative_to, [*map(os.path.realpath, caches), *NEW]))
        or within(path)
        or marked(path.parent)
    )


def new(*folders):
    """Programs that this one starts count them as new too."""
    NEW[:] = [x for x in NEW if x not in SCRATCH or os.path.lexists(x)][-99:] + [*map(os.path.realpath, folders)]
    os.environ["NEW_FOLDERS"] = json.dumps(NEW)


def watch(event, words):
    if GIVEN and (event in CHANGES or event == "open" and words[2] & WRITES):
        paths = (
            Path(os.fsdecode(x)).absolute()
            for x in words[event.endswith("link") : 1 + event.endswith(("link", "name"))]
            if type(x) is not int
        )
        [
            *map(
                scratch,
                {*GIVEN}
                & {
                    at
                    for path in paths
                    if "__pycache__" not in path.parts
                    for at in (path.parent.resolve() / path.name).parents
                },
            )
        ]
    if event in CHANGES and words[-1] in (None, -1) or event == "open" and words[2] & WRITES:
        for path in (
            Path(os.fsdecode(x))
            for x in words[event.endswith("link") : 1 + event.endswith(("link", "name"))]
            if type(x) is not int
        ):
            if (folder := path.absolute().parent) not in LOOKED and (
                path.is_absolute() or event != "open" or not words[2] & os.O_NOFOLLOW
            ):  # Else it may lie below an open folder.
                sheltered(folder / "*", stop=refuse, group=False)
                LOOKED.add(folder)
    if (
        event in ("os.rename", "os.remove")
        and words[-1] in (None, -1)
        or (event == "open" and words[2] & (os.O_TRUNC | os.O_EXCL) or event == "os.truncate")
        and type(words[0]) is not int
    ):
        path, link = Path(os.fsdecode(words[event == "os.rename"])).absolute(), event != "open" and os.path.islink(
            words[event == "os.rename"]
        )
        if (
            path not in MADE
            and not link
            and path.is_file()
            and path.stat().st_size
            and not (event == "open" and words[2] & os.O_EXCL or replaceable(path.resolve()))
        ):
            sys._getframe(1).f_code.co_name == "erase" or refuse(f"{path} exists, so it stays. {TAKE}")
        len(MADE) < 10**5 or MADE.clear()
        path.exists() and event == "open" and words[2] & os.O_EXCL or MADE.add(path)
    if event == "subprocess.Popen":
        [*map(scratch, [folder for folder, used in [*GIVEN.items()] if not used and folder.is_dir()])]
    if event == "tempfile.mkdtemp":
        new(words[0]), SCRATCH.append(os.path.realpath(words[0]))
    if event == "shutil.rmtree" and not within(words[0]):
        raise PermissionError(f"{words[0]} is no scratch folder, so it stays")
    if (
        event == "open"
        and words[2] & WRITES
        and not words[2] & (os.O_EXCL | os.O_NOFOLLOW)
        and not os.path.isdir(words[0])
        or event == "os.truncate"
        or event == "os.chmod"
        and sys._getframe(1).f_code.co_name != "copystat"
    ):
        if (
            type(path := words[0]) is not int
            and not re.fullmatch(r"/dev/(\w+|(fd|pts)/\d+)", os.fsdecode(path))
            and os.path.lexists(path)
        ):
            x = os.stat(path) if planned(Path(os.fsdecode(path))) else os.lstat(path)
            if stat.S_ISLNK(x.st_mode) or x.st_uid != os.geteuid() or stat.S_ISREG(x.st_mode) and x.st_nlink > 1:
                raise PermissionError(
                    f"{os.fsdecode(path)} is a link, has a second name or is another account's, so it stays as it is"
                )


def strangers(x):
    """The mode's bits for other accounts. A group that has this account's name and no members is its own."""
    with suppress(KeyError):
        if grp.getgrgid(x.st_gid)[::3] == (pwd.getpwuid(os.geteuid()).pw_name, []):
            return x.st_mode & 0o7
    return (x.st_mode | x.st_mode >> 3) & 0o7


def sheltered(path, stop=sys.exit, group=True, there=False):
    """No other account can change it, or swap a folder or link on the way to it. The way is the kernel's."""
    at, closed, links, left = (
        Path("/"),
        None,
        40,
        [*reversed((path := Path(path).absolute()).parts)] * ("ONE_USER" not in os.environ),
    )
    while left and links and (os.path.lexists(at := at.parent if (name := left.pop()) == ".." else at / name) or there and stop(f"{path} isn't there")):
        x, link, seen = at.lstat(), at.is_symlink(), not (closed and at.is_relative_to(closed))
        if seen and (
            x.st_uid not in TRUSTED
            or not link
            and (strangers(x) if group else x.st_mode) & 2
            and not (x.st_mode & stat.S_ISVTX and left)
        ):
            stop(
                f"Other accounts can change {at}. Its owner can close it (chmod go-w). A user who has this machine alone can set ONE_USER=1."
            )
        if link:
            at, links, left = at.parent, links - 1, left + [*reversed(at.readlink().parts)]
        elif seen and x.st_uid == os.geteuid() and not strangers(x) & 1:
            closed = at
    links or stop(f"{path} goes by too many links.")
    return path


def private(folder, walk=True):
    """A folder that only this account can enter."""
    folder.parent.exists() or private(folder.parent)
    walk and sheltered(folder)
    folder.mkdir(mode=0o700, exist_ok=True)
    if (x := folder.lstat()).st_uid != os.geteuid() or x.st_mode & ~stat.S_ISGID != stat.S_IFDIR | 0o700:
        sys.exit(f"{folder} must be a folder of this account's, no link, and closed to others")
    return folder


def mark(folder):
    """It lies outside, and fits neither a copy nor a folder from someone else."""
    name = b"%s %d %s" % ((folder / ".own").read_bytes()[:16], folder.stat().st_ino, bytes(folder.resolve()))
    return f"own/{blake2b(name, digest_size=16).hexdigest()}"


def taken(folder):
    marks = (Path(x, mark(folder)) for x in (STATE, os.environ.get("EARLIER_STATE") or STATE))
    return any(x.exists() and sheltered(x).stat().st_uid == os.geteuid() for x in marks)


def take(folder):
    assert not (folder / ".own").exists() or (folder / ".own").stat().st_size == 16, "the name .own is in use"
    (folder / ".own").write_bytes(os.urandom(16))
    private(private(STATE) / "own").parent.joinpath(mark(folder)).touch()


def begun(folder, new=True, shared=False):
    """A folder that this account began here, or if wanted a new or empty one."""
    sheltered(folder)
    if new:
        folder.parent.exists() or private(folder.parent)
        folder.mkdir(mode=0o700, exist_ok=True)
        any(x.name != ".scratch" for x in folder.iterdir()) or folder.stat().st_uid != os.geteuid() or take(folder)
    if not (folder / ".own").is_file() or folder.stat().st_uid != os.geteuid() or not taken(folder):
        sys.exit(
            f"{folder} wasn't begun here by this account. Such a folder could run programs, or lose files. If you moved your own, own.py takes it."
        )
    closed = []
    for at, folders, files in os.walk(folder) if not (shared or "ONE_USER" in os.environ) else ():
        if not (seen := not at.startswith((*closed,))) or strangers(os.stat(at)) & 1 == 0:
            seen and closed.append(at if at == str(folder) else at + "/")
            seen = False
        for path in map(Path(at).joinpath, folders + files):
            with suppress(FileNotFoundError):
                x = path.lstat()
                if x.st_uid not in TRUSTED or seen and strangers(x) & 2 and not stat.S_ISLNK(x.st_mode):
                    sys.exit(f"{ascii(str(path))} is another account's, or others can change it.")
    return folder


def filled(folder):
    shut = []
    return any(
        files or any(os.path.islink(f"{at}/{x}") for x in folders) for at, folders, files in os.walk(folder, onerror=shut.append)
    ) or any(type(x) is PermissionError for x in shut)


def fresh(folder, itself=False):
    """Begins a folder that is new or empty, if wanted also below a begun one, and leaves any other as it is."""
    sheltered(folder).mkdir(parents=True, exist_ok=True)
    not itself and marked(folder.resolve()) or filled(folder) or take(folder)
    return folder


def set_aside(into, *left):
    """What a broken step left moves to a new folder. Returns the last path."""
    for path in filter(os.path.lexists, left):
        path.rename(Path(tempfile.mkdtemp(prefix="broken.", dir=into), path.name))
    return left[-1]


def marked(folder, begun=True):
    has = lambda x: x.is_file() and x.lstat().st_uid == os.geteuid()
    return [at for at in (folder, *folder.parents) if has(at / ".scratch") or begun and has(at / ".own") and taken(at)]


def scratch(folder):
    """A test's folder, in which it may replace files: a new or empty one, or one below a file .scratch."""
    folder = Path(folder).resolve()
    if not within(folder) and not marked(folder, False):
        if GIVEN.get(folder, filled(folder)):
            sys.exit(f"{folder} is in use. If tests may replace its files, lay an empty file .scratch there.")
        GIVEN.pop(folder, None)
        folder.mkdir(mode=0o700, parents=True, exist_ok=True)
        (folder / ".scratch").touch()
    GIVEN.pop(folder, None)
    (folder / ".scratch").exists() and SCRATCH.append(folder)
    return folder


def handed(folder, name, most=2**26):
    """The bytes of a plain file below a folder from someone else, or None if it isn't there. No link is followed."""
    if ".." in name.split("/"):
        raise No(f"{name} leaves its folder")
    if not os.path.isdir(folder):
        return None
    at = os.open(folder, os.O_RDONLY)
    try:
        for part in name.split("/"):
            at, old = os.open(part, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_NOCTTY, dir_fd=at), at
            os.close(old)
        if not stat.S_ISREG((about := os.fstat(at)).st_mode) or about.st_size > most:
            raise No(f"{name} is no plain file of at most {most} bytes")
        with open(at, "rb", closefd=False) as file:
            return file.read(most)
    except FileNotFoundError:
        return None
    except OSError as error:
        raise No(f"{name} is a link, and symbolic links aren't followed" if error.errno == 40 else f"{name}: {error.strerror}")
    finally:
        os.close(at)


def loads(text):
    """JSON from someone else, which all readers must read alike."""

    def once(pairs):
        if len(found := dict(pairs)) < len(pairs):
            raise ValueError("a name comes twice")
        return found

    return json.loads(text, object_pairs_hook=once, parse_constant=int)


def fence(*paths, shared=("shm", "nvidia")):
    """From now on this program and those that it starts write only there and in scratch places, and from Linux 6.12 signal no other. Returns whether Linux has the means (Landlock)."""
    call, word = ctypes.CDLL(None).syscall, ctypes.c_long
    if (version := call(444, None, word(0), word(1))) < 3:
        return print("This Linux has no Landlock, so nothing is fenced.", file=sys.stderr)
    taken = (
        os.path.lexists(usual := Path(tempfile.gettempdir(), f"proved-inference.{os.geteuid()}"))
        and usual.lstat().st_uid != os.geteuid()
    )
    os.environ["TMPDIR"] = tempfile.tempdir = tempfile.mkdtemp() if taken else str(private(usual))
    Path(tempfile.tempdir, ".scratch").touch()
    everything, devices, files = 0x7FF2, 0x840, 0x4002
    rules = call(
        444, wanted := struct.pack("3Q", everything, 0, 2)[: 24 if version > 5 else 8], word(len(wanted)), word(0)
    )
    for path in (
        *paths,
        tempfile.tempdir,
        "/dev/tty",
        *["/proc"] * ("nvidia" in shared),
        *(f"/dev/{x}" for x in os.listdir("/dev") if x.startswith(("null", "zero", "full", "pt", *shared))),
    ):
        if os.path.exists(path):
            rule = struct.pack(
                "=Qi",
                everything & ~devices if os.path.isdir(path) and path != "/proc" else files,
                at := os.open(path, os.O_PATH),
            )
            call(445, word(rules), word(1), rule, word(0))
            os.close(at)
    done = not ctypes.CDLL(None).prctl(38, *map(word, (1, 0, 0, 0))) and not call(446, word(rules), word(0))
    os.close(rules)
    return done or print("The fence failed, so nothing is fenced.", file=sys.stderr)


def as_test(words):
    """A test that is called by itself is fenced: it gets this tree's scratch places, and the folders that it names if they are new, empty or marked."""
    GIVEN.update(
        {x: filled(x) for x in {Path(word).resolve() for word in words if len(word) < 200} - {ROOT, *ROOT.parents}}
    )
    if not os.environ.get("JOB_FOLDER"):
        global STATE
        own, out = [], ROOT / "out"
        os.environ.update(JOB_FOLDER=str(out), EARLIER_STATE=str(STATE))
        for name in "XDG_STATE_HOME", "XDG_CACHE_HOME", "CUDA_CACHE_PATH", "TRITON_CACHE_DIR":
            os.environ[name] = str(out / name.lower())
        STATE = out / "xdg_state_home" / STATE.name
        for x in (Path(word).resolve() for word in words if re.fullmatch(r"[\w.+,=-]*/[\w./+,=-]*", word)):
            if not (marked(x, False) or within(x) or x.is_file() or GIVEN.get(x, True)) and x.parent.is_dir():
                scratch(x)
            own += marked(x, False)
        for folder in (own := [*own, *map(ROOT.joinpath, ("out", "build", "client/target", "verifier/target"))]):
            with suppress(OSError):
                folder.mkdir(mode=0o700, parents=True, exist_ok=True)
        (ROOT / "out/.scratch").touch()
        fence(*own)


def shut_out(folders, but):
    """From now on this program and those that it starts open, make and remove nothing below these folders, but for the others, and nothing new in a folder above."""
    call, word, above = (
        ctypes.CDLL(None).syscall,
        ctypes.c_long,
        {x for folder in folders if not folders & {*folder.parents} for x in folder.parents},
    )
    if call(444, None, word(0), word(1)) < 3:
        return print("This Linux has no Landlock, so the PRF keys aren't shut away.", file=sys.stderr)
    if Path(tempfile.gettempdir()).resolve() in above:
        os.environ["TMPDIR"] = tempfile.mkdtemp()
    files, moves = 0x4006, 0x3FF0
    rules = call(444, wanted := struct.pack("Q", files | moves), word(len(wanted)), word(0))
    but = {*but} - folders - {x for folder in folders for x in folder.parents}
    for path in *but, *({x for top in above if os.access(top, os.R_OK) for x in top.iterdir()} - above - folders):
        with suppress(OSError):
            call(
                445,
                word(rules),
                word(1),
                struct.pack(
                    "=Qi",
                    files | moves * (path.is_dir() and not path.is_symlink()),
                    at := os.open(path, os.O_PATH | os.O_NOFOLLOW),
                ),
                word(0),
            )
            os.close(at)
    if ctypes.CDLL(None).prctl(38, *map(word, (1, 0, 0, 0))) or call(446, word(rules), word(0)):
        print("The PRF keys aren't shut away.", file=sys.stderr)
    os.close(rules)


with suppress(ValueError):
    signal.signal(signal.SIGCHLD, signal.SIG_DFL)  # Where it is ignored, every child's exit code reads 0.
os.environ["PROVE_REPLACES"] = "1"  # These programs pick the provers' files themselves.
os.environ.setdefault("USE_PYTORCH_KERNEL_CACHE", "0")  # It would lie in the home.
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
with suppress(OSError):
    Path("/proc/self/coredump_filter").write_text(
        "0"
    )  # Children inherit this, and it also holds where cores go to a program.
if any(word.startswith(("functions.", "plan.")) for word in sys.orig_argv[1:4]):
    os.umask(0o77)  # Their files can show a model.
IN_CODE = {"--length-keys": "--rooms", "--prover-key": "--plan", "--safeguards": "--guard", "--index-records": "--seals"}  # the options' names in code, which calls may use too
sys.argv[1:] = (IN_CODE.get(a, a) + b + c for a, b, c in (x.partition("=") for x in sys.argv[1:]))
if "tests" in Path(sys.argv[0]).resolve().parts[len(ROOT.parts) :]:
    as_test(sys.argv[1:])
new(*(x for x in sys.argv[1:] if 0 < len(x) < 200 and x[0] != "-" and not os.path.isfile(x) and not filled(x)))
sys.addaudithook(watch)
if not __debug__:
    sys.exit("These programs need their asserts, so run Python without -O.")

if __name__ == "__main__":
    match sys.argv[1:]:
        case ["--scratch", folder] if re.fullmatch(r"[\w./-]+", os.path.realpath(folder), re.A) and folder:
            sheltered(scratch(folder)).mkdir(parents=True, exist_ok=True)
            print(os.path.realpath(folder))
        case ["--test", script, *words]:
            as_test(words)
            os.execvp("bash", ["bash", script, *words])
        case [folder] if os.path.isdir(folder):
            for at, folders, files in os.walk(folder):
                if other := [name for name in folders + files if os.lstat(Path(at, name)).st_uid != os.geteuid()]:
                    sys.exit(f"{Path(at, other[0])} is another account's")
            take(sheltered(folder))
        case words if "--" in words[:-1]:
            if not fence(*words[: (cut := words.index("--"))], shared=("shm",)):
                sys.exit("Nothing was run.")
            os.execvp(words[cut + 1], words[cut + 1 :])
        case _:
            usage(__doc__)
