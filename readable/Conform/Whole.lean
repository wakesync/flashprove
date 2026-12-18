-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The comparison of a key's description with the text: the programs go to a prover of jobs, all else is compared here. -/
import Protocol.Key
import KL.ConformAlike
import KL.FinalSystem
import KL.TapeCheck
namespace Readable.Conform
open KL KL.Klv
deriving instance DecidableEq for Readable.Step, Tie

structure Side where
  steps : List Step
  tosses : List Toss
  checks : List Claim
  brought : List ℕ
  origin : ℕ → Origin
def Side.text (P : Program) (brought : List ℕ) (origin : ℕ → Origin) : Side := ⟨P.run, P.tosses, P.checks, brought, origin⟩
def stepsIn : Ops → (rules : List ℕ) → List Step
  | .draw _ _ _ o, r => .draw :: stepsIn o r
  | .send i s o, r => .send i s :: stepsIn o r
  | .commit i n m o, r => .commit i n m (r.headD 0) :: stepsIn o r.tail
  | .query i f M a b c o, r => .query i f M a b c :: stepsIn o r
  | .define i v t o, r => .define i v t :: stepsIn o r
  | .ghost i g o, r => .ghost i g :: stepsIn o r
  | _, _ => []
def tossesIn : Ops → (works : List ℕ) → List Toss
  | .draw _ counts made o, w => ⟨w.headD 0, (counts.map (·, .own)).toArray, made.toArray, #[]⟩ :: tossesIn o w.tail
  | .send _ _ o, w | .commit _ _ _ o, w | .query _ _ _ _ _ _ o, w | .define _ _ _ o, w | .ghost _ _ o, w => tossesIn o w
  | _, _ => []
def originIn (made : List (ℕ × ℕ × Made)) (lists : List (ℕ × Bool × Array ℕ)) (part : KL.Part) (data : Data) (i : ℕ) : Origin :=
  (part.data.lookup i).elim .zero fun shape => (made.lookup i).elim
    ((lists.lookup i).elim ((data.lookup i).elim .zero (.listed shape)) (.placed shape ·.1)) fun q => .drawn q.1 q.2
def Side.described (A : Ahead) (rules brought : List ℕ) (origin : ℕ → Origin) : Side :=
  ⟨stepsIn A.ops rules, tossesIn A.ops A.works, A.checks, brought, origin⟩

/-! ## Under a key: the index's definitions, its answers as a message, and a query for its columns -/
def indexPart : List Step → List Step
  | .define id ps body :: l => .define id ps body :: if id = 2 ^ 24 + 3 then [] else indexPart l
  | _ => []
def sizes (l : List Step) : ℕ × ℕ × ℕ := match (indexPart l).reverse with
  | _ :: .define _ [i, r] _ :: .define _ [k, _] _ :: _ => (i.top + 1, k.top + 1, r.top + 1)
  | _ => 0
def opening : Step → Step
  | .define id [a, r] [⟨c, [i], (.leaf choice, x) :: fs⟩] =>
    if id = 2 ^ 24 + 4 then .query id (2 ^ 24 + 2) choice a.top i.top r.top
    else .define id [a, r] [⟨c, [i], (.leaf choice, x) :: fs⟩]
  | step => step
def Side.under (s : Side) (keyed : Bool) : Side := if keyed then let first := indexPart s.steps
  { s with steps := first ++ .send (2 ^ 24 + 3) [1, (sizes s.steps).2.2 - 1] :: (s.steps.drop first.length).map opening } else s
def Side.index (s : Side) : Side := { s with steps := indexPart s.steps, tosses := [], checks := [], brought := [] }

def Side.sane (s : Side) : Bool :=
  s.steps.countP (· matches .draw) = s.tosses.length ∧ s.steps.all fun | .ghost _ g => g.plain | _ => true
def Side.rules (s : Side) : List ℕ := s.steps.filterMap fun | .commit _ _ _ rule => some rule | _ => none
def Side.written (s : Side) : List ℕ := s.tosses.flatMap (·.made.toList.map (·.1)) ++
  s.steps.filterMap fun | .send i _ | .query i .. | .define i .. | .ghost i _ => some i | _ => none
def _root_.Readable.Origin.print : Origin → UInt64
  | .listed s (.dense l) => hash (s, l) | .listed s (.pick l) => hash (s, l) | .listed s (.digit _ a b) => hash (s, a, b)
  | .drawn run kind => hash (run, kind.shape) | .placed s back => hash (s, back) | .zero => 0 | .secret => 1
/-- The compiler sets the fixed arrays. The layout's arrays count only if there is a layout. -/
def job (l r : Side) (fixed : List ℕ) (laid : Bool) (oracles equal : List (ℕ × ℕ)) (facts : List Claim) : Job :=
  let a := split l.brought l.checks; let b := split r.brought r.checks
  { left := opsFrom [] l.steps l.tosses 0, right := opsFrom [] r.steps r.tosses 0, oracles, equal, facts
    given i j := if i ∈ fixed ∨ j ∈ fixed then i = j else l.origin i = r.origin j ∧ (laid ∨ !(l.origin i matches .placed ..))
    print right i := if i ∈ fixed then hash i else ((if right then r else l).origin i).print
    checks := (a.1, b.1), own := l.brought.zip r.brought, reads := (a.2, b.2) }
def fit (l r : Side) : Bool := (l.sane ∧ r.sane) ∧ (l.tosses.map (·.work) = r.tosses.map (·.work) ∧ l.rules = r.rules ∧
    ∀ t ∈ l.tosses, ∀ a ∈ t.made.toList, !a.2.2 matches .matrix ..) ∧
  l.brought.length = r.brought.length ∧ l.brought.Nodup ∧ r.brought.Nodup

/-! ## The circuit -/
def fileIn (origin : ℕ → Origin) (d : ℕ) : Option Tape.Filed := match origin d with
  | .listed [rows, top] (.digit a low width) => if top + 1 = 2 ^ width then some ⟨a, low, width, rows⟩ else none
  | _ => none
def apart (a b : List ℕ) : Bool := let set := Std.HashSet.ofList a; b.all (!set.contains ·)
/-- A law that speaks of this circuit, whose wires have no cycle: the arrays to compare, and the claims on which it rests. -/
def lawFor (l : Side) (fixed : List ℕ) (c : Circuit) (file : ByteArray) : Law → Option (List (ℕ × ℕ) × List Claim)
  | ⟨⟨[], []⟩, ⟨[], [.follows src [] needs gives]⟩⟩ => (Tape.aim needs gives).bind fun (g, out, i) =>
    let facts := needs.take (needs.length - 4); let data := src.map (·.1)
    if (g.find (fileIn l.origin)).any (fun t => @decide (t.a = file) (ByteArray.decEq ..) && Tape.ranked t (Tape.ranks t)) ∧
      [g.k.top + 1, g.H, g.r16.top + 1, g.r2.top + 1, g.r1.top + 1, g.rx.top + 1, i.top + 1, g.xs.length] =
        [c.cards, c.cells, c.sixteens, c.twos, c.ones, c.fed, c.handed, c.inputs.length] ∧
      (data = src.map (·.2) ∧ g.D ⊆ data ∧ apart data (g.W :: fixed ++ l.written)) ∧
      (g.W ≠ out ∧ g.k ≠ i) ∧ ∀ x ∈ facts, x.pending = [] ∧ g.W ∉ ids x.terms
    then some ((out, c.outputs) :: g.xs.zip c.inputs, facts) else none
  | _ => none
/-- Untrusted: the law's definitions of arrays that the verifier doesn't see, and the secret array on which they rest. -/
def veiled (l : Side) (fixed : List ℕ) (L : Law) : List Step × Option ℕ :=
  let seen := Std.HashSet.ofList (fixed ++ l.written)
  let more := (L.gives.debts.flatMap fun | .follows _ [] needs _ => needs.filterMap Tape.unequal | _ => []).filter (!seen.contains ·.1)
  let seen := seen.insertMany (more.map (·.1))
  (more.map fun q => .define q.1 q.2.1 q.2.2, (more.flatMap (ids ·.2.2)).find? fun i => !seen.contains i && l.origin i = .zero)
def Side.veil (s : Side) (more : List Step) (secret : Option ℕ) : Side :=
  ⟨s.steps ++ more, s.tosses, [], [], fun i => if secret = some i then .secret else if s.origin i = .secret then .zero else s.origin i⟩

def tell (what : String) (b : Bool) : Bool := dbgTrace s!"{what}: {if b then "yes" else "no"}" fun _ => b
theorem tell_eq (what b) : tell what b = b := rfl
/-- Whether circuits are compared too. -/
class Circuits where compared : Bool
instance : Circuits := ⟨true⟩
variable [mode : Circuits] (done : Job → Bool) (files : ℕ → ByteArray)
/-- One program. Under a key it has an index and a circuit. -/
def program (l r : Side) (keyed : Bool) (fixed : List ℕ) (oracles equal : List (ℕ × ℕ)) (laws : List Law)
    (circuit : Option Circuit) : Bool :=
  let compare (l r : Side) (equal facts) := let l := l.under keyed; let r := r.under keyed
    tell "work and trees" (fit l r) && done (job l r fixed true (oracles ++ if keyed then [(indexWord, indexWord)] else []) equal facts)
  tell "verifier" (compare l r equal []) && (!keyed ||
    tell "index" (sizes l.steps = sizes r.steps && done (job l.index r.index [0] false [] [(indexRows, indexRows)] [])) &&
    (!mode.compared || circuit.any fun c => (laws.filter Even.taped).any fun L => let v := veiled l fixed L; let l := l.veil v.1 v.2
      (lawFor (l.under true) (v.2.toList ++ fixed) c (files c.file) L).any fun q =>
        (∀ i ∈ fixed, v.2 ≠ some i ∧ c.words ≠ some i) && tell "law of the circuit" (compare l (r.veil [] c.words) q.1 q.2)))
def single {α : Type} [DecidableEq α] (t : Tries α) : Bool := t.2.all (· = t.1)
def sized (H : Half) (spare : ℕ) (C : Committed) : Bool :=
  [H.rows - spare, spare, H.code.len - H.tail, H.tail, H.code.skip, H.code.n, (H.longer.getD H.code).n] =
    [C.rows, C.spare, C.columns, C.tails, C.skipped, C.symbols, C.copySymbols] ∧
  (H.part.near.filter (·.2.exact)).isSome = C.commit.index.isSome
variable (T : Papers) (K : Key)
/-- A commit proof or a link, given the kernel's run of its first attempt. -/
def once (guard linking : Bool) (A : Ahead) : Bool :=
  let H := bif guard then T.guard else T.model; let C := bif guard then K.safeguard else K.weights
  let P := if linking then C.link else C.commit; let t := H.tries linking; let indexed := C.commit.index.isSome
  (single t && C.link.data.isEmpty && C.link.drawn.isEmpty) && program done files (.described A [] [] (originIn (bif guard then T.index.made else []) [] H.part H.data))
    (.text P [] (C.commit.origin files)) (indexed && !linking) ([0, 2, 3] ++ if indexed then [indexZ] else []) [(1, 1)]
    [(t.1.z, P.result.1), (t.1.ans, P.result.2)] H.part.laws P.circuit
def batch (A : Ahead) : Bool :=
  let side second := Side.described A (cardsAt T.cards second) (mask :: T.own) (originIn T.index.made T.lists T.part T.data)
  single T.moves && (side true).steps = (side false).steps &&
  program done files (side false) (.text K.batch K.batch.brought (K.batch.origin files)) true [0, 2, 3, 9, 10, indexZ]
    [(1, 1), (8, 8)] [] T.part.laws K.batch.circuit
def sameKind : Made → Bool
  | .matrix n .. => ∀ e ∈ [n, n % 2 ^ 24], T.kinds.lookup e = K.kinds.lookup e
  | _ => true
def numbers : Bool := (sized T.model 0 K.weights ∧ sized T.guard T.index.spare K.safeguard) ∧
  ([T.slots, if T.lists.isEmpty ∨ T.spans = 0 then 1 else T.spans, T.verdicts, T.scores, T.hottest] =
    [K.slots, K.spans, K.verdicts, K.scores, K.hottest] ∧
    (T.spans = 0 ↔ K.terms.prompted.isSome) ∧ (T.spans = 0 → T.lists ≠ [])) ∧
  T.terms = K.terms ∧ (T.index.labels = K.strings ∧ ∀ q ∈ T.index.made, sameKind T K q.2.2) ∧
  (let least := if T.spans = 0 then [] else T.lists.map (·.2.2); least ⊆ K.batch.earliest ∧ K.batch.earliest ⊆ least) ∧
  T.maskShape = tops K.batch.mask ∧ T.own.idxOf T.told = (K.batch.own.map (·.id)).idxOf K.batch.told
/-- **One key.** -/
def whole (done : (program : ℕ) → Job → Bool) : Bool :=
  [K.batch, K.weights.commit, K.safeguard.commit].all (·.oneFile) && tell "numbers" (numbers T K) &&
  (T.pair.ahead false).toOption.any (tell "batch" <| batch (done 0) files T K ·) &&
  ([false, true].all fun guard => [false, true].all fun linking =>
    ((T.pair.side guard).aheadTie linking false).toOption.any
      (tell s!"safeguard {guard}, link {linking}" <| once (done (1 + 2 * guard.toNat + linking.toNat)) files T K guard linking ·))
end Readable.Conform
