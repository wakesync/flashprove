-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Guard.lean: a function with a safeguard and bit checks. A second word is committed like the first and given to every batch;
a bit check is one more holder of own leaves, one of which is the verdict that it tries. -/
import KL.Ops
import KL.Cost
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat

/-- The one-time side alone. No mode will run the batch, which only has the form that the kernel's yes asks. -/
def Programs.alone (S : Programs) : Programs :=
  let b := S.once.rules.map fun _ => dom; let good : List Debt := [.good S.word 0 S.rows]
  let idle : Law := ⟨{}, ⟨[⟨[], ⟨-1, [], []⟩ :: b.map fun x => one (leaf x [])⟩], good⟩⟩
  { S with slots := 0, maskShape := [], batch := ⟨[], [], [], [idle], S.once.rules.map fun _ => {}, none, S.once.door⟩
           online := fun _ => [.choose b [], .assert 0 ⟨[zero (leaf mask [])], good⟩ true, .pay 0 (.law idle [])] }

/-- Reserved leaves of a batch: the safeguard's copy, its answers, points and value, and the safeguard. -/
abbrev guardWord := 8
abbrev guardAns := 9
abbrev guardZ := 10
abbrev guardVal := 11
abbrev guardWts := 12

/-- That the tree holds the code word itself is known to plans alone. -/
def Fact.forPlans : Fact → Bool | .implies [i] .. => i = indexErrors | _ => false

/-- The public random string by labels (name, number of pieces), the leaves made of it, their distance, facts of public data, and claims on the last rows of the second word. -/
structure Index where
  labels : List (Bytes × ℕ) := []
  made : List (ℕ × ℕ × Made) := []
  (far granted : List Fact := [])
  carried : List Claim := []
  spare : ℕ := 0
  /-- Sums on these rows that name the branch, and for each watched fact and step on a live claim its side, from 1 on. -/
  picks : List (List Term) := []
  owners : List ℕ := []
namespace Index
variable (I : Index)
def counts : List ℕ := I.labels.map (·.2)
def pieces : List Bytes := I.labels.flatMap fun q => (List.range q.2).map (q.1 ++ littleEndian 8 ·)
def sure : List Fact := (I.made.filterMap fun | (id, _, .matrix _ shape B) => some (.narrow id (shape.headD 0 + 1) B) | _ => none) ++ I.granted
/-- The public leaves that the claims read. -/
def reads : List ℕ := (I.carried.flatMap (ids ·.terms)).filter (· ≠ wts)
def here : Props := ⟨I.carried.map (.reid (reidBy [(wts, guardWts)])), []⟩
def risk (cfg : Config) (f : Fact) : Option ℚ≥0 := if f matches .dist .. | .part .. then watchErr cfg ⟨0, [], [], [], {}, [], [], [], []⟩ I.counts I.made f else none
def named : Bool := (I.labels.map (·.1)).Nodup ∧ I.counts.sum ≤ 2 ^ 60 ∧ ∀ q ∈ I.labels, q.1.length ≤ 54
/-- These add up to 1, so one of them isn't 0. -/
def choices : List Claim := if I.picks = [] then [] else (I.picks ++ [⟨1, [], []⟩ :: I.picks.flatten.map Term.neg]).map (⟨[], ·⟩)
end Index
/-- The schedule for side d alone. -/
def pathOf (d : ℕ) : List Move → List ℕ → List Move → List Move
  | [], _, acc => acc.reverse
  | m :: ms, owners, acc => let side (e : ℕ) (m : Move) := if e = d then m :: acc else acc
    match m with
    | .choose .. => acc.reverseAux (m :: ms)
    | .draw work counts made watch => pathOf d ms (owners.drop watch.length) (.draw work counts made (((watch.zip owners).filter (·.2 ∈ [0, d + 1])).map (·.1)) :: acc)
    | .live i (some _) stay => pathOf d ms owners.tail (if owners.headD 0 ∈ [0, d + 1] then m :: acc else .born 1 :: .live i none stay :: acc)
    | .assert e P keep => pathOf d ms owners (side e (.assert 0 P keep)) | .pay e r => pathOf d ms owners (side e (.pay 0 r))
    | .claim e i x => pathOf d ms owners (side e (.claim 0 i x)) | .merge e i j k => pathOf d ms owners (side e (.merge 0 i j k))
    | _ => pathOf d ms owners (m :: acc)
/-- The larger errors. -/
def worse (l t : List (ℕ × ℚ≥0)) : List (ℕ × ℚ≥0) := l.zipWith (fun a b => (a.1, max a.2 b.2)) (t.rightpad l.length 0)

/-- The programs of the model and the batch, and those of the safeguard, of which the one-time side is read. -/
structure Pair extends Programs where
  guard : Programs
  /-- The number of verdicts, and the own leaf that holds one. -/
  (verdicts told : ℕ)
  /-- Own leaves that are 0 at all clients, and at all bit checks. -/
  mute : List ℕ × List ℕ := ([], [])
  index : Index := {}

namespace Pair
variable (S : Pair)
def side (guard : Bool) : Programs := (if guard then { S.guard with modulus := S.modulus, certs := S.certs } else S.toPrograms).alone
def other : Word := ⟨guardWord, guardAns, guardZ, S.guard.rows, S.guard.codeAt true⟩
/-- Each slot has a statement for each class, and for each verdict. -/
def config : Config := { S.cfg true with unveils := S.slots * S.verdicts, mute := S.mute }
/-- If the second copy is good, its rows meet the claims. -/
def carry : Fact := .implies ([guardWord, guardAns, guardZ, guardWts] ++ S.index.reads) [] ⟨⟨[], [.good S.other 0 S.guard.rows]⟩, S.index.here⟩
def begin : State := let z := S.start true; let D := S.guard
  { z with
    fixed := [(guardWord, [(D.codeAt true).n - 1, D.rows - 1]), (guardAns, [1, D.rows - 1]), (guardZ, [1]), (guardVal, [D.code.len - 1, D.rows - 1]), (guardWts, D.shape)] ++ z.fixed
    shown := [guardAns, guardZ] ++ z.shown, oracles := [given, guardWord], live := S.index.choices
    known := z.known.add ⟨[(D.past guardVal).reid (reidBy [(wts, guardWts)])], []⟩
    sure := .isValue guardVal S.other :: z.sure, lucky := .outside guardWord guardZ D.rows (D.codeAt true) :: z.lucky ++ S.carry :: (S.index.sure ++ S.index.far).filter (!·.forPlans) }
/-- The index reads public leaves. -/
def indexed : Bool := let I := S.index
  I.named ∧ (I.made.map (·.1)).Nodup ∧ (∀ q ∈ I.made, q.2.2.fits (I.counts.getD q.2.1 0)) ∧ (∀ f ∈ I.far, (I.risk S.config f).isSome) ∧ (∀ f ∈ I.sure ++ I.far, f.ids ⊆ S.batch.book.base ∧ f.names = []) ∧
  (I.reads ⊆ S.batch.book.base ∧ I.reads ⊆ S.guard.once.book.base) ∧ I.spare < S.guard.rows ∧ ∀ c ∈ I.choices, ids c.terms ⊆ [guardWts]
/-- The safeguard's own rows. -/
def bare : List ℕ := [S.guard.code.len - S.guard.tail - 1, S.guard.rows - S.index.spare - 1]
def final (second : Bool) : State := (run S.config (S.online second) S.begin).getD S.begin
def draws (second : Bool) := tosses S.config (S.online second) S.begin
def met (z : State) : Bool := z.final S.config ∧ ∀ g ∈ z.goals, [.good S.word 0 S.rows, .good S.other 0 S.guard.rows] ⊆ g.debts ∧ ∃ R ∈ S.batch.rules, R.sub g
def path (second : Bool) (d : ℕ) : List Move := pathOf d (S.online second) S.index.owners []
def solo (d : ℕ) : State := { S.begin with live := S.index.choices.mapIdx fun j c => if j = d then c else ⟨[], [⟨1, [], []⟩]⟩, sides := [⟨{}, [{}]⟩] }
/-- If the index names the branch, each side alone gives the same verifier. -/
noncomputable def split (second : Bool) : Bool := Argues S.config (S.online second) S.begin ∧ ∀ d < S.index.choices.length, Argues S.config (S.path second d) (S.solo d) ∧ (run S.config (S.path second d) (S.solo d)).any (fun z => S.met z ∧ z.checks = (S.final second).checks) ∧
  opsOf S.config (S.path second d) (S.solo d) = opsOf S.config (S.online second) S.begin ∧ (tosses S.config (S.path second d) (S.solo d)).length = (S.draws second).length
/-- Work and error of each toss: that of all sides, or the largest of one. -/
def dues (second : Bool) : List (ℕ × ℚ≥0) := if S.index.picks = [] then S.draws second else
  ((List.range S.index.choices.length).map fun d => tosses S.config (S.path second d) (S.solo d)).foldl worse ((S.draws second).map (·.1, 0))
/-- **The kernel's yes.** -/
noncomputable def passes : Bool := (∀ b, (S.side b).accepts) ∧ S.slots < 2 ^ 32 ∧ S.begin.ids.Nodup ∧ ((∀ R ∈ S.batch.rules, R.names = []) ∧ S.indexed) ∧ ∀ b : Bool,
  (run S.config (S.online b) S.begin).any S.met ∧ S.split b
def sample : ℚ≥0 := max (errSample S.rows S.code) (errSample S.guard.rows S.guard.code)
def creditedOnce (guard linking second : Bool) := (S.side guard).credited false ((S.side guard).tie linking second).moves
/-- The count, with work credited: four samples, two one-time proofs, two links and the batch. -/
def bounded (round total : ℚ≥0) : Bool := ∀ a a' b b' c : Bool,
  let all := S.creditedOnce false false a ++ S.creditedOnce false true a' ++ S.creditedOnce true false b ++ S.creditedOnce true true b' ++ (S.dues c).map fun q => q.2 / 2 ^ q.1
  (∀ e ∈ S.sample :: all, e ≤ round) ∧ 4 * S.sample + all.sum ≤ total
noncomputable def chances : Iop.Errors :=
  ⟨0, up S.sample, (S.side false).errors.model, (S.side true).errors.model, fun options => (S.dues (Iop.isSecond options)).map (up ·.2)⟩
/-- A bound on the hash queries of a check and of the committers. -/
def asks : ℕ := S.queries + S.guard.queries
end Pair

/-- The safeguard's format and one-time data, a bit check's own leaves, and what a verdict claims. -/
structure Guarded (p : ℕ) [Big p] extends System p, Pair where
  Shaped : (List ℕ → ZMod p) → Prop
  guardData : Leaves (ZMod p)
  unveil : Mode → (slot : ℕ) → Leaves (ZMod p)
  IsRight : Mode → (weights safeguard : List ℕ → ZMod p) → (prompt output : List Token) → ℕ → Prop
  /-- The safeguard's free bytes. -/
  guardFrame : Bytes := []

namespace Guarded
variable {p : ℕ} [Big p] (S : Guarded p)
def model : System p := ⟨S.side false, S.toGround, S.prime, Empty, nofun, S.onceData, nofun, nofun, nofun, S.frame⟩
def safe : System p := ⟨S.side true, { S.toGround with Format := S.Shaped }, S.prime, Empty, nofun, S.guardData, nofun, nofun, nofun, S.guardFrame⟩
def reading (mode : S.Mode) (slot verdict : ℕ) : Leaves (ZMod p) := update (S.unveil mode slot) S.told fun _ => verdict
/-- **The first and second debts**, also of the safeguard's one-time side. A branch's rules at a client's leaves and a branch's at the bit check's force the verdict. -/
def Settled : Prop := S.OneSetting ∧ S.safe.OneSetting
def Forces : Prop := S.Forcing ∧ S.safe.Forcing ∧
  ∀ mode slot prompt output mine verdict (σ σ' : Leaves (ZMod p)), slot < S.slots → verdict < S.verdicts → S.input mode slot prompt output = some mine →
    (∀ i ∈ S.batch.book.base, σ i = S.batchData mode i) → (∀ i ∉ S.config.own, σ' i = σ i) →
    (∀ q ∈ S.batch.own, σ q.1 = mine q.1 ∧ σ' q.1 = S.reading mode slot verdict q.1) → S.Format (σ wts) → S.Shaped (σ guardWts) →
    (∃ R ∈ S.batch.rules, R.Holds S.toGround σ 0 0) → (∃ R ∈ S.batch.rules, R.Holds S.toGround σ' 0 0) → S.IsRight mode (σ wts) (σ guardWts) prompt output verdict
def Carries (data : Leaves (ZMod p)) (rows : List ℕ → ZMod p) : Prop := ∀ c ∈ S.index.carried, c.Holds (update data wts rows) 0 0
/-- What a batch takes from the index is true. -/
def Told : Prop := ∀ mode, (∀ f ∈ S.index.sure ++ S.index.far, f.Says S.toGround (S.batchData mode) 0) ∧ ∀ rows, S.Shaped rows → S.Carries (S.batchData mode) rows
/-- The check matrices have their distance, and the own leaves named mute are 0. -/
def Grounded : Prop := Certified S.toGround S.certs ∧ ((∀ i ∈ S.mute.1 ++ S.mute.2, i ∈ S.batch.own.map (·.1)) ∧ S.Told) ∧
  (∀ mode slot prompt output, ∀ mine ∈ S.input mode slot prompt output, ∀ i ∈ S.mute.1, mine i = 0) ∧ ∀ mode slot verdict, ∀ i ∈ S.mute.2, S.reading mode slot verdict i = 0

def seenBoth (mode : S.Mode) (index index' : Bytes) : Leaves (ZMod p) := fun i =>
  if i = guardAns then readLeaf [1, S.guard.rows - 1] (index'.drop 32) else if i = guardZ then readLeaf [1] index' else S.seenBatch mode index i
/-- The checks that read own leaves pass. -/
def ownPass (outcome : System.Outcome p) (mine : Leaves (ZMod p)) (masks : Bytes) : Bool := ((S.final outcome.1).checks.filter (!·.shared S.config)).all
  (·.check (withOwn S.config outcome.2.1 (update mine mask (readLeaf S.maskShape masks))) outcome.2.2)
def client (mode : S.Mode) (outcome : System.Outcome p) (slot : ℕ) (masks : Bytes) (prompt output : List Token) : Bool :=
  S.wellFormed prompt output ∧ (S.input mode slot prompt output).any (S.ownPass outcome · masks)
/-- The first verdict under which the bit checks pass. -/
def read (mode : S.Mode) (outcome : System.Outcome p) (slot : ℕ) (masks : Bytes) : Option ℕ :=
  (List.range S.verdicts).find? fun verdict => S.ownPass outcome (S.reading mode slot verdict) masks
noncomputable def proofBatch (mode : S.Mode) (second : Bool) (index index' : Bytes) : Iop.Verifier ℕ (System.Outcome p) :=
  verifier S.config S.toGround (fun σ ρ => (second, σ, ρ)) (S.online second) S.begin (S.seenBoth mode index index') 0

noncomputable def guardScheme : Iop.Scheme ℕ S.safe.Weights := { S.safe.scheme with copy := (guardWord, S.safe.scheme.copy.2) }
noncomputable def bitChecked : Iop.Family S.Mode S.model.Weights S.safe.Weights ℕ where
  Name := ℕ
  stringLength := 0
  model := S.model.scheme
  safeguard := some S.guardScheme
  batch mode :=
    { Outcome := System.Outcome p, slots := S.slots, fixed := List.tail
      online := fun _ options data data' => S.proofBatch mode (Iop.isSecond options) data.1 data'.1
      maskLength := fun _ => 16 * volume S.maskShape
      holds := fun _ outcome slot masks _ => S.client mode outcome slot masks
      verdictMaskLength := 16 * volume S.maskShape, verdict := S.read mode }
def batchLayout (second : Bool) : Iop.Layout :=
  ⟨fun i => treeOf ((cardsAt S.cards second).getD i 0), fun j => ((S.draws second).map (·.1)).getD j 0, fun _ => some .place, fun _ => false⟩
def guardLayout : Iop.SchemeLayout ℕ := { S.safe.schemeLayout with label := "safeguard", linkLabel := "link2", sampleLabel := "sample2" }
def laid : Iop.FamilyLayout S.Mode ℕ ProofFiles :=
  ⟨[], S.model.schemeLayout, S.guardLayout, fun mode => ⟨id, S.describe mode, "batch", fun _ => [], List.tail, fun options => S.batchLayout (Iop.isSecond options)⟩⟩
abbrev kinds (T : ServiceTypes) (proof : T.Package → ProofFiles) : ServiceTypes := { T with Mode := S.Mode, Weights := S.model.Weights, Proof := ProofFiles, proof }
end Guarded
end KL
