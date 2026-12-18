-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RoomsKit.lean: programs that read the one-time side alike share it, so a check errs as the worst of them. -/
import KL.IndexTwoSound
import KL.RoomsShare
import KL.ManyPicked
import KL.BareFamily
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
variable {p : ℕ} [Big p]
/-- The one-time side. -/
structure Once (W G : Type) where
  length : ℕ
  model : Iop.Scheme ℕ W
  guard : Iop.Scheme ℕ G
  pieces : List Compiler.Bytes
  (laid laid' : Iop.SchemeLayout ℕ)
abbrev typesBy (W J : Type) : ServiceTypes := { bitCheckTypes Unit Unit Unit Unit with Mode := J, Weights := W, Proof := ProofFiles, proof := id }
namespace Once
variable {W G J : Type} (O : Once W G)
abbrev family (b : J → Iop.Online ℕ ℕ) : Iop.Family J W G ℕ := { Name := ℕ, stringLength := O.length, model := O.model, safeguard := some O.guard, batch := b }
abbrev layout (l : J → Iop.OnlineLayout ProofFiles) : Iop.FamilyLayout J ℕ ProofFiles := ⟨O.pieces, O.laid, O.laid', l⟩
variable (b : Iop.Online ℕ ℕ) (l : Iop.OnlineLayout ProofFiles)
/-- The checks with this batch. -/
def sees := let M := Iop.Family.modes (T := typesBy W Unit) (O.family fun _ => b) (O.layout fun _ => l); let A := M.bitCheckLinked false
  (fun c x o (π : ProofFiles × LinkFiles) => (M.linked ()).check false c x o π, fun c x o (π : ProofFiles × LinkFiles) => A.check c x o ((), π),
    fun c (π : ProofFiles × LinkFiles) (l : List Compiler.Bytes) => (show DeterministicOracleAlgorithm (ℕ → Option (Unit × ℕ)) from A.read c ((), π) l))
def Thrifty (Q : ℕ) : Prop := let P := Iop.Family.linked (T := typesBy W Unit) (O.family fun _ => b) (O.layout fun _ => l) ()
  ∃ n l, P.toProtocol.Sized n ∧ P.toProtocol.CheapLinks P.links l ∧ 2 * n + 2 * l + 12 ≤ Q
def finds (c : Commitment) (log : QueryLog) := ((O.model.dress O.laid).salted.extractor O.model.extract c log, (O.guard.dress O.laid').salted.extractor O.guard.extract c log)
end Once
def Guarded.oneTime (S : Guarded p) : Once S.model.Weights S.Bare := ⟨S.index.counts.sum, S.model.scheme, S.indexScheme, S.index.pieces, S.model.schemeLayout, S.guardLayout⟩
theorem Guarded.swap_once (S : Guarded p) (B : Shift p) (k : (S.swap B).Shares S) (yes : S.passes) : let R := S.swap B
    R.oneTime = S.oneTime ∧ ∀ k ≠ .online, R.toPair.charge k = S.toPair.charge k ∧ R.toPair.bareCharge k = S.toPair.bareCharge k := by
  intro R
  have : R.toPair.creditedOnce = S.toPair.creditedOnce := funext₃ fun g l s => by have := congrArg (List.map fun q => q.2 / 2 ^ q.1) (k.tosses g l s).1; cases g <;> exact this
  have bare : R.toPair.bareOnce = S.toPair.bareOnce := funext₃ fun g l s => by have := congrArg (List.map (·.2)) (k.tosses g l s).1; cases g <;> exact this
  exact ⟨congrArg₂ (fun a b : _ × _ => (⟨S.index.counts.sum, a.1, b.1, S.index.pieces, a.2, b.2⟩ : Once _ _)) (k.schemes yes).1 (k.schemes yes).2,
    fun k n => by cases k <;> first | exact absurd rfl n | (simp only [Pair.charge, Pair.bareCharge, this, bare]; exact ⟨by trivial, by trivial⟩)⟩
theorem Guarded.batch_congr {S S' : Guarded p} (e : S = S') {m m'} (h : m ≍ m') :
    (S.strings.batch m : Iop.Online ℕ ℕ) = S'.strings.batch m' ∧ S.spun.batch m = S'.spun.batch m' := by cases e; cases h; exact ⟨rfl, rfl⟩

/-- With no credit for work, links included. -/
def Pair.Counted (S : Pair) (round all : ℚ≥0) : Prop := ∃ total more, S.Unworked round total ∧ (∀ a b, S.sample + (S.bareOnce false true a).sum + (S.sample + (S.bareOnce true true b).sum) ≤ more) ∧ total + more ≤ all
/-- All that soundness asks of a family, and its error. -/
structure Tight {T : ServiceTypes} {G : Type} (F : Iop.Family T.Mode T.Weights G ℕ) (Y : Iop.FamilyLayout T.Mode F.Name T.Proof) (Good : List Compiler.Bytes → Prop)
    (claim : T.Mode → T.Weights → List Token → List Token → Prop) (right : T.Mode → T.Weights → G → List Token → List Token → ℕ → Prop) (round total : ℚ≥0) (Q : ℕ) (Counted : ℚ≥0 → ℚ≥0 → Prop) where
  errors : Iop.FamilyErrors T.Mode
  charge : FileKind → ℝ≥0∞
  regular : F.Regular Y errors (up round) (up strung) charge 32
  replies : F.RoundByRound (fun m => (F.at m).replyGoal (claim m)) errors
  verdicts : F.RoundByRound (fun m => (F.at m).verdictGoal false (right m)) errors
  good : replies.Good = Good ∧ verdicts.Good = Good
  small : ∀ m, (F.batch m).slots ≤ 2 ^ 32
  sized : ∀ m, let P := F.linked Y m; ∃ n l, P.toProtocol.Sized n ∧ P.toProtocol.CheapLinks P.links l ∧ 2 * n + 2 * l + 12 ≤ Q
  bound : ∀ s c q n, 1 ≤ n → ∀ most : FileKind → ℕ, (∀ k, most k ≤ n) → chargedOnceError (up round) s charge 32 c q n most ≤ Errors.compiledForMany ⟨up round, up total, s⟩ c q n + 2 * collisionError (q + n * c)
  guarded : F.safeguard.isSome
  apart : Injective fun m => (Y.batch m).configuration
  bare : ∀ r t, Counted r t → ∃ charge, F.Regular (idleFamily Y) errors (up r) (up strung) charge 32 ∧ ∀ links, checkCharge charge links ≤ up t
theorem thrice (n : ℕ) : collisionErrorAt 32 n ≤ collisionErrorAt 1 n + 2 * collisionError n := by
  rw [← Final.collisionAsForOneProof (fields := 1) (by omega), ← one_add_mul, collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]
  gcongr; norm_cast
namespace Cast
open Guarded
variable {I J : Type} {C : Cast p I} {round total : ℚ≥0} (e : J → C.Mode)
abbrev familyBy := C.S.oneTime.family fun j => C.strings.batch (e j)
abbrev layoutBy := C.S.oneTime.layout fun j => C.spun.batch (e j)
def oddsBy : Iop.FamilyErrors J := { C.odds with online j := C.odds.online (e j) }
theorem regularBy {U proof a s c c' n} (r : Iop.Family.Regular (T := C.types U proof) C.strings C.spun C.odds a s c n) (few : n ≤ 32) (one : Injective e) (same : ∀ k ≠ .online, c k = c' k)
    (online : ∀ m o, (((C.spun.batch m).online o).credit (C.odds.online m o)).sum ≤ c' .online) : Iop.Family.Regular (T := typesBy _ J) (familyBy e) (layoutBy e) (oddsBy e) a s c' 32 where
  pieces := r.pieces
  model := r.model
  safeguard := r.safeguard
  online j := r.online (e j)
  string := r.string
  sample := same .sample nofun ▸ r.sample
  sums o := ⟨(r.sums o).1.trans_eq (same _ nofun), (r.sums o).2.1.trans_eq (same _ nofun), (r.sums o).2.2.1.trans_eq (same _ nofun), (r.sums o).2.2.2.1.trans_eq (same _ nofun), fun j => online (e j) o⟩
  seals := let ⟨f, a, k⟩ := r.seals; ⟨f, fun x => (a x).trans few, fun j => k (e j)⟩
  words j := r.words (e j)
  label j := r.label (e j)
  labels j := r.labels (e j)
  apart _ _ a b := one (r.apart _ _ a b)
variable (base : C.S.Vouched round total) (each : ∀ i, (C.room i).Vouched round total) (certs : ∀ i, (C.room i).Shares C.S)
/-- The matrices of all programs have their distance. -/
def Far (C : Cast p I) (string : List Compiler.Bytes) : Prop := ∀ i, (C.room i).Far string
def roundsBy (rare : chance (List.range C.S.index.counts.sum) (¬ C.Far ·) ≤ up strung) {goal : ∀ j, (Iop.Family.at (T := typesBy _ J) (familyBy e) j).Goal} (h : ∀ j (w : C.S.model.Weights) (s : C.S.Bare) outcome slot (entry : Sealed), (∀ prompt : List Token, prompt.tail = entry.prompt →
      (C.room (e j).1).client (e j).2 outcome slot entry.masks prompt entry.output → (C.shift (e j).1).claim (e j).2 w.1 prompt entry.output ∧
        ∀ v ∈ (C.room (e j).1).read (e j).2 outcome slot entry.verdictMasks, (C.shift (e j).1).IsRight (e j).2 w.1 s.1 prompt entry.output v) → goal j w (some s) outcome slot entry) :
    Iop.Family.RoundByRound (T := typesBy _ J) (familyBy e) goal (oddsBy e) :=
  ⟨C.Far, fun _ data word w => C.S.model.Fixes data.1 word w.1, C.S.Holds, rare, base.samples, fun string _ => base.model string, by rintro string - _ ⟨⟩; exact base.ties string,
    fun j _ far _ data data' word word' entries _ _ => Iop.Proof.enforces_mono (fun _ k w found a b => k w found a fun y => (certs _).holds base.passes (b y)) _ ((each (e j).1).batch (far _) (e j).2 _ data data' word word' entries (h j))⟩
include each certs
theorem thrifty (yes : C.S.passes) {Q} (m : C.Mode) (calls : (C.room m.1).calls ≤ Q) : C.S.oneTime.Thrifty (C.strings.batch m) (C.spun.batch m) Q := by
  obtain ⟨n, l, a, b, le⟩ := spun_sized (Spun.bareKinds C.S) id m.2 (each m.1).passes
  rw [← (C.S.swap_once _ (certs m.1) yes).1]; exact ⟨n, l, a, b, le.trans calls⟩
include base
theorem bareBy [Fintype I] [Nonempty I] {a c} (r : Iop.Family.Regular (T := typesBy _ J) (familyBy e) (layoutBy e) (oddsBy e) a (up strung) c 32) (own : Injective C.S.describe) (mode : C.S.Mode) {x t}
    (k : C.S.Counted x t ∧ ∀ i, (C.room i).Counted x t) : ∃ charge, Iop.Family.Regular (T := typesBy _ J) (familyBy e) (idleFamily (layoutBy e)) (oddsBy e) (up x) (up strung) charge 32 ∧ ∀ links, checkCharge charge links ≤ up t := by
  obtain ⟨top, -, most⟩ := Finset.exists_max_image Finset.univ (fun i => (C.room i).toPair.bareCharge .online) Finset.univ_nonempty
  obtain ⟨⟨_, _, b, -⟩, k⟩ := k; choose _ _ u l le using k
  have z := base.allBare (Spun.bareKinds C.S) id own mode b
  have same k n := congrArg up ((C.S.swap_once _ (certs top) base.passes).2 k n).2.symm
  refine ⟨(up <| (C.room top).toPair.bareCharge ·), ⟨r.pieces, z.model, z.safeguard, fun j => ?_, r.string, z.sample, fun o => ⟨(z.sums o).1.trans_eq (same _ nofun), (z.sums o).2.1.trans_eq (same _ nofun),
    (z.sums o).2.2.1.trans_eq (same _ nofun), (z.sums o).2.2.2.1.trans_eq (same _ nofun), fun j => ?_⟩, r.seals, r.words, r.label, r.labels, r.apart⟩, fun links => (Pair.bareCharge_le (u top) (l top) links).trans (up_mono (le top))⟩
  · have := (Vouched.regularBare (S := C.room (e j).1) (Spun.bareKinds C.S) id (e j).2 (each _) (u _)).online; exact this
  · have m : (idle ((C.room (e j).1).batchLayout (Iop.isSecond o))).credit ((C.room (e j).1).chances.online o) = (((C.room (e j).1).dues (Iop.isSecond o)).map (·.2)).map up := credit_idle ..
    exact ((congrArg List.sum m).trans (up_sum _)).trans_le (((C.room (e j).1).toPair.le_bareCharge _).trans (up_mono (most _ (Finset.mem_univ _))))
theorem tight [Fintype I] [Nonempty I] (rare : chance (List.range C.S.index.counts.sum) (¬ C.Far ·) ≤ up strung) (few : Fintype.card I ≤ 32) (apart : Injective fun m : C.Mode => (C.shift m.1).describe m.2) (one : Injective e) (own : Injective C.S.describe) (mode : C.S.Mode) {Q} (calls : ∀ i, (C.room i).calls ≤ Q)
    {b l} (hb : b = fun j => C.strings.batch (e j)) (hl : l = fun j => C.spun.batch (e j)) : Nonempty (Tight (T := typesBy _ J) (C.S.oneTime.family b) (C.S.oneTime.layout l) C.Far
      (fun j w => (C.room (e j).1).relation w (e j).2) (fun j w s => (C.shift (e j).1).IsRight (e j).2 w.1 s.1) round total Q fun x t => C.S.Counted x t ∧ ∀ i, (C.room i).Counted x t) := by
  subst hb hl
  obtain ⟨top, -, most⟩ := Finset.exists_max_image Finset.univ (fun i => (C.room i).toPair.charge .online) Finset.univ_nonempty
  have masks i : 16 * volume (C.room i).maskShape ∈ Finset.univ.toList.map fun i => 16 * volume (C.room i).maskShape := List.mem_map_of_mem (Finset.mem_toList.2 (Finset.mem_univ i))
  have r := regularBy e (c' := (up <| (C.room top).toPair.charge ·)) (spunRegular (Spun.bareKinds C.S) id base each apart mode masks) (by simpa using few) one
    (fun k n => congrArg up (.trans (by cases k <;> first | exact absurd rfl n | rfl) ((C.S.swap_once _ (certs top) base.passes).2 k n).1.symm))
    fun m o => ((congrArg List.sum ((C.room m.1).credits false o).2.2).trans (up_sum _)).trans_le (((C.room m.1).toPair.le_charge _).trans (up_mono (most _ (Finset.mem_univ _))))
  refine ⟨⟨_, _, r, roundsBy e base each certs rare fun j _ _ outcome slot entry h prompt a b => ?_, roundsBy e base each certs rare fun _ _ s _ _ _ h prompt _ a b v hv => ⟨s, rfl, (h prompt a b).2 v hv⟩, ⟨rfl, rfl⟩,
    fun j => (show (C.room (e j).1).slots < _ from (of_decide_eq_true (each _).passes).2.1).le, fun j => thrifty each certs base.passes (e j) (calls _), fun s c q n pos m h => ?_, rfl, apart.comp one, fun _ _ => bareBy e base each certs r own mode⟩⟩
  · have c : (C.room (e j).1).client (e j).2 outcome slot entry.masks prompt entry.output := b
    refine ⟨(h prompt a b).1, ?_⟩; clear h b; generalize (e j).2 = m at c; change (C.room (e j).1).Mode at m; revert m; generalize C.room (e j).1 = S; intro m c
    simp only [Guarded.client, System.input, decide_eq_true_eq] at c
    refine ⟨c.1, fun _ _ => ?_⟩
    cases k : S.inputs m prompt entry.output <;> simp_all [System.input]
  · refine le_trans ?_ (add_le_add_left (Pair.charged_more (each top).count.1 c q n pos h) _)
    rw [chargedOnceError, chargedOnceError, add_assoc _ (collisionErrorAt 1 _)]; exact add_le_add_right (thrice _) _
end Cast
namespace Tight
variable {T : ServiceTypes} {G : Type} {F : Iop.Family T.Mode T.Weights G ℕ} {Y Good claim right round total Q Counted} (t : Tight F Y Good claim right round total Q Counted) {variants : List Token → List (List Token)} {n : ℕ}
  (some : (F.modes Y).model.Randomness) (none' : T.Proof) {R : Type} (next sample commit prove) {goal : T.Weights → List Token → List Token → Prop} (gives : ∀ m w prompt output, claim m w prompt output → goal w prompt output)
abbrev error (round total : ℚ≥0) (s : ℝ≥0∞) (c q n : ℕ) := Errors.compiledForMany ⟨up round, up total, s⟩ c q n + 2 * collisionError (q + n * c)
include t
include some none' gives
theorem many (few : ∀ prompt, (variants prompt).length ≤ n) : SoundAdaptiveAtEachWith
    ⟨T.Weights, Unit, fun _ => (), R, T.Mode × T.Proof × LinkFiles, next, sample, commit, prove, fun c p o π => F.verifyWithLinks Y π.1 c p o π.2⟩ (F.extractor Y) goal variants (error round total (up strung) (Q + n * 35)) := by
  obtain ⟨spell, read, back⟩ := System.exists_spelling t.apart
  let naming : ModeNaming T.Mode := fun l => (read l).bind fun q => q.1.map (·, q.2)
  let spelt (l : List Token) := (read l).elim [] fun q => (variants q.2).map (spell q.1)
  have named (m l) : naming (spell m l) = m.map (·, l) := by simp only [naming, back, Option.bind_some]
  have keeps : naming.Keeps spelt n := fun l => by
    cases e : read l with
    | none => simp [spelt, e]
    | some q =>
      simp only [spelt, e, Option.elim_some, List.length_map, List.forall_mem_map, named]
      exact ⟨few _, fun _ _ => by simp only [naming, e, Option.bind_some, Option.map_map]; rfl⟩
  obtain ⟨_, regular⟩ := Iop.laidOutForAllModes t.replies t.regular
  have sound := ((Final.compilerChargesOnceWithLinks regular t.small keeps (queries := Q) (fun m _ _ _ _ => let ⟨_, _, a, b, le⟩ := t.sized m; FewAlg.queryBound (few_le (a.checkLinked b ..) le))
    (fun _ _ => none) (.done some) fun _ _ _ _ => .done (none', none, none)).any (fun _ => False) nofun).fromOne fun q m pos => t.bound _ _ q m pos _ fun _ => by simp
  refine moveBy (A := (F.modes Y).compileLinked naming _ _ _) (fun π : T.Mode × T.Proof × LinkFiles => spell (.some π.1)) (fun π : T.Mode × T.Proof × LinkFiles => π.2) (fun π l => ?_) (fun h x l o π => ?_) (fun c log l o π w found ⟨q, hq, holds⟩ => ⟨w, found, ?_⟩) sound
  · simp only [spelt, back, Option.elim_some]
  · show _ = ((F.modes Y).verifyLinked naming x (spell (.some π.1) l) o π.2).evaluate h
    rw [Modes.verifyLinked, named]; rfl
  · cases (named ..).symm.trans hq; exact gives _ _ _ _ holds
end Tight
end KL
