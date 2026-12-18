-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Compiler.Agree
import Proofs.Iop.Schedules

/-! The page's protocol against any kernel that passes its checks. Nothing here needs accepted
public files, so judges, searches and the equality protocol can use it. -/

noncomputable section
namespace Proofs.Iop
open Statements _root_.Check
open HashCore.F128 (p128)
open FlashProve.Iop (Layout Scheme SchemeLayout isSecond)

theorem toRounds_map {α β γ : Type} (f : α → β) (g : β → γ) (v : Verifier α) : (v.map f).toRounds g = v.toRounds (g ∘ f) := by
  induction v <;> simp only [Verifier.map, Verifier.toRounds, Function.comp_apply, *]

theorem dress_erase {α β : Type} (out : α → β) {L : Layout} (cells : L.cells = fun _ => some .place) (marked : L.marked = fun _ => false)
    (v : Verifier α) : ∀ i j k, Laid L v i j → (erase out v).dress L i j k = v.toRounds out := by
  induction v with
  | accept | reject => intros; rfl
  | message n next ih => exact fun i j k h => congrArg (FlashProve.Compiler.Rounds.message n) (funext fun x => ih x i j k (h x))
  | oracle name f next ih =>
    intro i j k h
    simp only [erase, FlashProve.Iop.Verifier.dress, Verifier.toRounds, h.1, ih _ _ k h.2]
    obtain ⟨_, _, _ | _ | _⟩ := f <;> rfl
  | toss work n next ih =>
    intro i j k h
    simp only [erase, FlashProve.Iop.Verifier.dress, Verifier.toRounds, h.1, cells, Option.elim, fun x => ih x _ _ k (h.2 x)]
  | query name places next ih =>
    intro i j k h
    simp only [erase, FlashProve.Iop.Verifier.dress, Verifier.toRounds, marked, fun x => ih x _ _ (k + 1) (h x)]

theorem verifier_ground {α : Type} (cfg) {G G' : KL.Ground p128} (e : G.gen = G'.gen) (out : _ → _ → α) (ms) :
    ∀ z σ ρ, KL.verifier cfg G out ms z σ ρ = KL.verifier cfg G' out ms z σ ρ := by
  have m : KL.make G = KL.make G' := by unfold KL.make; rw [e]
  induction ms with
  | nil => intros; rfl
  | cons _ _ ih => intros; simp only [KL.verifier, ih, m]

section once
variable {S : KL.System p128} (yes : S.accepts) (pt : S.pt = KL.Word.point) {spare : ℕ}
include yes pt

theorem sized (lt : spare = 0 ∨ spare < S.rows) : Sized S spare :=
  have k := of_decide_eq_true yes
  ⟨pt, by have := k.2.2.1; omega, k.2.1, fun b => (S.sizes yes b).1⟩

omit pt in
theorem once_runs (linking second) : (KL.run (S.cfg false) (S.tie linking second).moves (S.start false)).isSome := by
  have k := (of_decide_eq_true yes).2.2.2.2.2 second
  have some {t b} (h : S.ties t b) : (KL.run (S.cfg false) t.moves (S.start false)).isSome := Option.isSome_of_any (of_decide_eq_true h).1
  cases linking; exacts [some k.2.2.1, some k.2.2.2.1]

variable (le : spare ≤ S.rows) (c : (List ℕ → Scalar) → Prop) (arrays : List Bytes → Arrays Scalar) (frame : Bytes)
include le

/-- All steps of a one-time proof of the page, with its work and trees, are the kernel's. -/
theorem once_steps (linking second string point answer sample bound)
    (new : (S.near false).isSome → KL.readLeaf [1] (List.drop (List.length bound - 32) bound) = entriesOf 16 [1] sample) :
    let F := Before.formatOf S spare c arrays frame; let R := (F.proof linking second).schedule
    (KL.System.proofOnce { S with onceData := arrays string, bound } (S.tie linking second) point answer).dress
        (S.layoutOf false (S.tie linking second).moves) 0 0 0 =
      ((R.run R.steps 0 (F.start string point answer sample)).map (F.sample linking second)).toRounds id := by
  intro F R
  rw [toRounds_map, ← once_run S pt spare le c arrays frame linking second string point answer sample bound (once_runs yes ..) fun has => ⟨?_, new has⟩]
  · exact dress_erase _ rfl rfl _ _ _ _ (laid_schedule _ _ _ _ (fun _ => rfl) _ _ _ _ fun _ => rfl)
  · refine KL.Programs.lent_new yes (b := false) ?_
    obtain ⟨q, e⟩ := Option.isSome_iff_exists.1 has
    rw [KL.Programs.lent, e]; exact List.mem_cons_self

variable (plain : S.near false = none)
include plain

theorem once_rounds (linking second string point answer sample) : let F := Before.formatOf S spare c arrays frame
    (KL.System.proofOnce { S with onceData := arrays string } (S.tie linking second) point answer).dress
        (S.layoutOf false (S.tie linking second).moves) 0 0 0 =
      ((F.verifier linking second string point answer sample).map (F.sample linking second)).toRounds id := by
  intro F
  rw [CommitmentFormat.verifier, if_neg (by simp [F, Before.formatOf, plain])]
  exact once_steps yes pt le c arrays frame linking second string point answer sample S.bound (by simp [plain])

theorem once_avoids (linking second string point answer sample) : let F := Before.formatOf S spare c arrays frame
    ((F.verifier linking second string point answer sample).map (F.sample linking second)).Avoids 0 :=
  Verifier.avoids_of_dress (once_rounds yes pt le c arrays frame plain linking second string point answer sample)
    (KL.verifier_avoids _ _ _ _ _ _ _ ⟨List.mem_cons_self, show KL.dom ∉ [KL.given] by decide⟩)

theorem scheme_rounds {Secret} (scheme : Scheme ℕ Secret) (layout : SchemeLayout ℕ)
    (proofs : ∀ linking string second, scheme.proof linking string second =
      KL.System.proofOnce { S with onceData := arrays string } (S.tie linking second))
    (name : layout.sealName = 0) (laid : layout.proof = S.schemeLayout.proof) (linking string options) :
    scheme.rounds layout linking string options = (Before.formatOf S spare c arrays frame).encoding.rounds linking string options := by
  simp only [Scheme.rounds, Encoding.rounds, name, laid, proofs]
  refine congrArg _ (funext fun found => (once_rounds yes pt le c arrays frame plain _ _ _ _ _ []).trans ?_)
  cases linking <;> rfl

end once

theorem plain_index {S : KL.System p128} (plain : S.near false = none) (spare c arrays frame) : (Before.formatOf S spare c arrays frame).encoding.index = none := by
  show Option.map _ (Option.map _ (S.near false)) = none
  rw [plain]; rfl

theorem system_shaped {S : KL.System p128} {F : CommitmentFormat} {c arrays frame} (e : F = Before.formatOf S 0 c arrays frame) :
    F.encoding.Shaped false (S.scheme.dress S.schemeLayout).salted := by subst e; exact {}

/-- The weights' side of any accepted system without an index. -/
theorem system_matches {S : KL.System p128} (yes : S.accepts) (pt : S.pt = KL.Word.point) {F : CommitmentFormat} {c frame}
    (e : F = Before.formatOf S 0 c (fun _ => S.onceData) frame) (plain : S.near false = none) :
    F.encoding.Matches false (S.scheme.dress S.schemeLayout).salted ∧
      F.encoding.LinkMatches false ⟨S.schemeLayout.linkLabel, S.scheme.rounds S.schemeLayout true⟩ := by
  subst e
  have r := scheme_rounds yes pt (Nat.zero_le _) c (fun _ => S.onceData) frame plain S.scheme S.schemeLayout (by rintro (_ | _) _ _ <;> rfl) rfl rfl
  have a := once_avoids yes pt (Nat.zero_le _) c (fun _ => S.onceData) frame plain
  exact ⟨{ noIndex := plain_index plain .., rounds := fun s o => if_congr .rfl (r false s o) rfl, avoids := fun _ _ _ _ => a false .. }, { rounds := r true, avoids := fun _ _ _ _ => a true .. }⟩

section guarded
variable {S : KL.Guarded p128} (yes : S.passes) (pt : S.pt = KL.Word.point)
include yes

theorem spare_lt : S.index.spare < S.guard.rows := (of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.2.2.2.1

theorem online_runs (second) : KL.run S.config (S.online second) S.begin = some (S.final second) := by
  obtain ⟨z, h⟩ := Option.isSome_iff_exists.1 (Option.isSome_of_any ((of_decide_eq_true yes).2.2.2.2 second).1)
  rw [KL.Pair.final]; erw [h]; rfl

theorem safeguard_shaped {F : CommitmentFormat} {c arrays frame} (e : F = Before.formatOf S.safe S.index.spare c arrays frame) :
    F.encoding.Shaped true (S.indexScheme.dress S.guardLayout).salted := by
  subst e
  have n : S.guard.rows = S.guard.rows - S.index.spare + S.index.spare := (Nat.sub_add_cancel (spare_lt yes).le).symm
  exact {
    anchor := congrArg (fun n => (1, OracleFormat.toShape ⟨S.guard.code.n, 16 * n, .salted 1⟩)) n
    copy := congrArg (fun n => (8, OracleFormat.toShape ⟨(S.guard.codeAt true).n, 16 * n, .salted 2⟩)) n
    indexLength := congrArg (32 + 32 * ·) n, answerLength := congrArg (32 * ·) n }

include pt in
/-- The safeguard's side, without an index. -/
theorem safeguard_matches {F : CommitmentFormat} {c frame} (e : F = Before.formatOf S.safe S.index.spare c (S.feed · S.guardData) frame) (plain : S.safe.near false = none) :
    F.encoding.Matches true (S.indexScheme.dress S.guardLayout).salted ∧
      F.encoding.LinkMatches true ⟨S.guardLayout.linkLabel, S.indexScheme.rounds S.guardLayout true⟩ := by
  have shaped := safeguard_shaped yes e
  subst e
  have r := scheme_rounds (S := S.safe) (KL.Guarded.sides yes).2 pt (spare_lt yes).le c (S.feed · S.guardData) frame plain S.indexScheme S.guardLayout
    (by rintro (_ | _) s _ <;> exact funext₂ fun _ _ => verifier_ground _ (G := (S.at s).safe.toGround) (G' := S.safe.toGround) rfl ..) rfl rfl
  have a := once_avoids (S := S.safe) (KL.Guarded.sides yes).2 pt (spare_lt yes).le c (S.feed · S.guardData) frame plain
  exact ⟨{ shaped with noIndex := plain_index plain .., rounds := fun s o => if_congr .rfl (r false s o) rfl, avoids := fun _ _ _ _ => a false .. }, { rounds := r true, avoids := fun _ _ _ _ => a true .. }⟩

omit yes in
/-- The page's batch schedule and bit checks are the kernel's. `sameBatch` proves this of `parametersOf`. -/
structure SameBatch (Φ : Parameters) (S : KL.Guarded p128) : Prop where
  passes : S.passes
  pt : S.pt = KL.Word.point
  batch : ∀ second, Φ.batch second =
    Before.scheduleOf S.config S.gen (fun i => leafRuleOf ((KL.cardsAt S.cards second).getD i 0)) (S.online second) S.begin
  rows : Φ.weights.rows + Φ.weights.spareRows = S.rows
  guardRows : Φ.safeguard.rows + Φ.safeguard.spareRows = S.guard.rows
  unveilArrays : Φ.unveilArrays = S.config.own
  maskShape : Φ.maskShape = S.maskShape
  verdicts : Φ.bitsBound = S.verdicts

end guarded

/-- The kernel's outcome, from the page's. -/
def outcomeOf (second : Bool) (held : Held) : KL.System.Outcome p128 := (second, held.1, held.2)

namespace SameBatch
variable {Φ : Parameters} {S : KL.Guarded p128} (B : SameBatch Φ S) {p : Φ.BatchLayout} {mode : S.Mode}
include B

section
variable (arrays : ∀ string i, Φ.arrays p string i = if i ∈ S.batch.book.base then S.feed string (S.batchData mode) i else 0) (plain : Φ.index = none)
include arrays plain

theorem start_eq (string index index') : Φ.start p string index index' [] = ((S.at string).seenBoth mode index index', 0) := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [Parameters.start, Parameters.arraysAt, withDomain, knownArrays, Function.update_apply, points_eq, B.rows, B.guardRows, KL.Guarded.seenBoth,
    KL.System.seenBatch, KL.System.seen, plain, Option.isSome_none, Bool.false_eq_true, if_false, arrays]
  simp only [leaf_eq]
  by_cases h0 : i = 0
  · subst h0; exact within_clip fun l _ => (domain_eq _).trans (congrFun B.pt.symm _)
  by_cases h2 : i = 2; · subst h2; rfl
  by_cases h3 : i = 3; · subst h3; rfl
  by_cases h9 : i = 9; · subst h9; rfl
  by_cases h10 : i = 10; · subst h10; rfl
  simp only [if_neg h0, if_neg h2, if_neg h3, if_neg h9, if_neg h10]; rfl

theorem erase_eq (second string index index') :
    erase (outcomeOf second) (Φ.verifier p second string index index' []) = (S.at string).proofBatch mode second index index' := by
  rw [Parameters.verifier, if_neg (by simp [plain]), B.start_eq arrays plain, B.batch]
  exact run_eq S.config S.toGround _ (fun σ ρ => (second, σ, ρ)) _ _ _ 0 (by rw [online_runs B.passes]; rfl)

/-- The page's batch proof, with its work and trees, is the kernel's. -/
theorem rounds_eq (second string index index') :
    ((S.at string).proofBatch mode second index index').dress (S.batchLayout second) 0 0 0 =
      (Φ.verifier p second string index index' []).toRounds (outcomeOf second) := by
  rw [← B.erase_eq arrays plain]
  refine dress_erase _ rfl rfl _ _ _ _ ?_
  rw [Parameters.verifier, if_neg (by simp [plain]), B.batch]
  exact laid_schedule _ _ _ _ (fun _ => treeRule_leafRuleOf _) _ _ _ _ fun _ => rfl

end

theorem reads_iff (second held own mask) : Φ.Reads second held own mask ↔ S.ownPass (outcomeOf second held) own mask := by
  simp only [Parameters.Reads, B.batch]
  refine (readers_eq _ _ _ _ _ _ _ _ (online_runs B.passes second)).trans (iff_of_eq ?_)
  refine congrArg (fun σ : Arrays Scalar => (((S.final second).checks.filter (!·.shared S.config)).all (·.check σ held.2)) = true) (funext fun i => ?_)
  rw [KL.withOwn, Parameters.withOwn, B.unveilArrays, B.maskShape]
  by_cases m : i = 7
  · subst m; rw [if_pos (show 7 ∈ S.config.own from List.mem_cons_self)]; exact leaf_eq ..
  · rw [if_neg m]; exact if_congr .rfl (Function.update_of_ne m ..).symm rfl

theorem readVerdict_eq {slot} (bitsRead : ∀ verdict, Φ.bitsArrays p slot verdict = S.reading mode slot verdict) (second held mask) :
    Φ.readBits p second held slot mask = S.read mode (outcomeOf second held) slot mask := by
  rw [Parameters.readBits, KL.Guarded.read, B.verdicts]
  refine congrArg (List.find? · _) (funext fun v => ?_)
  simp only [bitsRead, B.reads_iff, Bool.decide_eq_true]

theorem clientAccepts_iff (classes : S.classes = 42) {slot x y} (client : Φ.clientArrays p slot x y = S.input mode slot x y) (second held mask) :
    Φ.acceptsSlot p second held slot mask x y ↔ S.client mode (outcomeOf second held) slot mask x y := by
  rw [Parameters.acceptsSlot, KL.Guarded.client, decide_eq_true_eq, KL.System.wellFormed, decide_eq_true_eq, client, Option.any_eq_true,
    ← and_assoc, ← and_assoc (a := x ≠ [])]
  refine and_congr (and_congr ?_ .rfl) (exists_congr fun own => and_congr .rfl (B.reads_iff ..))
  cases x <;> simp [classes]

end SameBatch

/-- The page reads any prepared papers as the kernel does, under any meaning. -/
theorem sameBatch (F : KL.Final.PublicFiles) {round total R} (h : KL.Klv.prepared F.schedules true round total = some R) (model M) :
    SameBatch (parametersOf F model) (F.schedules.guarded M) :=
  have yes := (KL.Klv.prepared_safe (M := M) h).1
  ⟨yes, rfl, fun second => congrArg (·.batch second) (ReadingEq.parameters_eq F h model), rfl, Nat.sub_add_cancel (spare_lt yes).le, rfl, rfl, rfl⟩

end Proofs.Iop
