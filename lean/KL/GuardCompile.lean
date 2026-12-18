-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardCompile.lean: what the compiler keeps with a safeguard: sound replies and verdicts, also with links, and binding of both commitments. -/
import KL.GuardSound
import KL.Compile
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {round total : ℚ≥0}

/-! ## A one-time side under other names -/

namespace System
variable (S : System p) (name : ℕ) (a b c : String)
noncomputable abbrev renamed : Iop.Scheme ℕ S.Weights := { S.scheme with copy := (name, S.scheme.copy.2) }
abbrev labelled : Iop.SchemeLayout ℕ := { S.schemeLayout with label := a, linkLabel := b, sampleLabel := c }
theorem named_regular (count : ∀ linking second, ∀ e ∈ (S.credited false (S.tie linking second).moves).map up, e ≤ up round)
    (short : ∀ l ∈ [a, b, c], l.length < 2 ^ 32 ∧ ∀ letter ∈ l.toList, letter.toNat < 256) : (S.renamed name).Regular (S.labelled a b c) (up round) S.errors.model := by
  have rounds (linking string options) : (S.scheme.rounds S.schemeLayout linking string options).Regular (up round) (S.schemeLayout.credit S.errors.model linking options) 0 0 := by
    refine ⟨List.nodup_singleton _, fun found => ?_⟩
    rw [if_neg Bool.false_ne_true]
    dsimp only
    rw [S.proof_eq, S.credit_once]
    exact (verifier_costs ..).regular (S.low _ _) (count _ _)
  refine ⟨⟨show dom ≠ given by decide, fun linking string second point answer => ?_⟩, fun _ _ _ _ m => by cases m; exact fun _ _ => Cell.place.inj,
    fun linking => ⟨trivial, trivial, fun string options => ?_, ?_⟩⟩
  · show (S.scheme.proof linking string second point answer).Avoids dom
    rw [S.proof_eq]
    exact verifier_avoids _ _ _ _ _ _ _ ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩
  · cases linking
    · show (ite _ _ _ : Rounds _ _).Regular _ _ _ _
      split
      exacts [rounds false string options, trivial]
    · exact rounds true string options
  · cases linking
    exacts [List.forall_mem_cons.2 ⟨short a (by simp), List.forall_mem_singleton.2 (short c (by simp))⟩,
      List.forall_mem_cons.2 ⟨short b (by simp), List.forall_mem_singleton.2 (short c (by simp))⟩]
theorem named_cheap (yes : S.accepts) : Cheap ((S.renamed name).dress (S.labelled a b c)).salted (47 + queriesOf (S.offline · |>.moves)) := by
  refine ⟨Nat.zero_le _, fun string options _ _ _ => ?_⟩
  show Few ((ite _ _ _ : Rounds ℕ _).run _ _) _ _
  split
  exacts [S.few_rounds false string options _ _ (S.small_roots yes _ _), failR]
end System

theorem Pair.bounded_round {S : Pair} (count : S.bounded round total) : up S.sample ≤ up round ∧
    (∀ guard linking second, ∀ e ∈ (S.creditedOnce guard linking second).map up, e ≤ up round) ∧ ∀ second, ∀ e ∈ ((S.dues second).map fun q => q.2 / 2 ^ q.1).map up, e ≤ up round := by
  simp only [Pair.bounded, decide_eq_true_eq, List.forall_mem_cons, List.forall_mem_append] at count
  refine ⟨up_mono (count false false false false false).1.1, fun guard linking b => List.forall_mem_map.2 fun e m => up_mono ?_,
    fun b => List.forall_mem_map.2 fun e m => up_mono ((count b b b b b).1.2.2 e m)⟩
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := (count b b b b b).1.2
  cases guard <;> cases linking
  exacts [h1 e m, h2 e m, h3 e m, h4 e m]
theorem Pair.bounded_total {S : Pair} (count : S.bounded round total) (a a' b b' c) : let part guard linking second := up S.sample + ((S.creditedOnce guard linking second).map up).sum
    part false false a + part false true a' + (part true false b + part true true b') + (((S.dues c).map fun q => q.2 / 2 ^ q.1).map up).sum ≤ up total := by
  simp only [Pair.bounded, decide_eq_true_eq, List.sum_append] at count
  simp only [up_sum, ← up_add]
  exact up_mono (le_of_eq_of_le (by ring) (count a a' b b' c).2)
theorem Pair.work_le (S : Pair) (second j) : ((S.draws second).map (·.1)).getD j 0 ≤ 55 ∧ ∀ bits, (∀ q ∈ S.draws second, q.1 ≤ bits) → ((S.draws second).map (·.1)).getD j 0 ≤ bits := by
  rw [List.getD_eq_getElem?_getD]
  cases e : ((S.draws second).map (·.1))[j]? with
  | none => exact ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  | some w =>
    obtain ⟨q, m, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
    exact ⟨tosses_work _ _ _ q m, fun _ h => h q m⟩

namespace Guarded
variable (S : Guarded p) (T : ServiceTypes) (proof : T.Package → ProofFiles) (mode : S.Mode)
noncomputable abbrev laidAt := Iop.FamilyLayout.at (T := S.kinds T proof) S.bitChecked S.laid mode
theorem labels_short : ∀ l ∈ ["safeguard", "link2", "sample2"], l.length < 2 ^ 32 ∧ ∀ letter ∈ l.toList, letter.toNat < 256 := by
  have short : ∀ l ∈ ["safeguard", "link2", "sample2"], l.length < 10 := by decide
  exact fun l m => ⟨(short l m).trans (by norm_num), by revert l; simp⟩
theorem credits (linking options) : S.model.schemeLayout.credit S.chances.model linking options = (S.creditedOnce false linking (Iop.isSecond options)).map up ∧
    S.guardLayout.credit S.chances.safeguard linking options = (S.creditedOnce true linking (Iop.isSecond options)).map up ∧
    (S.batchLayout (Iop.isSecond options)).credit (S.chances.online options) = ((S.dues (Iop.isSecond options)).map fun q => q.2 / 2 ^ q.1).map up :=
  ⟨credit_plain _, credit_plain _, by unfold batchLayout; rw [← Pair.dues_works]; exact credit_plain _⟩
theorem regularLinks (count : S.bounded round total) : (S.iop T proof mode).RegularLinks (S.laidAt T proof mode) S.chances (up total) where
  labels := show ["link", "batch", "weights", "sample", "safeguard", "sample2", "link2"].Nodup by decide
  sum a a' b b' c := by
    refine le_of_eq_of_le ?_ (Pair.bounded_total count (Iop.isSecond a) (Iop.isSecond a') (Iop.isSecond b) (Iop.isSecond b') (Iop.isSecond c))
    dsimp only
    rw [← (S.credits _ a).1, ← (S.credits _ a').1, ← (S.credits _ b).2.1, ← (S.credits _ b').2.1, ← (S.credits false c).2.2]
    rfl
theorem regular (count : S.bounded round total) : (S.iop T proof mode).Regular (S.laidAt T proof mode) S.chances ⟨up round, up total, 0⟩ where
  pieces := ⟨rfl, .nil, nofun⟩
  model := S.model.named_regular given _ _ _ ((Pair.bounded_round count).2.1 false) fun l m => labels_small l (by revert l; decide)
  safeguard := by rintro _ ⟨⟩; exact S.safe.named_regular guardWord _ _ _ ((Pair.bounded_round count).2.1 true) labels_short
  online options := ⟨fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj, fun _ _ _ =>
    (verifier_costs ..).regular' (fun j => (S.work_le _ j).1.trans (by omega)) (verifier_wide ..) ((S.credits false options).2.2 ▸ (Pair.bounded_round count).2.2 _)⟩
  string := le_rfl
  sample := (Pair.bounded_round count).1
  total a b c := le_trans (add_le_add_left (add_le_add le_self_add le_self_add) _) ((S.regularLinks T proof mode count).sum a a b b c)
  masks := ⟨16 * volume S.maskShape, 0, fun _ => ⟨_, List.mem_cons_self, fun _ _ _ _ => Iop.Proof.enforces_all (Name := ℕ) (fun _ => rfl) _ _ _⟩⟩
  words := ⟨fun _ => True, ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, fun _ outcome slot masks _ prompt output h => ⟨trivial, by
    have h : S.client mode outcome slot masks prompt output = true := h
    simp only [client, System.wellFormed, decide_eq_true_eq] at h
    exact h.1.2.2⟩⟩
  label := labels_small "batch" (by decide)
  labels := show ["batch", "weights", "sample", "safeguard", "sample2"].Nodup by decide

noncomputable abbrev withBoth := Iop.Family.linked (T := S.kinds T proof) S.bitChecked S.laid mode
theorem cheapLinks (yes : S.passes) : (S.withBoth T proof mode).toProtocol.CheapLinks (S.withBoth T proof mode).links
    (47 + queriesOf (S.link · |>.moves) + queriesOf (S.guard.link · |>.moves)) := by
  refine ⟨⟨Nat.zero_le _, fun string options _ _ _ => few_le (S.model.few_rounds true string options _ _ (S.model.small_roots (sides yes).1 _ _)) (Nat.le_add_right _ _)⟩, ?_⟩
  rintro _ ⟨⟩
  exact ⟨Nat.zero_le _, fun string options _ _ _ => few_le (S.safe.few_rounds true string options _ _ (S.safe.small_roots (sides yes).2 _ _))
    (Nat.add_le_add_right (Nat.le_add_right _ _) _)⟩
theorem le_asks : 2 * (158 + queriesOf (S.offline · |>.moves) + queriesOf (S.guard.offline · |>.moves) + queriesOf S.online) +
    2 * (47 + queriesOf (S.link · |>.moves) + queriesOf (S.guard.link · |>.moves)) + 12 ≤ S.asks :=
  le_trans (by dsimp only; omega) (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))

/-! ## The statements -/

variable {Secrets : Type} {Tape : S.Mode → Type} (provers : Iop.Provers (T := S.kinds T proof) S.bitChecked Secrets Tape) (draws : Iop.Draws (S.kinds T proof) Tape)
  (nextToken : S.Mode → S.model.Weights → List Token → Option Token) (claims : ServiceClaims (S.kinds T proof))
  (other : OtherFiles (Iop.laidOut (T := S.kinds T proof) S.bitChecked S.laid provers draws) Tape) (provider : T.Provider)
  (bitChecking : BitChecking (provers.laidOut (T := S.kinds T proof) S.bitChecked S.laid draws) other)
noncomputable abbrev weightsOf := Iop.Family.extractor (T := S.kinds T proof) S.bitChecked S.laid
noncomputable abbrev safeguardOf := Iop.Family.safeguardExtractor (T := S.kinds T proof) S.bitChecked S.laid
end Guarded
end KL
