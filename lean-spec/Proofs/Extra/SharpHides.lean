-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Without
import Proofs.Extra.SharpBacks
import Proofs.Goals.ExtraSharper

/-! Services hide, at the general error. -/

set_option maxRecDepth 20000
set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical Proofs.Conditions
namespace Proofs.Core.Hand
open Statements Proofs.Front Proofs.Core.At Proofs.Core.Shared Proofs.Blind.Kernel

def handAt (most links n m k : ℕ) : ℝ≥0∞ := setAt most links (n + k + m) k + Shared.opened n k

def general (b r n k : ℕ) : ℝ≥0∞ := generalZeroKnowledgeError b r k (n + k + 2 ^ 54) + k * (3 * n + 21 * 2 ^ 46 * k + 2 ^ 56) / 2 ^ 231

theorem handAt_mono {b b' l l' n m j k} (z : b ≤ b') (a : l ≤ l') (c : j ≤ k) : handAt b l n m j ≤ handAt b' l' n m k := by
  simp only [handAt, setAt, KL.Klv.linkBound, Shared.opened]; gcongr

theorem link_eq (b r k n : ℕ) : generalZeroKnowledgeError b r k n = KL.Klv.linkBound r k (n + 2 ^ 54 + k * (5 * 2 ^ 47 + 4)) b + 1 / 2 ^ 250 := by
  simp only [generalZeroKnowledgeError, KL.Klv.linkBound]
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  push_cast; ring

theorem handAt_le (b r n m k : ℕ) : handAt b r n (m + 2 ^ 54) k + (1 : ℕ) / 2 ^ 250 ≤ general b r (m + n) k := by
  rw [handAt, setAt, general, link_eq, Nat.cast_one, add_assoc (KL.Klv.linkBound _ _ _ b), add_right_comm]
  refine add_le_add (add_le_add (most_mono (by omega) le_rfl) le_rfl) ?_
  rw [Shared.opened, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  have a : (0 : ℝ) ≤ n := n.cast_nonneg
  have c : (0 : ℝ) ≤ m := m.cast_nonneg
  have d : (0 : ℝ) ≤ k := k.cast_nonneg
  push_cast
  linarith [mul_nonneg a d, mul_nonneg c d, mul_nonneg d d]

theorem general_copy : general (2 ^ 48) 0 (2 ^ 64) (2 ^ 15) ≤ 1 / 2 ^ 147 := by
  simp only [general, generalZeroKnowledgeError]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num

theorem tier_le (S) : KL.Klv.tier S ≤ 2 ^ 51 := by rw [KL.Klv.tier]; split <;> norm_num

theorem elim_le {α} {o : Option α} {f : α → ℕ} {b} (k : ∀ x, f x ≤ b) : o.elim b f ≤ b := by cases o; exacts [le_rfl, k _]

theorem queries_le [KL.Final.Intake] (d) : countQueries d ≤ 2 ^ 51 := elim_le fun _ => tier_le _

theorem le_elim {α} {x : α} {p : Prop} [Decidable p] {f : α → ℕ} {a b} (u : a ≤ b) (k : p → a ≤ f x) : a ≤ ((some x).filter fun _ => p).elim b f := by
  by_cases e : p <;> simp [Option.filter, e, u, k]

theorem most_le [KL.Final.Intake] {files V} (is : Is files V) : Prover.most V ≤ countQueries files := by
  rw [countQueries, parsed_eq is]
  refine le_elim (by unfold Prover.most; split <;> norm_num) fun one => (Prover.most_of_one (is.1.trans one)).trans_le ?_
  have e : Fin.ofNat (V.last + 1) (0 : Fin (files.last + 1)).1 = 0 := Fin.ext (Nat.zero_mod _)
  exact (congrArg (fun i => KL.Klv.tier (V.variant i).toPublicFiles.schedules.pair) e.symm).le

section
variable [KL.Final.Intake] {files data A} {V : ParsedVerifierDescription} {s par} (is : Is files V) (passes : checkProverDescription files data = some A) (x : DomainSeparators) {bound : ChosenProofBound} (covered : A.Covers bound)

include is passes covered in
/-- One simulator for all provers with a state that act as specified services. -/
theorem front_hidesAt {Keys K X W Pf : Type} (F : Front (Option (V.iopWith x).BatchLayout) ProofStrings K X W Pf) : ∃ S : StatefulSimulator Keys K X Pf, ∀ {own} (all : ProverSetup V own), (∀ i, all.description i = used files data V i) →
    let H := all.provers.labelled x; ∀ Secrets State start prove Admits (secrets : Secrets → own) (index : DeterministicAlgorithm (Option Keys)) N, let Z : StatefulProver Keys K X Pf := ⟨Secrets, W, State, start, prove, Admits⟩
      (∀ z h keys k, index.evaluate h = some keys → Front.Acts (Z := Z) F (H.renewingService bound (secrets z).1) z keys (min k N) h) →
      (∀ z l y u, Admits z l y u → (F.mode y).elim ((F.batch y u).members.map (·.1) = []) ((V.iopWith x).Admitted · ((F.batch y u).members.map (·.1))) ∧
        F.Serves (fun _ => H.score (secrets z).1.1) (Option.map (V.iopWith x).maxBatchSize) (H.renewingLeak (secrets z).1) y u) →
      HidesAfter Z S 1 index N fun n m k => handAt (Prover.most V) bound.links n m (min k N) := by
  obtain ⟨D, backs⟩ := hand_serviceAt (files := V) x bound (used files data V)
  refine ⟨D.elim ⟨Unit, fun _ => pure (F.key default .empty, ()), fun _ _ => none, fun _ _ => pure (F.out (.empty, [], []), ())⟩ (F.simulator Keys), ?_⟩
  intro own all same H _ _ _ _ _ secrets index N Z acts fair n m k session keys Q short made
  have := all.faithful
  let z := secrets session.secrets
  let setup : ProverSetup V {z.1} := { all with areWitnesses := fun _ e => e ▸ all.areWitnesses _ z.2 }
  have e : H.renewingService bound z.1 = ((Own.total setup).provers.labelled x).renewingService bound z.1 := (Own.total_framed setup all.scoresToTry x).2 bound
  obtain ⟨d, ⟨⟩, near⟩ := backs (Own.total setup) z.1 (funext same) (show AllowsLinks _ (all.description 0) _ _ by rw [same]; exact renews is passes covered.1 covered.2) (n + min k N) m (min k N) Q short
  rw [← e] at near
  exact (Front.hides (Z := Z) F d near session keys le_rfl le_rfl (fun f => acts _ _ _ _ (made f)) (fair _)).mono (add_right_comm ..).le

include is passes covered in
theorem interp_hidesAt (meant : Says s par V) (test) : ∃ S, ∀ own, ∀ y ∈ (interp files V x).provers data own, ∀ N,
    HidesAfter ((interp files V x).openService s test y.1 bound own) S 1 ((interp files V x).forSpec s test).index N fun n m k => handAt (Prover.most V) bound.links n m (min k N) := by
  obtain ⟨S, zk⟩ := front_hidesAt (Keys := ((interp files V x).forSpec s test).Keys) is passes x covered (alone (V.iopWith x))
  refine ⟨S, ?_⟩
  rintro own _ ⟨all, same, rfl⟩ N
  let all' : ProverSetup V own := { all with scoresToTry := classesOf }
  have := all.faithful
  let Z := (interp files V x).openService s test (all'.provers.labelled x) bound own
  refine same% (zk all' same Z.Secrets Z.State Z.start Z.prove Z.Admits id ((interp files V x).forSpec s test).index N (fun z h keys k made => alone_acts (I := interp files V x) rfl made fun _ _ _ _ => fair_of meant)
    fun z l y u a => ⟨by obtain _ | ⟨p, shown⟩ := y; exacts [rfl, (congrArg ((V.iopWith x).Admitted p) members_fst).mpr (fair_of meant a).admitted],
      _, _, _, y, rfl, rfl, rfl, by cases y <;> rfl, rfl, by rintro p shown rfl; exact fair_of meant a⟩)

end

open Honest Proofs.Keys in
theorem either_few [KL.Final.Intake] (pp : SeparatedParameters flashProveChecker flashProveTranslator) (checked : Bool) :
    DB (pp.translated.forSpec pp.onTensors (if checked then pp.separatorsPass else pure true)).index (2 ^ 54) Any := by
  obtain ⟨V, is, -⟩ := reads pp
  refine index_few (by cases checked; exacts [trivial, labelsPass_few pp]) ?_ ?_ <;> rw [SeparatedParameters.translated, is.tools]
  exacts [string_short V, light_with V _]

theorem _root_.Proved.batchProversHideAtAnyQueries [KL.Final.Intake] : delta% Statements.Goal.batchProversHideAtAnyQueries := by
  let checked := false
  refine ⟨queries_le, ?_, general_copy⟩
  have each (pp : BatchProverParameters flashProveChecker flashProveTranslator) : ∃ S, ∃ b ≤ countQueries pp.description, ∀ own, ∀ y ∈ pp.translated.provers pp.proverDescription own, ∀ N,
      HidesAfter (pp.translated.openService pp.onTensors (if checked then pp.separatorsPass else pure true) y.1 pp.chosen own) S 1 (pp.translated.forSpec pp.onTensors (if checked then pp.separatorsPass else pure true)).index N
        fun n m k => handAt b pp.chosen.links n m (min k N) := by
    obtain ⟨V, chose, meant⟩ := reads pp.toSeparatedParameters
    rw [show pp.translated = _ from chose.interpret _]
    exact (interp_hidesAt chose.is pp.proverPasses _ pp.covered.1 meant _).imp fun _ k => ⟨_, most_le chose.is, k⟩
  choose S most few each using each
  refine ⟨fun pp => Extra.Transport.simulator Without.into Without.cut (S pp), fun ι pp Z b r N given => picked 1 (ε := handAt b r) (fun i => (either_few _ checked).bound) (fun i => ?_) fun n m k => .inr (handAt_le ..)⟩
  obtain ⟨u, v, own, y, m, e⟩ := given i
  rw [e]
  exact fun n q k session keys Q a c => (Extra.Transport.hides Without.one_reads (each (pp i) own y m N) n q k session keys Q a c).mono (add_le_add (handAt_mono ((few _).trans u) v (min_le_left ..)) le_rfl)

end Proofs.Core.Hand
