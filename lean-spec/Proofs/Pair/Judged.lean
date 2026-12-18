-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Goals.JudgedSpecs
import Proofs.Pair.JudgeTold
import Proofs.Pair.Seals

open scoped Proofs.Conditions

/-! Specs with a judge. -/

noncomputable section
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.Pair.Judged
open Statements Proofs.Core Proofs.Steps Proofs.Front Proofs.Picked FlashProve
open Proofs.Extra.Judged (Params judgeWeights judgeSafeguard)
open KL.Picked (Asks broughtError)
open KL.Final.Once (tie)
open FlashProve.Compiler (endRule)

abbrev Both := Statements.JudgedParameters flashProveChecker judgeModelChecker
abbrev A (pp : Both) := Statements.flashProveArgument flashProveTranslator pp.served
abbrev B (pp : Both) := Statements.judgeArgument judgeModelTranslator pp.judge
abbrev Z (pp : Both) := Statements.judgedArgument flashProveTranslator judgeModelTranslator pp
def given (pp : Statements.PublicParameters flashProveChecker) : Given := ⟨pp, publishedSeparators pp.description⟩
def judging (pp : Both) : Params := ⟨pp.judge, judgeModelChecker.publishedSeparators pp.judge.description⟩

section
variable (pp : Both)
local notation "s" => pp.served.spec
local notation "t" => pp.judge.spec
theorem model_member {W} (k : ((s).onTensors tensorReaders).IsModel W) : Statements.specRelation.IsModel s (tensorReaders.model (s).resolvedText W) := (Tie.served_model _).1 (Tie.model_of pp.served k)
theorem constraints_member {G U H} (k : ((s).onTensors tensorReaders).AreConstraints G) (u : ((t).onTensors tensorReaders).IsModel U) (v : judgeModelRelation.AreConstraints ((t).onTensors tensorReaders) H) :
    Statements.specRelation.AreConstraints s ⟨tensorReaders.constraints (s).resolvedText G, [(tensorReaders.model (t).resolvedText U, tensorReaders.judge (t).toSpec H)]⟩ :=
  constraints_whole pp.served pp.isJudged (Tie.constraints_of pp.served k) u v
theorem long {W G r} (k : ((s).onTensors tensorReaders).Holds W G (encode (s).resolvedText (pp.split r).1)) : 2 ≤ (pp.split r).2.1.length :=
  two_le (r := (pp.split r).1) pp.served pp.item (Tie.holds_of pp.served W G _ k).2.2
theorem holds_of_parts {W G U H r} (k : ((s).onTensors tensorReaders).Holds W G (encode (s).resolvedText (pp.split r).1)) (u : ((t).onTensors tensorReaders).IsModel U) (v : judgeModelRelation.AreConstraints ((t).onTensors tensorReaders) H)
    (bit : (pp.split r).2.2 = true ↔ ((t).onTensors tensorReaders).JudgeBit U H (pp.split r).2.1)
    (bits : r.2 = KL.Eval.inOrder (s).toSpec (KL.Eval.withOuterFlag (s).toSpec ⊥ ((pp.split r).1.2 ++ [(pp.name, (pp.split r).2.2)]))) :
    Statements.specRelation.Holds s (tensorReaders.model (s).resolvedText W) ⟨tensorReaders.constraints (s).resolvedText G, [(tensorReaders.model (t).resolvedText U, tensorReaders.judge (t).toSpec H)]⟩ r := by
  have := holds_whole pp.served pp.isJudged (Tie.holds_of pp.served W G _ k) (bit := (pp.split r).2.2) ⟨u, v, bit⟩
  obtain ⟨r, l⟩ := r; replace bits : l = _ := bits
  exact (congrArg (fun l => Statements.specRelation.Holds _ _ _ ⟨r, l⟩) bits).mpr this
end

theorem within (n) : broughtError 0 (n + 4661) (n + (2 ^ 55 + 2 ^ 50)) ≤ adaptiveSoundnessError n := by
  have : n + (2 ^ 55 + 2 ^ 50) + 2 ^ 49 ≤ n + 2 ^ 56 := by omega
  rw [broughtError, adaptiveSoundnessError, KL.setupError]
  revert this; generalize n + (2 ^ 55 + 2 ^ 50) + 2 ^ 49 = a, n + 2 ^ 56 = b; intro _
  have k : (4661 : ℝ≥0∞) / 2 ^ 128 + 1 / 2 ^ 119 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125 ≤ 1 / 2 ^ 115 :=
    le_of_eq_of_le (by simp [KL.up]) ((KL.up_mono (show (4661 / 2 ^ 128 + 1 / 2 ^ 119 + 1 / 2 ^ 250 + 3 / 5 / 2 ^ 125 : ℚ≥0) ≤ 1 / 2 ^ 115 by
      rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [KL.up]))
  have l : FlashProve.Compiler.collisionErrorAt (53 + 0) a ≤ 32 * (b + 1) * (b + 2) / 2 ^ 256 := by
    rw [FlashProve.Compiler.collisionErrorAt, pow_succ' _ 256, show ((max 5 (53 + 0) + 11 : ℕ) : ℝ≥0∞) = 2 * 32 by norm_num, mul_assoc 2, ENNReal.mul_div_mul_left _ _ (by simp) (by simp), mul_assoc]
    push_cast; gcongr
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add le_rfl k) l)
  rw [Nat.cast_add, ENNReal.add_div]; push_cast; ring

theorem twice (n) : 2 * broughtError 0 (n + 4661) (n + (2 ^ 55 + 2 ^ 50)) ≤ 2 * adaptiveSoundnessError n := mul_le_mul' le_rfl (within n)
theorem once (n) : broughtError 0 (n + 4661) (n + (2 ^ 55 + 2 ^ 50)) ≤ 2 * adaptiveSoundnessError n := (within n).trans (by rw [two_mul]; exact le_self_add)
theorem wider {h l l' Q y} (k : WinsTold h l Q y) (sub : l ⊆ l') : WinsTold h l' Q y := ⟨⟨⟨sub k.1.1.1, sub k.1.1.2⟩, k.1.2⟩, k.2⟩

def join {pp} (a : (A pp).Keys) (b : (B pp).Keys) : (Z pp).Keys := (([a.1.1], [a.1.2, b.1.1, b.1.2]), fun x => (((a.2 x.1).1, (b.2 x.2).1), (a.2 x.1).2, (b.2 x.2).2))
theorem index_eq (pp) : (Z pp).index = (A pp).index >>= fun a => a.elim (pure none) fun a => (B pp).index >>= fun b => b.elim (pure none) fun b => pure (some (join a b)) :=
  bind_congr fun | none => rfl | some _ => bind_congr fun | none | some _ => rfl
theorem asks (pp) : Asks (Z pp).index.toSrc.asExperimentStep 4661 (2 ^ 55 + 2 ^ 50) := by
  have step {α β} (f : α → VerifiableInference.DeterministicOracleAlgorithm β) (a : VerifiableInference.DeterministicOracleAlgorithm α) :
      (a >>= f).asExperimentStep = a.asExperimentStep.bind fun x => (f x).asExperimentStep := by
    induction a with
    | done => rfl
    | query i n ih => exact congrArg (VerifiableInference.RandomizedOracleAlgorithm.query i) (funext ih)
  rw [index_eq, DeterministicAlgorithm.toSrc_bind, step]
  refine (Pair.index_asks (given pp.served) (made_few pp.served)).bind (l' := 177) fun a => ?_
  obtain _ | a := a; · exact (Asks.done _).mono (Nat.zero_le _) (Nat.zero_le _)
  erw [Option.elim_some]; rw [DeterministicAlgorithm.toSrc_bind, step]
  exact (JudgeTold.index_asks (judging pp) (JudgeTold.made_few pp.judge)).bind (l' := 0) (n' := 0) fun | none | some _ => Asks.done _
theorem parted {pp X} {G : (Z pp).Keys → Hash → Trace → Prop} {W : Hash → Trace → X → Prop}
    (k : ∀ a b, ∃ x : Option X, ∀ h Q, a ∈ (A pp).index.evaluate h → b ∈ (B pp).index.evaluate h → G (join a b) h Q → ∃ y ∈ x, W h Q y) (keys) :
    ∃ x : Option X, ∀ h Q, keys ∈ (Z pp).index.evaluate h → G keys h Q → ∃ y ∈ x, W h Q y := by
  have made {h keys} (m : keys ∈ (Z pp).index.evaluate h) : ∃ a ∈ (A pp).index.evaluate h, ∃ b ∈ (B pp).index.evaluate h, keys = join a b := by
    rw [index_eq, Option.mem_def, DeterministicAlgorithm.evaluate_bind] at m
    cases e : (A pp).index.evaluate h <;> rw [e] at m; · cases m
    rw [Option.elim_some, DeterministicAlgorithm.evaluate_bind] at m
    cases e' : (B pp).index.evaluate h <;> rw [e'] at m; · cases m
    exact ⟨_, rfl, _, rfl, (Option.some.inj m).symm⟩
  by_cases some : ∃ h, keys ∈ (Z pp).index.evaluate h; swap; · exact ⟨none, fun h _ m => (some ⟨h, m⟩).elim⟩
  obtain ⟨_, m⟩ := some; obtain ⟨a, -, b, -, rfl⟩ := made m
  refine (k a b).imp fun x k h Q m => ?_
  obtain ⟨a', u, b', v, e⟩ := made m
  obtain ⟨p⟩ := Pair.some_layout (given pp.served); obtain ⟨q⟩ := JudgeTold.some_layout (judging pp)
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e; obtain ⟨e₀, e₁⟩ := Prod.mk.inj e₁
  replace e₀ := (List.cons.inj e₀).1; replace e₁ := (List.cons.inj e₁).imp_right fun e => (List.cons.inj e).imp_right fun e => (List.cons.inj e).1
  obtain rfl : a = a' := Prod.ext (Prod.ext e₀ e₁.1) (funext fun p => Prod.ext (congrArg (·.1.1) (congrFun e₂ (p, q))) (congrArg (·.2.1) (congrFun e₂ (p, q))))
  obtain rfl : b = b' := Prod.ext (Prod.ext e₁.2.1 e₁.2.2) (funext fun q => Prod.ext (congrArg (·.1.2) (congrFun e₂ (p, q))) (congrArg (·.2.2) (congrFun e₂ (p, q))))
  exact k h Q u v

/-! ## Each side by itself -/
section
variable (pp : Both)
theorem served_alone (a : (A pp).Keys) (C C' : Commitment × Bytes) (u v : Option Bytes) : ∃ x : Option KL.Picked.Message, ∀ h Q, a ∈ (A pp).index.evaluate h →
    (∀ π ∈ u, ((A pp).model.verify a.1.1 C π).evaluate h = true) → (∀ π ∈ v, ((A pp).constraints.verify a.1.2 C' π).evaluate h = true) →
    ¬((u.isSome → ∃ W ∈ modelExtractor C.1 Q, (given pp.served).onTensors.IsModel W) ∧ (v.isSome → ∃ G ∈ safeguardExtractor C'.1 Q, (given pp.served).onTensors.AreConstraints G)) → ∃ y ∈ x, WinsTold h [C.1, C'.1] Q y := by
  obtain ⟨⟨x, k⟩, z⟩ := Pair.named_by (pp := given pp.served) a
  refine (sends_alone ((given pp.served).under x) k.1.1 k.1.2 C.1 C'.1 (u.map (C.2, ·)) (v.map (C'.2, ·))).imp fun _ send h Q made yes yes' no => ?_
  obtain ⟨x, k, e, rfl, ku, kv, -⟩ := Pair.gives (pp := given pp.served) made
  cases z _ _ rfl
  refine send h Q (made_pass _ _ _ e) ku kv (fun f m => ?_) (fun f m => ?_) fun w => no ⟨fun i => ?_, fun i => ?_⟩
  · obtain ⟨π, n, rfl⟩ := Option.map_eq_some_iff.1 m; exact yes π n
  · obtain ⟨π, n, rfl⟩ := Option.map_eq_some_iff.1 m; exact yes' π n
  · obtain ⟨_, m⟩ := w.1 (Option.isSome_map.trans i); exact ⟨_, m⟩
  · obtain ⟨_, m⟩ := w.2 (Option.isSome_map.trans i); exact ⟨_, m⟩
theorem judge_members (x) : let q := (judging pp).under x; (∀ w, q.onTensors.IsModel (q.translated.weights w)) ∧ (∀ g, judgeModelRelation.AreConstraints q.onTensors (q.translated.safeguard g)) ∧
    ∀ w g l, 2 ≤ List.length l → ¬q.onTensors.Takes l → q.onTensors.JudgeBit (q.translated.weights w) (q.translated.safeguard g) l := by
  obtain ⟨J, a, k, -⟩ := Extra.Judged.reads ((judging pp).under x)
  intro q; rw [show q.translated = _ from a.flat]; exact ⟨k.isModel, k.members, k.idle⟩
theorem judge_alone (b : (B pp).Keys) (D D' : Commitment × Bytes) (σ σ' : Bytes) : ∃ x : Option JudgeGames.Message, ∀ h Q, b ∈ (B pp).index.evaluate h →
    ((B pp).model.verify b.1.1 D σ).evaluate h = true → ((B pp).constraints.verify b.1.2 D' σ').evaluate h = true →
    (¬∃ U ∈ judgeWeights D.1 Q, ∃ H ∈ judgeSafeguard D'.1 Q, ((judging pp).onTensors.IsModel U ∧ judgeModelRelation.AreConstraints (judging pp).onTensors H) ∧
      ∀ l, 2 ≤ List.length l → ¬(judging pp).onTensors.Takes l → (judging pp).onTensors.JudgeBit U H l) → ∀ told, D.1 ∈ told → D'.1 ∈ told → ∃ y ∈ x, JudgeGames.Wins h told Q y := by
  obtain ⟨⟨x, k⟩, z⟩ := JudgeTold.named_by (pp := judging pp) b
  refine (JudgeTold.sends_alone ((judging pp).under x) k.1.1 k.1.2 D.1 D'.1 (some (D.2, σ)) (some (D'.2, σ'))).imp fun _ send h Q made yes yes' no => ?_
  obtain ⟨x, k, e, rfl, ku, kv, -⟩ := JudgeTold.gives (pp := judging pp) made
  cases z _ _ rfl
  exact send h Q (JudgeTold.made_pass _ _ _ e) ku kv (fun _ e => Option.some.inj e ▸ yes) (fun _ e => Option.some.inj e ▸ yes') fun w =>
    (w.1 rfl).elim fun u m => (w.2 rfl).elim fun g m' => no ⟨_, m, _, m', ⟨(judge_members pp x).1 u, (judge_members pp x).2.1 g⟩, (judge_members pp x).2.2 u g⟩
theorem served_all (a : (A pp).Keys) (C C' : Commitment × Bytes) (π π' p r proof) : ∃ x : Option KL.Picked.Message, ∀ h Q, a ∈ (A pp).index.evaluate h →
    ((A pp).model.verify a.1.1 C π).evaluate h = true → ((A pp).constraints.verify a.1.2 C' π').evaluate h = true → ((A pp).verify (a.2 p).2 C C' r proof).evaluate h = true →
    (¬∃ W ∈ modelExtractor C.1 Q, ∃ G ∈ safeguardExtractor C'.1 Q, (given pp.served).onTensors.Holds W G (encode pp.served.spec.resolvedText r)) → ∃ y ∈ x, WinsTold h [C.1, C'.1] Q y := by
  obtain ⟨⟨x, k⟩, z⟩ := Pair.named_by (pp := given pp.served) a
  let q := (given pp.served).under x
  refine (sends_all q C.1 C'.1 (encode pp.served.spec.resolvedText r) proof.opening (p, (k.2 p).2.2, filesOf k.1 C C' π π' (olderProof proof))).imp fun _ send h Q made a b last no => ?_
  obtain ⟨x, k, e, rfl, ku, kv, kp⟩ := Pair.gives (pp := given pp.served) made
  cases z _ _ rfl
  refine send h Q (made_pass _ _ _ e) ?_ no
  replace a : (q.iop.weights.verify false false q.iop.drawString k.1.1 C π).evaluate h = true := a
  replace b : (q.iop.safeguard.verify true false q.iop.drawString k.1.2 C' π').evaluate h = true := b
  replace last : (q.iop.verifyRequest (k.2 p).2.1 (k.2 p).2.2 C C' (encode pp.served.spec.resolvedText r) proof).evaluate h = true := last
  rw [(kp p).1] at last
  refine checkAll_steps.2 ?_
  simp only [filesOf, Option.getD_none, split_of_verify a, split_of_verify b]
  exact ⟨(kp p).2, ⟨ku, a, fun _ e => nomatch e⟩, ⟨kv, b, fun _ e => nomatch e⟩, last⟩
theorem judge_all (b : (B pp).Keys) (D D' : Commitment × Bytes) (σ σ' p) (y : List Token × Bool) (proof) : ∃ x : Option JudgeGames.Message, ∀ h Q, b ∈ (B pp).index.evaluate h →
    ((B pp).model.verify b.1.1 D σ).evaluate h = true → ((B pp).constraints.verify b.1.2 D' σ').evaluate h = true → ((B pp).verify (b.2 p).2 D D' y proof).evaluate h = true →
    2 ≤ y.1.length → (judging pp).onTensors.Takes y.1 →
    (¬∃ U ∈ judgeWeights D.1 Q, ∃ H ∈ judgeSafeguard D'.1 Q, ((judging pp).onTensors.IsModel U ∧ judgeModelRelation.AreConstraints (judging pp).onTensors H) ∧ (y.2 = true ↔ (judging pp).onTensors.JudgeBit U H y.1)) →
    ∀ told, D.1 ∈ told → D'.1 ∈ told → ∃ m ∈ x, JudgeGames.Wins h told Q m := by
  obtain ⟨⟨x, k⟩, z⟩ := JudgeTold.named_by (pp := judging pp) b
  obtain ⟨text, bit⟩ := y
  let q := (judging pp).under x
  refine (JudgeTold.sends_all q D.1 D'.1 text bit.toNat proof.opening (p, (k.2 p).2.2, filesOf k.1 D D' σ σ' (olderProof proof))).imp fun _ send h Q made a b last two takes no => ?_
  obtain ⟨x, k, e, rfl, ku, kv, kp⟩ := JudgeTold.gives (pp := judging pp) made
  cases z _ _ rfl
  refine send h Q (JudgeTold.made_pass _ _ _ e) two takes ?_ fun ⟨w, g, m, m', is⟩ => no ⟨_, m, _, m', ⟨(judge_members pp x).1 w, (judge_members pp x).2.1 g⟩, .trans (by cases bit <;> simp) is⟩
  replace a : (q.iop.weights.verify false false q.iop.drawString k.1.1 D σ).evaluate h = true := a
  replace b : (q.iop.safeguard.verify true false q.iop.drawString k.1.2 D' σ').evaluate h = true := b
  replace last : (q.iop.verifyRequest (k.2 p).2.1 (k.2 p).2.2 D D' (q.onTensors.judgeRequest text bit.toNat) proof).evaluate h = true := last
  rw [(kp p).1] at last
  refine checkAll_steps.2 ?_
  simp only [filesOf, Option.getD_none, split_of_verify a, split_of_verify b]
  exact ⟨(kp p).2, ⟨ku, a, fun _ e => nomatch e⟩, ⟨kv, b, fun _ e => nomatch e⟩, last⟩
theorem served_model (a : (A pp).Keys) (C : Commitment × Bytes) (M o) : ∃ y : Σ x : KL.Final.Picked, (loose x).Weights × (weightsPart x).Randomness, ∀ h, a ∈ (A pp).index.evaluate h →
    ((A pp).model.opens a.1.1 C M o).evaluate h = true → (tie y.1).evaluate h = true ∧ (((weightsPart y.1).commit y.1.files.kernel.index.pieces y.2.1 y.2.2).underRule endRule).evaluate h = C.1 ∧
      ∀ Q, looseWeights y.1 C.1 Q = some y.2.1 → ∃ W ∈ modelExtractor C.1 Q, tensorReaders.model pp.served.spec.resolvedText W = M := by
  obtain ⟨⟨x, k⟩, z⟩ := Pair.named_by (pp := given pp.served) a
  obtain ⟨w, ρ⟩ := o
  obtain ⟨y, u, v⟩ := sends_model ((given pp.served).under x) w ρ
  refine ⟨y, fun h made yes => ?_⟩
  obtain ⟨x, k, e, rfl, -⟩ := Pair.gives (pp := given pp.served) made
  cases z _ _ rfl
  obtain ⟨rfl, c⟩ := opened' (S := (given pp.served).bare.iop.weights) (t := fun w => tensorReaders.model pp.served.spec.resolvedText ((given pp.served).bare.weights w)) yes
  obtain ⟨i, j⟩ := u h (Labelled.first _ (made_pass _ _ _ e))
  exact ⟨i, j.trans c, fun Q m => ⟨_, v _ Q m, rfl⟩⟩
theorem served_safeguard (a : (A pp).Keys) (C : Commitment × Bytes) (M o) : ∃ y : Σ x : KL.Final.Picked, x.files.Safeguard × (safeguardPart x).Randomness, ∀ h, a ∈ (A pp).index.evaluate h →
    ((A pp).constraints.opens a.1.2 C M o).evaluate h = true → (tie y.1).evaluate h = true ∧ (((safeguardPart y.1).commit y.1.files.kernel.index.pieces y.2.1 y.2.2).underRule endRule).evaluate h = C.1 ∧
      ∀ Q, y.1.safeguard C.1 Q = some y.2.1 → ∃ G ∈ safeguardExtractor C.1 Q, (⟨tensorReaders.constraints pp.served.spec.resolvedText G, []⟩ : Statements.ConstraintValues) = M := by
  obtain ⟨⟨x, k⟩, z⟩ := Pair.named_by (pp := given pp.served) a
  obtain ⟨w, ρ⟩ := o
  obtain ⟨y, u, v⟩ := sends_safeguard ((given pp.served).under x) w ρ
  refine ⟨y, fun h made yes => ?_⟩
  obtain ⟨x, k, e, rfl, -⟩ := Pair.gives (pp := given pp.served) made
  cases z _ _ rfl
  obtain ⟨rfl, c⟩ := opened' (S := (given pp.served).bare.iop.safeguard) (t := fun w => (⟨tensorReaders.constraints pp.served.spec.resolvedText ((given pp.served).bare.safeguard w), []⟩ : Statements.specRelation.Constraints)) yes
  obtain ⟨i, j⟩ := u h (Labelled.first _ (made_pass _ _ _ e))
  exact ⟨i, j.trans c, fun Q m => ⟨_, v _ Q m, rfl⟩⟩
theorem judge_model (b : (B pp).Keys) (D : Commitment × Bytes) (M o) : ∃ z : Option (Σ x : KL.Final.PickedJudge, x.judge.Weights × (JudgeGames.weightsPart x).Randomness), ∀ h, b ∈ (B pp).index.evaluate h →
    ((B pp).model.opens b.1.1 D M o).evaluate h = true → ∃ y ∈ z, y.1.onceTie.evaluate h = true ∧ (((JudgeGames.weightsPart y.1).commit y.1.kernel.index.pieces y.2.1 y.2.2).underRule endRule).evaluate h = D.1 ∧
      ∀ Q, y.1.weights D.1 Q = some y.2.1 → ∃ U ∈ judgeWeights D.1 Q, tensorReaders.model pp.judge.spec.resolvedText U = M := by
  obtain ⟨⟨x, k⟩, z⟩ := JudgeTold.named_by (pp := judging pp) b
  obtain ⟨w, ρ⟩ := o
  refine (JudgeTold.sends_model ((judging pp).under x) w ρ).imp fun _ u h made yes => ?_
  obtain ⟨x, k, e, rfl, -⟩ := JudgeTold.gives (pp := judging pp) made
  cases z _ _ rfl
  obtain ⟨rfl, c⟩ := opened' (S := (judging pp).bare.iop.weights) (t := fun w => tensorReaders.model pp.judge.spec.resolvedText ((judging pp).bare.weights w)) yes
  obtain ⟨y, m, i, j, v⟩ := u h (JudgeTold.made_pass _ _ _ e)
  exact ⟨y, m, i, j.trans c, fun Q m => ⟨_, v _ Q m, rfl⟩⟩
theorem judge_safeguard (b : (B pp).Keys) (D : Commitment × Bytes) (M o) : ∃ z : Option (Σ x : KL.Final.PickedJudge, x.judge.Safeguard × (JudgeGames.safeguardPart x).Randomness), ∀ h, b ∈ (B pp).index.evaluate h →
    ((B pp).constraints.opens b.1.2 D M o).evaluate h = true → ∃ y ∈ z, y.1.onceTie.evaluate h = true ∧ (((JudgeGames.safeguardPart y.1).commit y.1.kernel.index.pieces y.2.1 y.2.2).underRule endRule).evaluate h = D.1 ∧
      ∀ Q, y.1.safeguard D.1 Q = some y.2.1 → ∃ H ∈ judgeSafeguard D.1 Q, tensorReaders.judge pp.judge.spec.toSpec H = M := by
  obtain ⟨⟨x, k⟩, z⟩ := JudgeTold.named_by (pp := judging pp) b
  obtain ⟨w, ρ⟩ := o
  refine (JudgeTold.sends_safeguard ((judging pp).under x) w ρ).imp fun _ u h made yes => ?_
  obtain ⟨x, k, e, rfl, -⟩ := JudgeTold.gives (pp := judging pp) made
  cases z _ _ rfl
  obtain ⟨rfl, c⟩ := opened' (S := (judging pp).bare.iop.safeguard) (t := fun w => tensorReaders.judge pp.judge.spec.toSpec ((judging pp).bare.safeguard w)) yes
  obtain ⟨y, m, i, j, v⟩ := u h (JudgeTold.made_pass _ _ _ e)
  exact ⟨y, m, i, j.trans c, fun Q m => ⟨_, v _ Q m, rfl⟩⟩
end

theorem three {h} (a b c : DeterministicAlgorithm Bool) : (a >>= fun x => b >>= fun y => c >>= fun z => pure (x && y && z)).evaluate h = (a.evaluate h && b.evaluate h && c.evaluate h) := by
  simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure]
def digests (C C' : List (Commitment × Bytes)) : List Commitment := (C.take 1 ++ C'.take 3).map (·.1)
theorem short (pp : Both) (C C' : (Z pp).Commitment) : (digests C C').length ≤ 8 := by
  have := List.length_take_le 1 C; have := List.length_take_le 3 C'; simp only [digests, List.length_map, List.length_append]; omega
abbrev X := Statements.judgedExtractor modelExtractor safeguardExtractor judgeWeights judgeSafeguard flashProveTranslator judgeModelTranslator

theorem member : PreprocessingArgument.RarelyFooled X (2 * adaptiveSoundnessError ·) (fun pp keys C _ => (Z pp).model.verify keys.1.1 C) fun pp model _ _ => ¬∃ w ∈ model, Statements.specRelation.IsModel (Z pp).spec w := by
  refine fooled_of_names broughtTold asks once (fun _ C _ => (C.take 1 ++ C.take 1).map (·.1)) (fun _ C _ => by have := List.length_take_le 1 C; simp only [List.length_map, List.length_append]; omega) fun pp keys C C' π => ?_
  refine (parted (G := fun keys h Q => ((Z pp).model.verify keys.1.1 C π).evaluate h = true ∧ ¬∃ w ∈ (X pp).model C Q, Statements.specRelation.IsModel (Z pp).spec w) (fun a b => ?_) keys).imp fun _ k h Q m u v => k h Q m ⟨u, v⟩
  match C, π with
  | [C], [π] => exact (served_alone pp a C C (some π) none).imp fun _ send h Q u _ ⟨yes, no⟩ => send h Q u (fun _ e => Option.some.inj e ▸ yes) nofun fun k =>
      (k.1 rfl).elim fun W m => no ⟨_, Option.mem_map_of_mem _ m.1, model_member pp m.2⟩
  | [], _ | _ :: _ :: _, _ | [_], [] | [_], _ :: _ :: _ => exact ⟨none, fun _ _ _ _ k => nomatch k.1⟩
theorem members' : PreprocessingArgument.RarelyFooled X (2 * adaptiveSoundnessError ·) (fun pp keys _ C' => (Z pp).constraints.verify keys.1.2 C') fun pp _ g _ => ¬∃ w ∈ g, Statements.specRelation.AreConstraints (Z pp).spec w := by
  refine fooled_of_names JudgeGames.both asks twice (fun _ _ C' => (C'.take 3).map (·.1)) (fun _ _ C => by have := List.length_take_le 3 C; simp only [List.length_map]; omega) fun pp keys C₀ C' π => ?_
  refine (parted (G := fun keys h Q => ((Z pp).constraints.verify keys.1.2 C' π).evaluate h = true ∧ ¬∃ w ∈ (X pp).constraints C' Q, Statements.specRelation.AreConstraints (Z pp).spec w) (fun a b => ?_) keys).imp fun _ k h Q m u v => k h Q m ⟨u, v⟩
  match C', π with
  | [C, D, D'], [π, σ, σ'] =>
    obtain ⟨x, send⟩ := served_alone pp a C C none (some π); obtain ⟨y, send'⟩ := judge_alone pp b D D' σ σ'
    refine ⟨some (y, x), fun h Q u v ⟨yes, no⟩ => ⟨_, rfl, ?_⟩⟩
    replace yes : (((A pp).constraints.verify a.1.2 C π).evaluate h && ((B pp).model.verify b.1.1 D σ).evaluate h && ((B pp).constraints.verify b.1.2 D' σ').evaluate h) = true := (three ..).symm.trans yes
    simp only [Bool.and_eq_true] at yes
    by_cases k : ∃ U ∈ judgeWeights D.1 Q, ∃ H ∈ judgeSafeguard D'.1 Q, (judging pp).onTensors.IsModel U ∧ judgeModelRelation.AreConstraints (judging pp).onTensors H; swap
    · exact .inl (send' h Q v yes.1.2 yes.2 (fun ⟨U, a, H, b, c, _⟩ => k ⟨U, a, H, b, c⟩) _ (.tail _ (.head _)) (.tail _ (.tail _ (.head _))))
    obtain ⟨U, mu, H, mh, iu, ih⟩ := k
    refine .inr ((send h Q u nofun (fun _ e => Option.some.inj e ▸ yes.1.1) fun k => (k.2 rfl).elim fun G m => no ⟨_, ?_, constraints_member pp m.2 iu ih⟩).imp fun _ k => ⟨k.1, wider k.2 (by simp)⟩)
    simp only [Statements.judgedExtractor, TensorExtractor.reading, Option.mem_def.1 m.1, Option.mem_def.1 mu, Option.mem_def.1 mh]; rfl
  | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ | [_, _, _], [] | [_, _, _], [_] | [_, _, _], [_, _] | [_, _, _], _ :: _ :: _ :: _ :: _ => exact ⟨none, fun _ _ _ _ k => nomatch k.1⟩
theorem opening : PreprocessingArgument.RarelyFooled X (2 * adaptiveSoundnessError ·) (Answer := fun pp => _ × (Z pp).model.Opening) (fun pp keys C _ x => (Z pp).model.opens keys.1.1 C x.1 x.2) fun _ model _ x => model ≠ some x.1 := by
  refine fooled_of_names opensModel asks once (fun _ C _ => (C.take 1).map (·.1)) (fun _ C _ => by have := List.length_take_le 1 C; simp only [List.length_map]; omega) fun pp keys C C' ⟨M, o⟩ => ?_
  refine (parted (G := fun keys h Q => ((Z pp).model.opens keys.1.1 C M o).evaluate h = true ∧ (X pp).model C Q ≠ some M) (fun a b => ?_) keys).imp fun _ k h Q m u v => k h Q m ⟨u, v⟩
  match C with
  | [C] =>
    obtain ⟨y, send⟩ := served_model pp a C M o
    refine ⟨y, fun h Q u _ ⟨yes, no⟩ => ⟨y, rfl, ?_⟩⟩
    obtain ⟨i, j, k⟩ := send h u yes
    dsimp only; rw [j]; exact ⟨i, .head _, fun m => (k Q m).elim fun W e => no (e.2 ▸ Option.mem_map_of_mem _ e.1)⟩
  | [] | _ :: _ :: _ => exact ⟨none, fun _ _ _ _ k => nomatch k.1⟩
theorem openings : PreprocessingArgument.RarelyFooled X (2 * adaptiveSoundnessError ·) (Answer := fun pp => _ × (Z pp).constraints.Opening) (fun pp keys _ C' x => (Z pp).constraints.opens keys.1.2 C' x.1 x.2) fun _ _ g x => g ≠ some x.1 := by
  refine fooled_of_names JudgeGames.opensThree asks once (fun _ _ C' => (C'.take 3).map (·.1)) (fun _ _ C => by have := List.length_take_le 3 C; simp only [List.length_map]; omega) fun pp keys C₀ C' ⟨⟨sets, O⟩, o, u, u'⟩ => ?_
  refine (parted (G := fun keys h Q => ((Z pp).constraints.opens keys.1.2 C' ⟨sets, O⟩ (o, u, u')).evaluate h = true ∧ (X pp).constraints C' Q ≠ some ⟨sets, O⟩) (fun a b => ?_) keys).imp fun _ k h Q m u v => k h Q m ⟨u, v⟩
  match C', O with
  | [C, D, D'], [(M, values)] =>
    obtain ⟨x, s₁⟩ := served_safeguard pp a C ⟨sets, []⟩ o; obtain ⟨y, s₂⟩ := judge_model pp b D M u; obtain ⟨z, s₃⟩ := judge_safeguard pp b D' values u'
    refine ⟨y.bind fun y => z.map fun z => ((C.1, x), (D.1, y), (D'.1, z)), fun h Q ma mb ⟨yes, no⟩ => ?_⟩
    replace yes : (((A pp).constraints.opens a.1.2 C ⟨sets, []⟩ o).evaluate h && ((B pp).model.opens b.1.1 D M u).evaluate h && ((B pp).constraints.opens b.1.2 D' values u').evaluate h) = true := (three ..).symm.trans yes
    simp only [Bool.and_eq_true] at yes
    obtain ⟨i₁, j₁, k₁⟩ := s₁ h ma yes.1.1; obtain ⟨y, rfl, i₂, j₂, k₂⟩ := s₂ h mb yes.1.2; obtain ⟨z, rfl, i₃, j₃, k₃⟩ := s₃ h mb yes.2
    refine ⟨_, rfl, ⟨i₁, i₂, i₃⟩, ⟨.head _, .tail _ (.head _), .tail _ (.tail _ (.head _))⟩, ⟨j₁, j₂, j₃⟩, by_contra fun n => no ?_⟩
    simp only [not_or, not_not] at n
    obtain ⟨G, m₁, e₁⟩ := k₁ Q n.1; obtain ⟨U, m₂, rfl⟩ := k₂ Q n.2.1; obtain ⟨H, m₃, rfl⟩ := k₃ Q n.2.2; obtain rfl := (Statements.ConstraintValues.mk.inj e₁).1
    simp only [Statements.judgedExtractor, TensorExtractor.reading, Option.mem_def.1 m₁, Option.mem_def.1 m₂, Option.mem_def.1 m₃]; rfl
  | [], _ | [_], _ | [_, _], _ | _ :: _ :: _ :: _ :: _, _ | [_, _, _], [] | [_, _, _], _ :: _ :: _ => exact ⟨none, fun _ _ _ _ k => nomatch k.1⟩
theorem sound : PreprocessingArgument.Sound X (2 * adaptiveSoundnessError ·) := by
  refine fooled_of_names JudgeGames.both asks twice (fun _ => digests) short fun pp keys C C' ⟨⟨π, π'⟩, ⟨p, q⟩, r, τ, ρ⟩ => ?_
  refine (parted (G := fun keys h Q => (((Z pp).model.verify keys.1.1 C π).evaluate h = true ∧ ((Z pp).constraints.verify keys.1.2 C' π').evaluate h = true ∧ ((Z pp).verify (keys.2 (p, q)).2 C C' r (τ, ρ)).evaluate h = true) ∧
    ¬∃ w ∈ (X pp).model C Q, ∃ g ∈ (X pp).constraints C' Q, Statements.specRelation.Holds (Z pp).spec w g r) (fun a b => ?_) keys).imp fun _ k h Q m u v => k h Q m ⟨by
      simpa only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, and_assoc] using u, v⟩
  match C, π, C', π' with
  | [C], [π], [C', D, D'], [π', σ, σ'] =>
    let y := (pp.split r).2
    obtain ⟨x, send⟩ := served_all pp a C C' π π' p (pp.split r).1 τ
    obtain ⟨z, send'⟩ : ∃ z : Option JudgeGames.Message, ∀ h Q, b ∈ (B pp).index.evaluate h → ((B pp).model.verify b.1.1 D σ).evaluate h = true → ((B pp).constraints.verify b.1.2 D' σ').evaluate h = true →
        (if (judging pp).onTensors.Takes y.1 then ρ.elim (pure false) ((B pp).verify (b.2 q).2 D D' y) else pure y.2).evaluate h = true → 2 ≤ y.1.length →
        (¬∃ U ∈ judgeWeights D.1 Q, ∃ H ∈ judgeSafeguard D'.1 Q, ((judging pp).onTensors.IsModel U ∧ judgeModelRelation.AreConstraints (judging pp).onTensors H) ∧ (y.2 = true ↔ (judging pp).onTensors.JudgeBit U H y.1)) →
        ∀ told, D.1 ∈ told → D'.1 ∈ told → ∃ m ∈ z, JudgeGames.Wins h told Q m := by
      split <;> rename_i takes
      · obtain _ | ρ := ρ; · exact ⟨none, fun _ _ _ _ _ => nofun⟩
        exact (judge_all pp b D D' σ σ' q y ρ).imp fun _ k h Q m u v w two => k h Q m u v w two takes
      · exact (judge_alone pp b D D' σ σ').imp fun _ k h Q m u v w two no => k h Q m u v fun ⟨U, i, H, j, l, idle⟩ => no ⟨U, i, H, j, l, iff_of_true w (idle _ two takes)⟩
    refine ⟨some (z, x), fun h Q u v ⟨⟨yes, yes', last⟩, no⟩ => ⟨_, rfl, ?_⟩⟩
    replace yes' : (((A pp).constraints.verify a.1.2 C' π').evaluate h && ((B pp).model.verify b.1.1 D σ).evaluate h && ((B pp).constraints.verify b.1.2 D' σ').evaluate h) = true := (three ..).symm.trans yes'
    replace last : (decide (r.2 = KL.Eval.inOrder pp.served.spec.toSpec (KL.Eval.withOuterFlag pp.served.spec.toSpec ⊥ ((pp.split r).1.2 ++ [(pp.name, y.2)]))) && ((A pp).verify (a.2 p).2 C C' (pp.split r).1 τ).evaluate h &&
        (if (judging pp).onTensors.Takes y.1 then ρ.elim (pure false) ((B pp).verify (b.2 q).2 D D' y) else pure y.2).evaluate h) = true := by
      obtain ⟨r, l⟩ := r; change DeterministicAlgorithm.evaluate h (_ >>= _) = true at last
      simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] at last
      split at last <;> rename_i k <;> rw [DeterministicAlgorithm.evaluate_bind] at last
      · rw [if_pos (by exact k)]; exact last
      · rw [if_neg (by exact k)]; exact last
    simp only [Bool.and_eq_true, decide_eq_true_eq] at yes' last
    by_cases k : ∃ W ∈ modelExtractor C.1 Q, ∃ G ∈ safeguardExtractor C'.1 Q, (given pp.served).onTensors.Holds W G (encode pp.served.spec.resolvedText (pp.split r).1); swap
    · exact .inr ((send h Q u yes yes'.1.1 last.1.2 k).imp fun _ k => ⟨k.1, wider k.2 (by simp [digests])⟩)
    obtain ⟨W, mw, G, mg, ok⟩ := k
    refine .inl (send' h Q v yes'.1.2 yes'.2 last.2 (long pp ok) (fun ⟨U, mu, H, mh, l, bit⟩ => no ⟨_, Option.mem_map_of_mem _ mw, _, ?_, holds_of_parts pp ok l.1 l.2 bit last.1.1⟩) _ (by simp [digests]) (by simp [digests]))
    simp only [Statements.judgedExtractor, TensorExtractor.reading, Option.mem_def.1 mg, Option.mem_def.1 mu, Option.mem_def.1 mh]; rfl
  | [], _, _, _ | _ :: _ :: _, _, _, _ | [_], [], _, _ | [_], _ :: _ :: _, _, _ => exact ⟨none, fun _ _ _ _ k => nomatch k.1.1⟩
  | [_], [_], [], _ | [_], [_], [_], _ | [_], [_], [_, _], _ | [_], [_], _ :: _ :: _ :: _ :: _, _ | [_], [_], [_, _, _], [] | [_], [_], [_, _, _], [_] | [_], [_], [_, _, _], [_, _] | [_], [_], [_, _, _], _ :: _ :: _ :: _ :: _ =>
    exact ⟨none, fun _ _ _ _ k => nomatch k.1.2.1⟩

theorem _root_.Proved.judgedSpecsBindAndAreSound : delta% Statements.Goal.judgedSpecsBindAndAreSound :=
  ⟨modelExtractor, safeguardExtractor, judgeWeights, judgeSafeguard, Core.flashProveBindsAndIsSound, ⟨member, members', opening, openings⟩, sound⟩
end Proofs.Pair.Judged
