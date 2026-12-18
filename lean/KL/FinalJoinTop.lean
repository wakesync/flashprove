-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinTop.lean: statements 4 and 5 for sites that join on the way. Files, plans, shares and each safeguard's secret are fixed for every name before the hash function; only which names join, and when, is picked. A join and a refusal show and cost a turn. Setup doesn't call klr copy at a join. PRF keys follow one schedule in one unbroken state: not sites that run apart on linked keys. -/
import KL.FinalJoinHides
import KL.FinalJoinServes
import KL.FinalJoinCheck
import KL.YardTop
noncomputable section
namespace KL.Final.Joining
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
variable (J : Joining)
/-- The error counts the copies that the masters have room for, not the names. -/
def error [Lifetime] (serves : ℕ) : ℝ≥0∞ := Compiler.Yard.error (J.firsts none + J.links none) J.copies serves + 1 / 2 ^ 142
abbrev Tables : Type := ∀ i, (J.member i).Tables
/-- The same providers with other tables. -/
abbrev taking (tables : J.Tables) : J.Others := fun i => ⟨(J.site i).provider.taking (tables i), rfl, rfl⟩
variable {J}
namespace Proof
theorem front_runBy (others : J.Others) : (J.runBy others).front = J.front :=
  have a (σ m) : (J.runBy others).front.call σ m = J.front.call σ m := by obtain ⟨i, m⟩ | i := m <;> rfl
  have b (σ m f) : (J.runBy others).front.file σ m f = J.front.file σ m f := by obtain ⟨i, m⟩ | i := m <;> obtain f | _ | f := f <;> rfl
  congrArg₂ (fun a b => ({ J.front with call := a, file := b } : Front _ _ _ _)) (funext₂ a) (funext₃ b)
theorem taken {others : J.Others} (tables : (J.runBy others).Tables) (x : J.Secrets) : let K := J.runBy others; let L := K.runBy (K.taking tables); leak (J := L) x = leak (J := K) x ∧ Served (J := L) x = Served (J := K) x :=
  by
  intro K L
  have a : joined (J := L) = joined (J := K) := funext fun l => congrArg (List.filterMap · l) (funext fun | (.inr _, .inr (some _), _) | (.inr _, .inr none, _) | (.inr _, .inl _, _) | (.inl _, _, _) => rfl)
  have b (i) : ownTurn (J := L) i = ownTurn (J := K) i := funext fun | (.inl _, .inl _, _) | (.inl _, .inr _, _) | (.inr _, _, _) => rfl
  have c : own (J := L) = own (J := K) := by funext v i f; simp only [own, ownTurns, a, b]; rfl
  exact ⟨funext fun | ⟨.inl _, _⟩ | ⟨.inr _, _⟩ => rfl, by funext h v; simp only [Served, a, c]; rfl⟩
variable (formed : J.Formed)
include formed
theorem asks (x : J.Secrets) : (unruled x).AsksAtMost (2 ^ 42) (2 ^ 42 + (3 * 2 ^ 48 + (6 * 2 ^ 24 + 2 * 2 ^ 53 + 6) + (2 ^ 53 + 2 ^ 49))) 0 := by
  have each tag := (meekAt tag formed x).both.2
  have left {α β γ : Type} (f : α → DeterministicOracleAlgorithm β) (g : α → γ) : ∀ (c : DeterministicOracleAlgorithm α) n, (c.bind f).asExperimentStep.QueryBound n → (c.bind fun a => pure (g a)).asExperimentStep.QueryBound n := fun c => by
    induction c with
    | done => exact fun _ _ => trivial
    | query _ _ ih => rintro (_ | n) b; exacts [b, fun d => ih d n (b d)]
  have first : J.making.asExperimentStep.QueryBound (2 ^ 42) := left _ _ _ _ (Rooms.cheap (formed J.first).1).1
  have f := frontAsks (fun i => (formed i).1)
  have a : (Service.fronted J.front (.after J.making.asExperimentStep fun model => provers x (J.indexes.tags model ()))).AsksAtMost (2 ^ 42 + 0) (2 ^ 42 + (3 * 2 ^ 48 + (6 * 2 ^ 24 + 2 * 2 ^ 53 + 6) + (2 ^ 53 + 2 ^ 49))) 0 :=
    ⟨fun _ => True, qb_done (ManyProofsKit.qb_bind first fun _ => qb_done (each _).1 _) _, Front.always _, fun σ _ => ⟨fun m l => ⟨ManyProofsKit.qb_bind ((f _).1 _) fun _ => ManyProofsKit.qb_bind (qb_done (((each _).2 _).1 ..) _) fun _ => qb_done ((f _).2 ..) _, Front.always _⟩,
      fun _ _ => ⟨by exact trivial, Front.always _⟩⟩⟩
  exact Rooms.Proof.routed_asks (I := J.interfaceAsRun) (Guarded.asks_change a _) le_rfl le_rfl
variable {opens serves : ℕ} (room : J.HasRoom opens serves) {standIn : J.Secrets} (quiet : J.Quiet standIn) {others : J.Others} (x : (J.runBy others).Secrets)
include room quiet
attribute [local irreducible] ZeroKnowledgeBy Compiler.Yard.error in
theorem hidesUpTo [Lifetime] {q} (le : q ≤ Lifetime.turns * (9 * 2 ^ 50)) (tag) : ZeroKnowledgeBy (I := (J.runBy others).taggedFace) (simulatorAt (J := J) standIn tag) (provers (J := J.runBy others) x tag) (taggedLeak (J := J.runBy others) x)
    ⟨taggedTakes (J := J.runBy others) x, Lifetime.turns, q, 2 ^ 64⟩ (Compiler.Yard.error (J.firsts none + J.links none) J.copies serves) := by
  have k := hidesAt others standIn x tag formed (Compiler.Yard.hides (Y := duo others standIn x tag) (duoGood others standIn x tag formed room quiet) room.few le (2 ^ 64))
  exact k
attribute [local irreducible] ZeroKnowledgeBy Compiler.Yard.error in
theorem hides [Lifetime] : ZeroKnowledgeBy (I := J.interface) (simulator standIn) (unruled (J := J.runBy others) x) (leak (J := J.runBy others) x) J.limits (Compiler.Yard.error (J.firsts none + J.links none) J.copies serves + 1 / 2 ^ 143) := by
  have q : 2 ^ 64 + Lifetime.turns * (2 ^ 42 + (2 ^ 53 + 2 ^ 49)) + 2 ^ 48 ≤ Lifetime.turns * (9 * 2 ^ 50) := by have := Lifetime.least; omega
  have k tag := hidesUpTo formed room quiet x q tag
  have w := wrapped (J := J.runBy others) x (fun i => (formed i).1) (sim := simulatorAt (J := J) standIn) (fun tag => meekAt (J := J.runBy others) tag formed x) (show 3 * 2 ^ 48 + (6 * 2 ^ 24 + 2 * 2 ^ 53 + 6) ≤ 2 ^ 57 by norm_num) k
  rw [front_runBy] at w; exact w
end Proof
/-- **Behind the programs' yes on each site** the form holds, and there are a stand-in and secrets at any weights and safeguards. -/
theorem notEmpty {lines : ∀ i, (J.sets i).Room → Klp.Rooms.Line} (pass : ∀ i, J.Passes lines i) : J.Formed ∧ (∃ standIn, J.Quiet standIn) ∧
    ∀ j (weights : (J.sets j).Weights) (safeguard : ∀ g, (J.sets (J.keeper g)).Safeguard), ∃ x : J.Secrets, x.1.1 j = weights ∧ ∀ g, (x.2 g).1 _ (J.keeps g) = safeguard g :=
  ⟨formed_ofLines pass, (secrets_ofLines pass).2, (secrets_ofLines pass).1⟩
variable (J) in
/-- Every safeguard's master has the room of the weights'. -/
def Full : Prop := (∀ g, J.firsts (some g) = J.firsts none ∧ J.links (some g) = J.links none) ∧ J.firsts none ≤ J.masters ∧ J.firsts none * (J.firsts none + J.links none) ≤ J.copies
/-- **With full room the service counts sites and shares alone**: so many sites, whose shares of batches need so many links in all. -/
theorem Full.fits (full : J.Full) (l : List J.Name) : J.Fits l ↔ l.Nodup ∧ l.length ≤ J.firsts none ∧ (l.map (J.site · |>.budget.links)).sum ≤ J.links none := by
  refine ⟨fun k => ⟨k.1, by simpa using k.2.1 none⟩, fun ⟨a, b, c⟩ => ⟨a, fun side => ?_, ?_⟩⟩
  · have sub := List.filter_sublist (l := l) (p := fun i => decide (∀ g ∈ side, J.ward i = g))
    have e : J.firsts side = J.firsts none ∧ J.links side = J.links none := by cases side; exacts [⟨rfl, rfl⟩, full.1 _]
    exact ⟨(sub.length_le.trans b).trans_eq e.1.symm, (((sub.map _).sum_le_sum fun _ _ => Nat.zero_le _).trans c).trans_eq e.2.symm⟩
  have few : (l.map J.ward).dedup.length ≤ J.firsts none := ((List.dedup_sublist _).length_le.trans_eq (List.length_map _)).trans b
  refine ⟨few.trans full.2.1, le_trans ?_ full.2.2⟩
  simp only [(full.1 _).1, (full.1 _).2, List.map_const', List.sum_replicate, smul_eq_mul]
  exact Nat.mul_le_mul_right _ few
/-- Shares of batches that add up to the turns need few links. -/
theorem links_ofShares (share : J.Name → ℕ) {serves turns : ℕ} (need : ∀ i, (J.site i).budget.links * serves ≤ share i) (l : List J.Name) (all : (l.map share).sum ≤ turns) (some : 0 < serves) :
    (l.map (J.site · |>.budget.links)).sum ≤ turns / serves := by
  rw [Nat.le_div_iff_mul_le some, ← List.sum_map_mul_right]; exact (List.sum_le_sum fun i _ => need i).trans all
set_option exponentiation.threshold 600 in
/-- **In bits**, at 2^22 turns, 19,707 batches a copy and room for 237 copies of the weights. 237 for safeguards counts room that is split among them ahead, which the service doesn't do; with full room for each it is 2^-122 at 5 and 2^-120 at 16. A fixed list has 2^-127. -/
theorem bits [Lifetime] (turns : Lifetime.turns = 2 ^ 22) (model : J.firsts none + J.links none ≤ 237) {serves} (few : serves ≤ 19707) : let error := J.error serves + Lifetime.square / 2 ^ 195
    (J.copies ≤ 237 → error ≤ 1 / 2 ^ 124) ∧ (J.copies ≤ 5 * 237 → error ≤ 1 / 2 ^ 122) ∧ (J.copies ≤ 16 * 237 → error ≤ 1 / 2 ^ 120) := by
  refine ⟨fun guards => ?_, fun guards => ?_, fun guards => ?_⟩ <;> simp only [error, Compiler.Yard.error, Lifetime.square, turns] <;> grw [model, guards, few] <;> in_reals <;> norm_num
end KL.Final.Joining
