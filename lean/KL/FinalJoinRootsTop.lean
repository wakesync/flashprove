-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinRootsTop.lean: statements 4 and 5 for sites that join on the way, with roots and twins. Built only: all sites stand on one master of the weights, where a site that is linked later gets a new one and may share the safeguard's. PRF keys follow one schedule in one unbroken state: not sites that run apart on linked keys. -/
import KL.FinalJoinRootsHides
import KL.FinalJoinRootsServes
import KL.FinalJoinTop
noncomputable section
namespace KL.Final.Joining.Roots
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
variable {J : Joining} (R : J.Roots)
variable (J) in
def _root_.KL.Final.Joining.rootedError [Lifetime] (serves : ℕ) : ℝ≥0∞ := J.error serves + ((J.firsts none + J.links none + 1) * Lifetime.turns : ℕ) / 2 ^ 158
variable {R}
/-- The service that first draws all tables, those of roots and twins too. With keys all draws are hashed. -/
def drawn {count} (tables : Fin (count + 1) → J.Tables) {x : J.Secrets} (hands : Fin (count + 1) → R.Hands x) (keys : Option (KeyPlan R.interface.Call)) : Service R.interface :=
  Service.underRule endRule <| fromKeys keys <| drawnService fun c => unruled (R := R.runBy (J.taking (tables c))) (x := x) ⟨(hands c).hand, (hands c).own, (hands c).rows⟩
theorem price [Lifetime] {a b : ℕ} (u : a ≤ 2 ^ 74) (v : b ≤ 2 ^ 60) : KeyPlan.price (a + Lifetime.turns * b) Lifetime.turns ≤ Lifetime.square / 2 ^ 190 := by
  simp only [KeyPlan.price, VerifiableInference.sharedError]; grw [u, v]; over_turns
variable (formed : J.Formed) {opens serves shows : ℕ} (room : J.HasRoom opens serves) (space : R.HasRoom opens serves shows) {standIn : J.Secrets} (quiet : J.Quiet standIn) (stands : R.Hands standIn)
include formed room space quiet
attribute [local irreducible] ZeroKnowledgeBy Service.AsksAtMost in
/-- **4 and 5 for sites that join on the way, with secret roots and twins**, under all keys, for all providers on the same plans, fixed or drawn, by one simulator with its own tables, weights and rows. -/
theorem rooted [Lifetime] {others : J.Others} {x : (J.runBy others).Secrets} :
    let Serves service error := HoldsInEveryRun (I := R.interface) service J.limits ((R.runBy others).Served x) ∧ ZeroKnowledgeBy (simulator stands) service (leak (J := J.runBy others) x) J.limits error
    (∀ hands : (R.runBy others).Hands x, Serves (service (R := R.runBy others) hands) (J.rootedError serves)) ∧ ∀ count (tables : Fin (count + 1) → (J.runBy others).Tables) (hands : Fin (count + 1) → (R.runBy others).Hands x) keys,
      Serves (drawn (J := J.runBy others) tables hands keys) (J.rootedError serves + if keys.isSome then Lifetime.square / 2 ^ 190 else 0) := by
  have small : Compiler.Yard.error (J.firsts none + J.links none) J.copies serves + ((J.firsts none + J.links none + 1) * Lifetime.turns : ℕ) / 2 ^ 158 + 1 / 2 ^ 143 + 1 / 2 ^ 250 ≤ J.rootedError serves := by
    rw [rootedError, Joining.error, add_right_comm _ (1 / 2 ^ 142), add_assoc]; refine add_le_add le_rfl ?_; in_reals; norm_num
  refine ⟨fun hands => ⟨fun run h view seen => Compiler.Proof.underRule_of_found (Proof.found (J := J.runBy others) hands formed) (fun _ _ _ => id) run h view seen h rfl, ((Proof.hides formed room space quiet stands hands).underRule endRule_rare).mono' small⟩, fun n tables hands keys => ?_⟩
  let K := J.runBy others; let by' c : J.Others := fun i => ⟨(K.taking (tables c) i).1, rfl, rfl⟩
  let own c : (R.runBy (by' c)).Hands x := ⟨(hands c).hand, (hands c).own, (hands c).rows⟩
  have same c : ((R.runBy others).runBy (K.taking (tables c))).Served x = (R.runBy others).Served x := by
    have j : joined (J := K.runBy (K.taking (tables c))) = joined (J := K) := funext fun l => congrArg (List.filterMap · l) (funext fun | (.inl _, _, _) | (.inr _, .inl _, _) | (.inr _, .inr none, _) | (.inr _, .inr (some _), _) => rfl)
    delta Served; rw [j, (Joining.Proof.taken (tables c) x).2]; rfl
  exact ⟨keyed_holds (I := R.interface) keys (fun _ _ _ => id) fun c => same c ▸ Proof.found (J := K.runBy (K.taking (tables c))) (R := (R.runBy others).runBy _) (x := x) ⟨(hands c).hand, (hands c).own, (hands c).rows⟩ formed,
    undrawn (keyed_hides (I := R.interface) keys (fun c => ⟨Proof.asks (J := J.runBy (by' c)) formed space.few.1 (own c), (Joining.Proof.taken (tables c) x).1 ▸ Proof.hides formed room space quiet stands (own c)⟩) small (price (a := 2 ^ 64 + (2 ^ 42 + 2 ^ 59)) (by omega) (by omega)))⟩
omit formed room space quiet
/-- The rooms of the first site are among the texts of Takes. -/
theorem rooms_read (e room) : (R.tie e).root.on ((J.sets J.first).setup 0).schedules false = (R.tie e).root.on ((J.sets J.first).setup room).schedules false :=
  ((J.member J.first).first (J.member _).ownTables (Seat.blank (.kit (J.site J.first)) (J.member _).ownTables) fun _ => default).1.2.2.2 _ ⟨room, rfl⟩ _ _ nofun
/-- **It is not empty**: a twin that klo passes beside the first site, on the copies of the first two sites that join, under one root. -/
theorem isNotEmpty {T} (t : Joined ((J.member J.first).footing T) false) (two : 2 ≤ J.firsts none ∧ 2 ≤ t.plansOf.serves) {opens serves shows} (few : 0 < shows ∧ (J.firsts none + J.links none) * shows ≤ 2 ^ 18)
    (copies : (∀ i, (J.site i).budget.batches + shows ≤ serves) ∧ t.places ≤ shows * opens) (apart : ∀ i, (J.member i).Apart t.root.papers.describe) (z : J.Secrets) :
    let R : J.Roots := ⟨1, 2, (·.1), fun e => e.2.trans_le two.1, 0, fun _ => t.bound, 0, fun _ => Subsingleton.elim .., fun _ => rfl, fun _ => ⟨_, t.hand (z.at _)⟩⟩
    R.HasRoom opens serves shows ∧ ∀ x, Nonempty (R.Hands x) := by
  refine ⟨⟨⟨show 2 ≤ 32 by decide, few⟩, ⟨copies.1, fun n => le_trans ?_ copies.2⟩, fun j => le_trans ?_ (Nat.mul_le_mul_left _ two.2), fun _ => apart⟩, fun x => ⟨⟨fun _ => ⟨_, t.hand (x.at _)⟩, fun _ => rfl, fun _ => rfl⟩⟩⟩
  · show ∑ e : Fin 2 with e.1 = n, t.places ≤ _
    rw [Finset.sum_const, smul_eq_mul]; exact (Nat.mul_le_mul_right _ (Finset.card_le_one.2 fun a u b v => Fin.ext ((Finset.mem_filter.1 u).2.trans (Finset.mem_filter.1 v).2.symm))).trans_eq (one_mul _)
  · show ∑ e : Fin 2 with (0 : Fin 2 → Fin 1) e = j, t.places ≤ t.places * 2
    rw [Finset.sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin 2))
set_option exponentiation.threshold 600 in
/-- **In bits**, as Joining.bits. -/
theorem bits [Lifetime] (turns : Lifetime.turns = 2 ^ 22) (model : J.firsts none + J.links none ≤ 237) (guards : J.copies ≤ 237) : J.rootedError 18990 + Lifetime.square / 2 ^ 190 ≤ 1 / 2 ^ 124 := by
  simp only [rootedError, error, Compiler.Yard.error, Lifetime.square, turns]; grw [model, guards]; in_reals; norm_num
end KL.Final.Joining.Roots
