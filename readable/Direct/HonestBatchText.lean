-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The readers in the witness's list, and their masks. -/
import Direct.HonestBatchChecks
import Direct.BatchDoorText
import Direct.HonestVows
import Prover.Readers
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Model Roll Finset Function
variable {T : Ends.Terms} {shape : String → List ℕ} {n : ℕ} {x : Values} {σ τ : Leaves F}
theorem listed_numbered : Roll.Listed n (Roll.numbered T shape) x σ ↔ ∃ j ≤ n, ∀ i k, T.keys[i]? = some k → ∀ l, In l (shape k) →
    x [j, i, KL.flat (shape k) l] = σ (ownNumber (i + 1)) l := by
  simp only [Roll.Listed, Roll.numbered, List.getElem?_mapIdx, Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
theorem own_number {i k} (h : T.keys[i]? = some k) : ownNumber (i + 1) = 2 ^ 24 + 17 + i ∧ T.keys.idxOf k = i := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have : T.keys.length ≤ 11 := by unfold Ends.Terms.keys; split <;> decide
  exact ⟨by unfold ownNumber; split <;> omega, (Roll.keys_nodup T).idxOf_getElem ..⟩
/-- How a batch's plan holds the readers' arrays. -/
structure Rigged (R : Rig) (T : Ends.Terms) (all : Shapes) : Prop where
  (own : R.P.own = mask :: all.map (·.1)) (held : (R.held ++ R.wit).map (·.1) = [wts, givenVal, guardWts, guardVal, roll, 2 ^ 24 + 15, 2 ^ 24 + 14])
  (flat : R.maskShape = []) (blind : mask ∉ R.maskKen.map (·.1))
  ken : ∀ q ∈ all, T.keys[(all.map (·.1)).idxOf q.1]? ≠ some "verdict" → q ∈ R.maskKen
variable {R : Rig} (rig : Rigged R T (Roll.numbered T shape)) {a w : Leaves F}
include rig
theorem Rigged.mem {i k} (h : T.keys[i]? = some k) : ownNumber (i + 1) ∈ R.P.own :=
  rig.own ▸ .tail _ (List.mem_map_of_mem (f := (·.1)) (mem_numbered.2 ⟨i, k, h, rfl⟩))
theorem Rigged.secret {i} (h : i ∈ [wts, guardWts, roll]) : R.blend τ w i = w i := if_pos (rig.held ▸ (by decide : [wts, guardWts, roll] ⊆ _) h)
theorem Rigged.listed : (fun σ => Roll.Listed n (Roll.numbered T shape) (σ roll) σ) (R.blend (R.P.mix τ a) w) ↔ Roll.Listed n (Roll.numbered T shape) (w roll) a := by
  simp only [listed_numbered, rig.secret (i := roll) (by decide)]
  refine exists_congr fun j => and_congr_right' (forall₃_congr fun i k e => ?_)
  rw [Rig.blend, if_neg (by rw [rig.held, (own_number e).1]; simp [wts, givenVal, guardWts, guardVal, roll]; omega), Play.mix, if_pos (rig.mem e)]
theorem Rigged.served (τ h) : ∃ a, R.whom (fun σ => Roll.Listed n (Roll.numbered T shape) (σ roll) σ) τ h a := by
  let a : Leaves F := fun id l => let i := id - (2 ^ 24 + 17); h.leaves roll [0, i, KL.flat (shape T.keys[i]!) l]
  refine ⟨update a mask (R.maskOf (fun s i => h.tape (false, s, i)) (Ken.cut ⟨R.maskKen, []⟩ (R.P.mix τ a))), rig.listed.2 (listed_numbered.2 ⟨0, n.zero_le, fun i k e l _ => ?_⟩), fun l _ => ?_⟩
  · rw [(own_number e).1, update_of_ne (by unfold mask; omega)]; simp [a, e]
  · rw [update_self]; congr 1; funext i l
    refine ite_congr rfl (fun ⟨_, m, _⟩ => ?_) fun _ => rfl
    rw [Play.mix, Play.mix, update_of_ne (by rintro rfl; exact rig.blind (List.mem_map_of_mem m))]
omit rig
variable [Setting] [M : Outline] {Q : Seating.V}
abbrev ownOf (Q : Seating.V) (k : String) : Own := ((ownArrays.V Q).lookup k).get!
theorem ownOf_eq : ownArrays.V Q = M.terms.keys.mapIdx (fun i k => (k, ⟨i + 1, (ownOf Q k).shape⟩)) ∧ ∀ k ∈ M.terms.keys, (ownOf Q k).number = M.terms.keys.idxOf k + 1 := by
  unfold ownOf ownArrays.V Ends.Terms.keys; split <;> simp [List.lookup, List.idxOf, List.findIdx_cons]
theorem rolled_iff {b : Arrays} (e : ∀ i k, M.terms.keys[i]? = some k → ∀ l, In l (tops (ownOf Q k).shape) → b k l = σ (ownNumber (i + 1)) l) :
    Rolled Q x b ↔ Roll.Listed (requests.V Q * (42 + verdicts)) (Roll.numbered M.terms (tops <| ownOf Q · |>.shape)) x σ := by
  rw [listed_numbered, Rolled, ownOf_eq.1]
  simp only [List.getElem?_mapIdx, Option.mem_def, Option.map_eq_some_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact exists_congr fun j => and_congr_right' (forall₅_congr fun i k u l v => by rw [e i k u l v])
theorem flat_inBox {A : Axes} {is} (h : InBox is (sizes A)) : flat.V A is = KL.flat (tops (sizes A)) is ∧ flat.V A is < Readable.volume A := by
  refine ⟨?_, digitsV_lt h⟩
  unfold flat.V; generalize sizes A = ns at h
  induction h with
  | nil => rfl
  | @cons _ _ l ns _ h ih =>
    have : KL.volume (tops ns) = ns.prod := by
      clear ih; induction h with
      | nil => rfl
      | cons a _ ih => simp only [KL.volume, tops, List.map_cons, List.prod_cons] at ih ⊢; rw [ih, Nat.sub_add_cancel (by omega)]
    rw [digitsV_cons _ _ h, ih, ← this, mul_comm]; rfl
/-- **Whom the prover serves.** -/
theorem Rigged.aimed {used receiving h} {mine : Holder} (rig : Rigged R M.terms (Roll.numbered M.terms (tops <| ownOf Q · |>.shape)))
    (asks : M.terms.question ≠ 0) (whole : Q.parts = 1)
    (e : R.maskOf = readerMask Setting.future M.terms M.slots (sizes Q.names) receiving) (few : ∀ i < requests.V Q, used i → i < clientSlots * Readable.volume Q.names)
    (receives : ∀ t, ∀ s < M.slots, ∀ is, InBox is (sizes Q.names) → Q.received t s is = receiving (Ken.cut ⟨R.maskKen, []⟩ (R.P.mix τ a)) t s is) :
    let own := Roll.numbered M.terms (tops <| ownOf Q · |>.shape); let listed := Roll.Listed (requests.V Q * (42 + verdicts)) own
    (listed (h.leaves roll) a → ∃ y, OneSeat (requests.V Q) used y ∧ Roll.Inside own (leavesOf M.terms (own.map (·.1)) y) a) →
    R.whom (fun σ => listed (σ roll) σ) τ h a → (∀ n, ownNumber n ∈ R.P.own → mine n = a (ownNumber n)) →
    Rolled Q (h.leaves 14) (mine.arrays (ownOf Q)) ∧ (∃ key slot name, Sits' Q (mine.arrays (ownOf Q)) key slot name) ∧
      mine 0 [] = maskOf Q (ownOf Q) (fun s i => h.tape (false, s, i)) mine := by
  intro own listed seat ⟨held, mask⟩ same
  have number {i k} (u : M.terms.keys[i]? = some k) : (ownOf Q k).number = i + 1 := (own_number u).2 ▸ ownOf_eq.2 k (List.mem_of_getElem? u)
  have arrays {i k} (u : M.terms.keys[i]? = some k) : mine.arrays (ownOf Q) k = a (ownNumber (i + 1)) := by rw [Holder.arrays, number u, same _ (rig.mem u)]
  have keys : (∀ k ∈ ["number", "reveal"], ∃ i : ℕ, M.terms.keys[i]? = some k ∧ (ownOf Q k).shape = [requests.V Q]) ∧
      M.terms.keys[10]? = some "verdict" ∧ (ownOf Q "verdict").shape = [] := by
    simp only [ownOf, ownArrays.V, Ends.Terms.keys, if_neg asks, List.forall_mem_cons]; exact ⟨⟨⟨0, rfl, rfl⟩, ⟨9, rfl, rfl⟩, nofun⟩, rfl, rfl⟩
  have all : requests.V Q = M.slots * Readable.volume Q.names := by rw [requests.V, whole, Nat.div_one]
  replace held := rig.listed.1 held
  obtain ⟨y, ⟨i, lt, bits, hot, client⟩, near⟩ := seat held; replace near : ∀ i k, _ → ∀ l, _ → (y k l : F) = a _ l := inside_numbered.1 near
  have pos := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt (all ▸ lt))
  refine ⟨(rolled_iff fun _ _ u _ _ => congrFun (arrays u) _).2 held, ⟨if bits then "reveal" else "number", i / Readable.volume Q.names, _, whole, ⟨?_, Nat.mod_lt i pos⟩, fun k m j b => ?_⟩, ?_⟩
  · cases bits; swap; · exact .inr ⟨rfl, (Nat.div_lt_iff_lt_mul pos).2 (all ▸ lt)⟩
    exact .inl ⟨rfl, (Nat.div_lt_iff_lt_mul pos).2 (few i lt (client nofun).2), by
      rw [arrays keys.2.1, ← near _ _ keys.2.1 _ (by rw [keys.2.2]; exact .nil), (client nofun).1]⟩
  · obtain ⟨p, u, v⟩ := keys.1 k m
    rw [arrays u, ← near _ _ u _ (v ▸ .cons (Nat.le_sub_one_of_lt b) .nil), Nat.div_add_mod]
    obtain rfl | rfl : k = "number" ∨ k = "reveal" := by simpa using m
    all_goals cases bits <;> simp [hot]
  · rw [same 0 (rig.own ▸ .head _), show ownNumber 0 = KL.mask from rfl, mask _ (by rw [rig.flat]; exact .nil), e]
    refine congrArg _ (List.map_congr_left fun k m => sum_congr rfl fun s b => overAll_congr fun is box => ?_)
    obtain ⟨p, u, v⟩ := keys.1 k m; obtain ⟨f, small⟩ := flat_inBox box
    rw [maskAt, receives _ _ (mem_range.1 b) _ box, number u, (own_number u).2, same _ (rig.mem u), ← f, Ken.cut, if_pos, Play.mix, if_pos (rig.mem u)]; · rfl
    exact ⟨_, rig.ken _ (mem_numbered.2 ⟨_, _, u, rfl⟩) (by rw [key_at u]; rintro ⟨⟩; simp at m), v ▸ .cons (Nat.le_sub_one_of_lt (all ▸ (by have := mem_range.1 b; nlinarith : Readable.volume Q.names * s + flat.V Q.names is < M.slots * Readable.volume Q.names))) .nil⟩
end Readable.Direct
