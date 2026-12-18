-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Texts.Under
import Consts.Frames
import Consts.Moved
/- The tenants of the frame that hides the kinds: five layers are tried, and the others are layer 2 under other names. -/
open KL KL.Spec KL.Bf16 KL.Bf16.Mix KL.Bf16.Mix.Sizes Consts
namespace Blend
variable (B : Spec.Batch) (i : ℕ)
def homes : List Home := let Z := frame; let K := Blend.sizes.scan; let E := Blend.sizes.experts; let on (keys : List String) := ((Blend.sizes.plan Z).shapes i).filter (·.1 ∈ keys)
  [⟨i, 2 * i, false, on ["q", "k", "v", "awake"], fun B => Sizes.single (queries Z B i) ++ Sizes.double (Bf16.keys Z B i) (values Z B i) ++ Sizes.single (@scores Z B i B.reach) ++ [(mixes Z B i, none)]⟩,
   ⟨i, 2 * i, true, on ["scan_z", "scan_x", "scan_bc", "scan_x_bias", "scan_bc_bias"], fun B => Sizes.single (K.gates B i) ++ Sizes.double (K.xGates B i) (K.xs B i) ++ Sizes.double (K.bcGates B i) (K.lows B i) ++ [(K.outs B i, none)]⟩,
   ⟨i, 2 * i + 1, false, on ["gate", "up", "routed_gate", "routed_up"], fun B => [false, true].flatMap fun r => Sizes.double (gateSite Z B i r) (neuronSite Z B i r)⟩,
   ⟨i, 2 * i + 1, true, on ["shared_up", "picked_up"], fun B => Sizes.single (E.commons B i) ++ Sizes.single (E.squares B i)⟩]
def homeOk (k : ℕ) : Bool := (homes i)[k]?.all (·.fine B 96 (Blend.sizes.known frame B i))
def up (j l : ℕ) : ℕ := if l = 2 then j + 2 else if l = 1 then j + 1 else if l = 0 ∨ l = 31 ∨ 127 ≤ l ∧ l < 2 ^ 30 then l else 2 ^ 30 + l
def seen (H : Home) := (H.tenants B, H.reads, H.layer)
def Moves : Prop := ∀ j, (Blend.sizes.known frame B (j + 2), (homes (j + 2)).map (seen B)) =
  (Moved.both (up j) (Blend.sizes.known frame B 2), (homes 2).map fun H => ((H.tenants B).map (Prod.map (Moved.site (up j)) id), H.reads, up j H.layer))
theorem ok {B} (tried : ∀ i ∈ [0, 1, 2, 31, 32], ∀ k < 4, homeOk B i k) (moves : Moves B) (z : frame.ok B) : Blend.sizes.ok frame B := by
  refine decide_eq_true ⟨⟨z, by decide, by decide⟩, ⟨rfl, (absurd rfl ·)⟩, ?_⟩
  rw [all_lodged rfl, show Blend.sizes.homes frame = (List.range 48).flatMap homes from rfl]
  refine List.forall_mem_flatMap.2 fun i m H u => ?_
  replace m := List.mem_range.1 m
  have l : H.layer = i ∧ H.bit < 96 := by simp only [homes, List.mem_cons, List.not_mem_nil, or_false] at u; rcases u with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by dsimp only; omega⟩
  obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem u
  have at' i (m : i ∈ _) : ((homes i)[k]'lt).fine B 96 _ := (Option.all_eq_true ..).1 (tried i m k lt) _ (List.getElem?_eq_getElem _)
  rw [l.1]; refine ⟨m, ?_⟩
  by_cases c : i ∈ [0, 1, 2, 31, 32]; · exact at' i c
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at c
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  obtain ⟨a, b⟩ := Prod.mk.inj (moves j); rw [a]
  refine Moved.fine (fun x y e => by unfold up at e; split_ifs at e <;> omega) (at' 2 (by decide)) ?_ l.2
  have := List.getElem_of_eq b (i := k) (by rwa [List.length_map]); rw [List.getElem_map, List.getElem_map] at this
  exact (Prod.mk.inj this).imp_right Prod.mk.inj
/-! Quicker tests. -/
def same : Ex → Ex → Bool
  | .num a, .num b => a = b | .add a b, .add c d | .mul a b, .mul c d => same a c && same b d | .sum v a, .sum w b => v = w && same a b
  | .leaf n i, .leaf m j => n.key = m.key && (n.layer = m.layer && (n.kind = m.kind && i = j)) | .tie a b, .tie c d => a = c && b = d | _, _ => false
theorem same_iff (a : Ex) : ∀ b, same a b ↔ a = b := by
  induction a <;> intro b <;> cases b <;> simp_all [same]
  rename_i n _ m _; cases n; cases m; simp; tauto
/-- In the same order. -/
def among : List Ex → List Ex → Bool | [], l => l.isEmpty | x :: r, l => match l with | [] => true | a :: l => bif same a x then among r l else among r (a :: l)
theorem among_ok : ∀ r l, among r l → l ⊆ r
  | _, [], _ => List.nil_subset _
  | x :: r, a :: l, h => by
    rw [among] at h; cases e : same a x <;> rw [e] at h
    exacts [List.subset_cons_of_subset _ (among_ok r _ h), (same_iff ..).1 e ▸ List.cons_subset_cons _ (among_ok r l h)]
def gives (z : Nil) (R R' : Both) : Bool := let known := R.exact.zero.map (z.prune ·.ex)
  ((among R.plain.zero R'.plain.zero || R'.plain.zero ⊆ R.plain.zero) && decide (R'.plain.bits ⊆ R.plain.bits ∧ R'.plain.within = [])) &&
    (R'.exact.zero.all fun a => known.any (same (z.prune a.ex))) && decide (R'.exact.sized ⊆ R.exact.sized ∧ R'.exact.limbs = [])
def point (t : Tenant) (R : Both) (z : Nil) : ℕ := let known := (R.exact.zero.map (z.prune ·.ex)).filter (·.names.head? = some (t.1.name "distance"))
  (List.range 900).findIdx fun p => known.any (same (z.prune ((t.1.rules ⟨0, p⟩).exact.zero.getD 4 0).ex))
#lift gives point
@[swift] theorem gives_eq : @Nil.gives = @Consts.Blend.Base.Blend.gives := Eq.trans (b := @gives) (by
  funext z R R'; rw [Bool.eq_iff_iff]; have := among_ok R.plain.zero R'.plain.zero
  simp only [Nil.gives, gives, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, same_iff, exists_eq_right', and_assoc, or_iff_right_of_imp this]) Consts.Blend.Base.Blend.gives.eq
@[swift] theorem point_eq : @Tenant.point = @Consts.Blend.Base.Blend.point := Eq.trans (b := @point) (by
  funext t R z; unfold Tenant.point point; dsimp only; congr; funext p; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, List.any_eq_true, same_iff, exists_eq_right']) Consts.Blend.Base.Blend.point.eq
end Blend
#lift Blend.homeOk Sizes.tidy
