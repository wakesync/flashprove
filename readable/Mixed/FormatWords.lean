-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The further words of layers with several kinds, as the format reads them. -/
import Floats.Format
import Mixed.Twins.Format
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Format
open Direct Direct.Once Finset Function KL KL.Spec KL.Nemotron Model
open KL.Bf16 hiding numbers
open KL.Bf16.Mix
variable [M : Mixed]
local notation "Z" => Bfloat.frame
local notation "S" => Mixed.sizes
/-- The kinds that aren't there have no weights. -/
def Vacated (T : Tensors) : Prop := ∀ W : Spec.World, W.weights = T → Rules.Hold { zero := ((S).homes Z).flatMap (·.once) } W
/-- The format but for that. -/
def Housing (X : Bf16.Whole) (T : Tensors) : Prop := ((S).plan Z).core.Format X T ∧ (Mix.bitsOf (Sizes.bits Z)).Holds T
theorem format_iff (ok : Bfloat.supported) {X T} : ((S).laid Z).Format X T ↔ Housing X T ∧ Vacated T := by
  have b := of_decide_eq_true ok
  have e : (Z).mix = [] ∧ (Z).pinned = [] := by simp_all [Frame.pinned]
  rw [Sizes.laid, if_pos e.1, Sizes.core, (Frame.unpinned e.2 half 0 _).2.2]
  refine ⟨fun F => have F := Core.unpinned F; ⟨⟨Core.unhoused F, F.1 _ (List.mem_append_right _ (.head _))⟩, fun W u => let ⟨_, _, v, r⟩ := F.2
    Core.vacancies (u.trans v.symm) ((r.of_all (.tail _ (.head _))).of_all (.tail _ (.head _)))⟩, fun ⟨⟨⟨a, W, d, u, r⟩, c⟩, v⟩ =>
    ⟨fun q m => (List.mem_append.1 m).elim (a q <| List.mem_append_left _ ·) fun m => (List.mem_cons.1 m).elim (· ▸ c) (a q <| List.mem_append_right _ ·), W, d, u, ?_⟩⟩
  simp only [hold_all, List.forall_mem_cons, Sizes.bare, Core.pinned, Core.housed] at r ⊢
  exact ⟨r.1, ⟨⟨r.2.1, v W u, nofun⟩, fun _ _ => ⟨nofun, nofun, nofun⟩, nofun⟩, nofun⟩
/-- A layer's further tensors. -/
abbrev further : List (String × List Spec.Ix) := ("awake", each [(Z).head]) :: ((S).plan Z).parts.flatMap (·.shapes)
def held (key : String) : Bool := key ∈ ["picked_up", "picked_down"]
abbrev tenant : Var := ⟨Sizes.bits Z - 1, 150⟩
def mixDict (own : Bool) : Dict := let K := (S).scan; let E := (S).experts
  [((Z).d, channels), ((Z).head, Bfloat.heads), (Bf16.number, [Bfloat.quantity]), (Bf16.piece, [Bfloat.piece]), (K.group, [Mixed.group]),
    (K.member, Mixed.members), (Scan.lane64, Mixed.headChannels), (Scan.states, Mixed.states), (Scan.tap, [Mixed.tap]),
    (Scan.which, [Mixed.either]), (E.entry, Mixed.latent), (E.neuron, Mixed.pickedNeurons), (E.band, Mixed.sharedNeurons.take 3),
    (Experts.inch, Mixed.sharedNeurons.drop 3), (Experts.turn, Mixed.turns.drop 2),
    (tenant, Mixed.tenants.rows ++ Mixed.tenants.columns), (E.member, bif own then [owner, Mixed.member] else Mixed.pool)]
theorem sizes (ok : Mixed.supported) : (Bfloat.supported ∧ (Z).bound = false ∧ 0 < (Z).layers) ∧
    (0 < (S).groups ∧ 0 < (S).scan.members ∧ (S).scan.members < 256) ∧ (S).experts.ok ∧ 128 ∣ (S).pool ∧ 128 ∣ (S).shared := by
  obtain ⟨a, b, c, d, e, f⟩ := of_decide_eq_true ok; have d := of_decide_eq_true d
  exact ⟨⟨a, by simpa using b, c⟩, ⟨d.1, d.2.1, (Nat.div_le_self ..).trans_lt d.2.2.2⟩, e, by simp_all⟩
theorem mix_valid (ok : Mixed.supported) (own) : (mixDict own).Valid := by
  obtain ⟨⟨a, -, l⟩, k, e, p, s⟩ := sizes ok
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, c, z, -⟩ := of_decide_eq_true a
  refine ⟨.of_map Var.name (show List.Nodup [6, 7, 15, 18, 110, 111, 112, 113, 114, 115, 144, 145, 146, 149, 148, 150, 140] by simp), ?_, ?_, ?_⟩
  · refine .of_map (·.name) ?_
    cases own <;> simp only [mixDict, Dict.axes, Bfloat.heads, Mixed.members, Mixed.headChannels, Mixed.states, Mixed.latent, Mixed.pickedNeurons,
      Mixed.sharedNeurons, Mixed.turns, Mixed.tenants, Mixed.pool, Mixed.group, Mixed.member, channels, splitAxis, owner, cardAxis, axis, cond,
      List.mapIdx_cons, List.mapIdx_nil, List.foldr, List.map, List.take, List.drop, List.flatMap_cons, List.flatMap_nil, List.cons_append,
      List.nil_append] <;> decide +kernel
  · cases own <;> simp only [mixDict, Dict.axes, Bfloat.heads, Mixed.members, Mixed.headChannels, Mixed.states, Mixed.latent, Mixed.pickedNeurons,
      Mixed.sharedNeurons, Mixed.turns, Mixed.tenants, Mixed.pool, channels, splitAxis, cond, List.mapIdx_cons, List.mapIdx_nil, List.foldr,
      List.take, List.drop, Bare, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.forall_mem_cons] <;>
      repeat' first | constructor | exact nofun
  have last : volume (Mixed.sharedNeurons.drop 3) = 32 := by
    simp [Mixed.sharedNeurons, splitAxis, axis, largestDivisor_eq (Nat.dvd_trans (by decide : 32 ∣ 128) s)]
  have band : volume (Mixed.sharedNeurons.take 3) * 32 = (S).shared := by
    rw [← last, ← Direct.volume_append, List.take_append_drop]; exact volume_splitAxis (by simp)
  have turn : volume (Mixed.turns.drop 2) = 32 := by decide +kernel
  have x : M.cards * ((S).pool / M.cards) = (S).pool := Nat.mul_div_cancel' (c ▸ Nat.dvd_trans (by decide : 8 ∣ 128) p)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at z
  have m : 0 < (S).heads / (S).groups := k.2.1
  simp only [Experts.ok, Sizes.experts] at e
  cases own <;> simp only [mixDict, List.forall_mem_cons, cond, last, turn] <;>
    simp [Bfloat.heads, Mixed.members, Mixed.headChannels, Mixed.states, Mixed.latent, Mixed.pickedNeurons, Mixed.tenants, Mixed.pool, Mixed.group,
      Mixed.member, Mixed.tap, Mixed.either, channels, volume_splitAxis, owner, cardAxis, axis, Outline.cards, Outline.layers, x, roundUp, ceilDiv,
      Bfloat.quantity, Bfloat.piece, Sizes.bits, Sizes.scan, Sizes.experts, Scan.members] <;> simp only [c] <;> omega
variable [Setting] (Y : Bf16.Whole) (given : Atom.V → Prop) (L : Beside) (weight : String → Atom.V)
/-- The worlds have the further weights too. -/
structure MixLies : Prop extends Lies Y given L weight where
  mixed : Mixed.supported
  more : ∀ i < (Z).layers, ∀ q ∈ further, Weighs given L (mixDict (held q.1)) (weight s!"layer{i}/{q.1}") i q.1 q.2
  bits : Weighs given L (mixDict false) (weight "all/tenants") 0 "all/tenants" (each [tenant])
end Readable.Format
