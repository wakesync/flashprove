-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The parts of the format of layers with several kinds. -/
import Mixed.FormatWords
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Format
open Direct Direct.Once Finset Function KL KL.Spec KL.Nemotron Model
open KL.Bf16 hiding numbers
open KL.Bf16.Mix
open KL.Ends.Model (is)
local notation "cnt" => Bf16.Whole.counted
local macro "nth " n:num : term => `(List.mem_of_getElem? (i := $n) rfl)
section
variable [Setting] [M : Bfloat] {given : Atom.V → Prop} {L : Beside} {D E : Dict} {a b : Tensor.V} {g : Spec.Ex} {A : Axes} {i n : ℕ} {vs : List Var}
theorem Sees.wider (x : Sees L E a g) (s : E ⊆ D) : Sees L D a g := ⟨x.1, fun θ W l η e m => x.2 θ W l η e (m.mono s)⟩
namespace Fixed
theorem int {z : ℤ} : Fixed given z := ⟨fun _ _ => z, fun _ => .intCast, fun _ _ _ _ _ => rfl⟩
theorem sub (x : Fixed given a) (y : Fixed given b) : Fixed given (a - b) := let ⟨f, h, s⟩ := x; let ⟨f', h', s'⟩ := y
  ⟨fun θ η => f θ η - f' θ η, fun θ => (h θ).sub (h' θ), fun x p _ _ e => by simp only [s x p _ _ e, s' x p _ _ e]⟩
theorem mul (x : Fixed given a) (y : Fixed given b) : Fixed given (a * b) := let ⟨f, h, s⟩ := x; let ⟨f', h', s'⟩ := y
  ⟨fun θ η => f θ η * f' θ η, fun θ => (h θ).mul (h' θ), fun x p _ _ e => by simp only [s x p _ _ e, s' x p _ _ e]⟩
theorem summed (x : Fixed given a) (p : Proper A) : Fixed given (Tensor.summed.V a A) := let ⟨f, h, s⟩ := x
  ⟨fun θ => sumOn A (f θ), fun θ => (h θ).summed p.1 p.2.1, fun x p _ _ e => by simp only [s x p _ _ e]⟩
end Fixed
theorem makes_fixed {values} (b : Bare A) (s : ∀ θ W, L θ W → ∀ η e, Match D η e → index A η < volume A → values.length = volume A →
    values.getD (index A η) 0 = g.val W e) : Makes (numbers.V A values) fun y => Sees L D y g ∧ Fixed given y := (makes_numbers' b).mono fun _ k =>
  ⟨.of k.1.2 fun θ W l η e m => congrArg _ (s θ W l η e m (index_lt m.range k.1.proper.volume_pos) k.2), _, k.1.2, fun _ _ _ _ _ => rfl⟩
variable (U : D.Valid) (s : Sees L D a g) (f : Fixed given a) {room : ℤ} (e : (limbsFor room).size = n) (out : ∀ v ∈ vs, v.name ≠ 26)
  (r : ∀ W u u', (∀ v ∈ vs, u v = u' v) → g.val W u = g.val W u')
include U s f e out r
theorem Tells.notNegative {key} : Tells given L (notNegative.V a room) (fun _ => True) [⟨.cell, i, key⟩] (Spec.room ⟨.cell, i, key⟩ vs n g).Hold := by
  obtain ⟨f, has, fixed⟩ := f; subst e
  refine Tells.of (u := f) (C := fun z => ∀ η, InRange η → Once.Spelled (limbsFor room).size (z η)) (fun x p s => (Adds.notNegative (f := id) has x p s).mono fun _ k => ⟨trivial, k.2⟩) fixed fun θ => ?_
  replace s W l η u (m : Match D η u) : f θ η = g.val W u := ((has θ).2 η m.range).symm.trans (s.2 θ W l η u m)
  refine ⟨fun c => ?_, fun W l c η q => let ⟨u, m⟩ := U.env q; (s W l η u m ▸ room_has c out m.ok :)⟩
  classical
  refine (fill_room' key vs _ (fun l => if h : ∃ η u, Match D η u ∧ vs.map u = l then f θ h.choose else 0) fun l _ => ?_).mono
    (by rintro ⟨_, _, _⟩ ⟨a, b, m⟩; simp_all) fun W z l => z g fun u o => ?_
  · split_ifs with h; exacts [c _ h.choose_spec.choose_spec.1.range, ⟨0, le_rfl, by have := pow_pos (show (0 : ℤ) < 128 by norm_num) (limbsFor room).size; omega, by simp⟩]
  obtain ⟨η, m⟩ := U.place o; have h : ∃ η w, Match D η w ∧ vs.map w = vs.map u := ⟨η, u, m, rfl⟩
  obtain ⟨w, m, e⟩ := h.choose_spec
  rw [dif_pos h, s W l _ _ m, r W w u (List.map_inj_left.1 e)]
theorem Tells.between {least most : ℤ} {k k' g₀ g₁} (low : ∀ W u, g₀.val W u = g.val W u - least) (high : ∀ W u, g₁.val W u = most - g.val W u) :
    Tells given L (between.V a least most room) (fun _ => True) [⟨.cell, i, k⟩, ⟨.cell, i, k'⟩]
      fun W => (Spec.room ⟨.cell, i, k⟩ vs n g₀).Hold W ∧ (Spec.room ⟨.cell, i, k'⟩ vs n g₁).Hold W :=
  (notNegative U ((s.sub .int).congr (by simp [low])) (f.sub .int) e out fun W u u' z => by rw [low, low, r W u u' z]).bind fun _ _ =>
    notNegative U ((Sees.int.sub s).congr (by simp [high])) (Fixed.int.sub f) e out fun W u u' z => by rw [high, high, r W u u' z]
end
variable [Setting] [M : Mixed] {Y : Bf16.Whole} {given : Atom.V → Prop} {L L' : Beside} {weight : String → Atom.V} {i : ℕ} {W : Spec.World}
local notation "Z" => Bfloat.frame
local notation "S" => Mixed.sizes
local notation "D" => mixDict false
def spanOf (key : String) : ℤ × ℤ × ℕ := if key = "scan_rate" then (-128, 128, 20) else if key = "scan_numbers" then (0, (S).scan.frame.width, 64)
  else if key = "awake" then (0, 1, 0) else Experts.span key
def Kept (i : ℕ) (key : String) (W : Spec.World) : Prop :=
  ∀ q ∈ further, q.1 = key → Among.Holds ⟨i, q.1, q.2, (spanOf q.1).1, (spanOf q.1).2.1, (spanOf q.1).2.2⟩ W.weights
def furtherKeys := ["awake", "scan_x", "scan_bc", "scan_z", "scan_step", "scan_out", "scan_gain", "scan_x_taps", "scan_x_bias", "scan_bc_taps",
  "scan_bc_bias", "scan_bias", "scan_skip", "scan_rate", "scan_numbers", "sorter", "latent_in", "shared_up", "picked_up", "shared_down",
  "picked_down", "latent_out", "bonus", "live", "scale", "lift", "latent_gain", "shared_gain"]
omit [Setting] in
theorem kept_iff : (∀ q ∈ ((S).plan Z).bits i :: ((S).plan Z).parts.flatMap (·.sets i), q.Holds W.weights) ↔ ∀ key ∈ furtherKeys, Kept i key W := by
  have : ((S).plan Z).bits i :: ((S).plan Z).parts.flatMap (·.sets i) =
      further.map fun q => ⟨i, q.1, q.2, (spanOf q.1).1, (spanOf q.1).2.1, (spanOf q.1).2.2⟩ := by
    simp [further, Sizes.plan, Plan.bits, Part.sets, Scan.part, Experts.part, Scan.shapes, Scan.matrices, Experts.shapes, spanOf, Experts.span]
  rw [this, List.forall_mem_map, show furtherKeys = further.map (·.1) from rfl, List.forall_mem_map]
  exact ⟨fun h _ _ q m _ => h q m, fun h q m => h q m q m rfl⟩
namespace MixLies
variable (H : MixLies Y given L weight)
include H
theorem mono (s : ∀ θ W, L' θ W → L θ W) : MixLies Y given L' weight :=
  ⟨H.1.mono s, H.mixed, fun i a q m => (H.more i a q m).mono s, H.bits.mono s⟩
variable (hi : i < (Z).layers)
include hi
theorem state {key ixs set} (u) (m : (key, ixs) ∈ further) {own} (o : held key = own := by rfl)
    (e : set = spanOf key ∧ set.2.2 = u := by simp [spanOf, Experts.span, setOf]) :
    Tells given L (state.V weight s!"layer{i}" key 0 set) (fun a => Sees L (mixDict own) a (cnt i key ixs u) ∧ Fixed given a) [] (Kept i key) :=
  have n : (further.map (·.1)).Nodup := (show furtherKeys.Nodup by decide)
  o ▸ e.2 ▸ ((H.more i hi _ m).state (mix_valid H.mixed _)).congr fun W => e.1 ▸
    ⟨fun h q u c => by rwa [List.inj_on_of_nodup_map n u m c], fun h => h _ m rfl⟩
omit [Setting] H hi M in
theorem limbs_size {n : ℕ} (h : 0 < n) : (limbsFor n).size = (n.size + 6) / 7 := by
  rw [limbsFor, Int.toNat_natCast, max_eq_left (Nat.size_pos.2 h)]; rfl
theorem norm : Tells given L (normWords.V weight s!"layer{i}" "scan_numbers" (S).scan.frame.width)
    (fun a => Sees L D a (Frame.normTotals (i, "scan_numbers")) ∧ Fixed given a) [⟨.cell, i, "scan_numbers/limbs0"⟩, ⟨.cell, i, "scan_numbers/limbs1"⟩]
    fun W => Kept i "scan_numbers" W ∧ ((S).scan.near.normOnce i "scan_numbers").Hold W := by
  have U := mix_valid H.mixed false; have k := (sizes H.mixed).2.1; have p := proper U (nth 3)
  let g := Frame.normTotals (i, "scan_numbers") - (.num (2 ^ 64) * is Bf16.number 0 + is Bf16.number 1); let most := ((S).scan.frame.width - 1) * 2 ^ 64
  have e : (((S).scan.frame.width : ℤ) - 1) * 2 ^ 64 = most := by simp only [most, Scan.frame]; omega
  refine Tells.congr ((H.state hi 64 (nth 14) (own := false)).bind fun _ x => Tells.made (makes_fixed (proper U (nth 2)).2.1 ?_)
    fun _ y => (Tells.between (g := g) (n := (most.size + 6) / 7) (g₀ := g) (g₁ := .num most - g) U ((x.1.summed U (nth 3)).sub y.1) ((x.2.summed p).sub y.2) ?_
      (vs := [(S).scan.near.B.card, Bf16.number]) (by simp) ?_ (by simp) fun _ _ => by rw [e, Ex.val_sub, Ex.val_num]).bind fun _ _ => .pure ⟨x.1.summed U (nth 3), x.2.summed p⟩)
    (fun W => by rw [and_true, Whole.normOnce, hold_all]; simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; rfl) rfl
  · intro _ _ _ η e m lt _; rw [← m.get (nth 2)] at *; change _ < 2 at lt; simp; interval_cases e Bf16.number <;> simp
  · rw [e, sub_zero]; exact limbs_size (by simp only [most, Scan.frame]; omega)
  · intro W u u' z; simp [g, Frame.normTotals, Whole.counted, z Bf16.number (nth 1)]
theorem furtherWords : Tells given L (furtherWords.V weight s!"layer{i}") (fun _ => True)
    (["scan_rate/limbs0", "scan_rate/limbs1", "scan_numbers/limbs0", "scan_numbers/limbs1", "scan_numbers/limbs2"].map (⟨.cell, i, ·⟩))
    fun W => (∀ key ∈ ["scan_rate", "scan_numbers", "live", "scale", "lift"], Kept i key W) ∧ ((S).scan.once i).Hold W ∧ ((S).experts.once i).Hold W := by
  have U := mix_valid H.mixed false; obtain ⟨-, k, E, -⟩ := sizes H.mixed; have p := proper U (nth 3)
  have w : volume (Mixed.members ++ Mixed.headChannels) = (S).scan.frame.width := by
    rw [Direct.volume_append, Mixed.members, Mixed.headChannels, volume_splitAxis (by simp), volume_splitAxis (by simp)]; rfl
  have turn {η e} (m : Match D η e) : index (Mixed.turns.drop 2) η = e Experts.turn ∧ e Experts.turn < 32 := ⟨(m.get (nth 14)).symm, Nat.lt_succ_of_le (m.ok _)⟩
  have limbs : (limbsFor ((S).scan.frame.width * 2 ^ 84)).size = (((S).scan.frame.width * 2 ^ 84).size + 6) / 7 := by
    rw [show ((S).scan.frame.width : ℤ) * 2 ^ 84 = ((S).scan.frame.width * 2 ^ 84 : ℕ) by omega]; exact limbs_size (by simp only [Scan.frame]; omega)
  let a := Ex.sum Bf16.piece (cnt i "scan_rate" (each ((S).scan.heads' ++ [Bf16.piece])) 20)
  unfold Format.furtherWords.V; dsimp only; rw [w]
  apply Tells.congr
  · apply (H.state hi 20 (nth 13) (own := false)).bind; intro _ x
    apply (Tells.between (i := i) (g := a) (n := 5) (g₀ := a + .num (2 ^ 27)) (g₁ := .num (2 ^ 27) - a) (k := "scan_rate/limbs0") (k' := "scan_rate/limbs1") U
      (x.1.summed U (nth 3)) (x.2.summed p) (by decide +kernel) (vs := (S).scan.heads') (by simp [Scan.heads'])
      (fun W u u' z => by simp [a, Whole.counted, Scan.heads', z _ (nth 0), z _ (nth 1)]) (by simp) (by simp)).bind; intro _ _
    apply (H.norm hi).bind; intro _ t
    apply Tells.made (makes_fixed (L := L) (given := given) (g := (is Scan.which 0 - is Scan.which 1) * is Bf16.number 0 + .num (2 ^ 20) * is Scan.which 1 * is Bf16.number 1)
      (List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, (proper U (nth 2)).2.1⟩) fun _ _ _ η e (m : Match D η e) _ _ => by
        have a := m.get (nth 9); have b := m.get (nth 2); have := m.ok Scan.which; have := m.ok Bf16.number
        rw [index, ← b, ← index_one (η := η), ← a]; simp [Bfloat.quantity, axis] at *; interval_cases e Scan.which <;> interval_cases e Bf16.number <;> simp); intro _ y
    apply (Tells.notNegative (key := "scan_numbers/limbs2") (i := i) U ((y.1.mul t.1).summed U (nth 2))
      ((y.2.mul t.2).summed (proper U (nth 2))) limbs (vs := [(S).scan.near.B.card, Scan.which]) (by simp)
      fun W u u' z => by simp [Frame.normTotals, Whole.counted, z _ (nth 1)]).bind; intro _ _
    apply (Tells.rule U ((t.1.first U (h := .«sum» Bf16.piece (cnt i "scan_numbers" [.num 0, .on [Bf16.piece]] 64)) (nth 2) (by simp [Frame.normTotals, Whole.counted])).sub
      (Sees.of (g := .num (2 ^ 64 * (S).scan.frame.width)) (fun _ => .natCast) (by simp [mul_comm])))).bind; intro _ _
    apply (H.state hi 0 (nth 23) (own := false)).bind; intro _ x
    rw [leading.V, bind_assoc]
    apply Tells.made (makes_seen (L := L) (g := .upTo 32 fun j => .num (2 * j + 1) * is Experts.turn j) (proper U (nth 14)).2.1
      fun _ _ _ η e m _ _ => by obtain ⟨a, b⟩ := turn m; rw [a]; simp [b, add_comm]); intro _ y
    apply (Tells.rule U (((y.mul x.1).summed U (nth 14)).sub ((x.1.summed U (nth 14)).mul (x.1.summed U (nth 14))))).bind; intro _ _
    apply Tells.made (makes_seen (L := L) (g := .upTo 32 fun j => .num ((if j = 0 then 1 else 0) - if (S).experts.chosen ≤ j then 1 else 0) * is Experts.turn j)
      (proper U (nth 14)).2.1 fun _ _ _ η e m _ _ => by
        obtain ⟨a, b⟩ := turn m; have : 0 < (S).chosen := E.1.1
        rw [a]; simp [b, Mixed.pick, axis, Sizes.experts]; split_ifs <;> omega); intro _ y
    apply (Tells.rule U (((y.mul x.1).summed U (nth 14)).sub .nat)).bind; intro _ _
    apply (H.state hi 64 (nth 24) (own := false)).bind; intro _ y
    apply (Tells.rule U (y.1.sub (x.1.mul (y.1.first U (h := cnt i "scale" [.num 0] 64) (nth 14) (by simp [Whole.counted]))))).bind; intro _ _
    apply (H.state hi 64 (nth 25) (own := false)).bind; intro _ y
    exact Tells.rule U (y.1.sub (y.1.first U (h := cnt i "lift" [.num 0] 64) (nth 13) (by simp [Whole.counted])))
  swap; · rfl
  intro W
  simp only [Scan.once, Experts.once, hold_all, hold_iff, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun ⟨a, ⟨b, c⟩, ⟨d, e⟩, f, g, h, i, j, k, l, m, n⟩ => ⟨⟨a, d, h, k, m⟩, ⟨e, b, c, f, g⟩, i, j, l, n⟩,
    fun ⟨⟨a, d, h, k, m⟩, ⟨e, b, c, f, g⟩, i, j, l, n⟩ => ⟨a, ⟨b, c⟩, ⟨d, e⟩, f, g, h, i, j, k, l, m, n⟩⟩
end MixLies
end Readable.Format
