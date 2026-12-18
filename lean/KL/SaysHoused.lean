-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysHoused.lean: what the one-time rules of the frame with all kinds give the model in it. -/
import KL.SaysBlend
set_option exponentiation.threshold 900
namespace KL.Says.Blend
open Finset Function Bf16 Bf16.Mix Spec KL.Ends Nemotron
variable {W : World}
/-- The indices are free, and l is among them. -/
def Spans (ixs : List Ix) (l : List ℕ) : Prop := (ixVars ixs).Nodup ∧ (∀ x ∈ ixs, x matches .on _) ∧ List.Forall₂ (· ≤ ·) l (ixs.map Ix.top)
theorem vacant {n} {H : Home} (lt : H.bit < n) (small : ∀ n l, 2 * |W n l| < prime) (bit : (bitsOf n).Holds W.weights) (once : ∀ e, Ok e → ∀ a ∈ H.once, prime ∣ a.val W e)
    (out : Bf16.numbers W.weights 0 "all/tenants" [H.bit] = 1 ↔ H.other) {key ixs l} (m : (key, ixs) ∈ H.reads) (k : ∀ j ≤ 3, Spans (ixs ++ [.on [Axis.limb 4]]) (l ++ [j])) : Bf16.numbers W.weights H.layer key l = 0 := by
  obtain ⟨x, a, b, c⟩ := counted_val bit (ok_zero.update (v := ⟨n - 1, 150⟩) (Nat.le_sub_one_of_lt lt)) (by simp [bitsOf])
  replace c (e) : (Whole.counted 0 "all/tenants" [.num H.bit] 0).val W e ≡ x [ZMOD prime] := by convert c using 1; simp [Whole.counted, Ex.val_upTo, bitsOf]
  simp [bitsOf] at a b; rw [a, Int.cast_eq_one] at out
  have one (e) : (H.vacant (Whole.counted 0 "all/tenants" [.num H.bit] 0)).val W e ≡ 1 [ZMOD prime] := by
    unfold Home.vacant; split <;> rename_i y; · exact out.2 y ▸ c e
    obtain rfl : x = 0 := by have := mt out.1 y; omega
    rw [Ex.val_sub]; exact ((Int.ModEq.refl 1).sub (c e) :)
  refine div_eq_zero_iff.2 (.inl (Int.cast_eq_zero.2 (sum_eq_zero fun j u => mul_eq_zero_of_right _ ?_)))
  obtain ⟨p, q, r⟩ := k j (Nat.le_of_lt_succ (mem_range.1 u)); obtain ⟨e, o, v⟩ := exists_vals p q r
  have := once e o _ (List.mem_map_of_mem m); rw [Ex.val_mul] at this
  exact eq_of_small (by simpa [Home.read, v, World.weights] using Int.modEq_zero_iff_dvd.1 (((one e).mul_right _).symm.trans (Int.modEq_zero_iff_dvd.2 this))) (small ..) (by simp)
variable {X : Bf16.Whole} {S : Sizes} {w : Tensors}
theorem housed (F : (S.core X.Z).Format X w) (ok : X.Z.ok X.B ∧ S.scan.ok ∧ S.experts.ok) (thin : X.Z.narrow) (lone : ∀ i, X.Z.hidden i = 0) {i} (hi : i < X.Z.layers) (named : Named X S w i) : Housed X S w i (Bf16.numbers w i) := by
  replace F := Core.unpinned F; have G := Core.unhoused F; have fit := (Plan.fits (K := S.plan X.Z) ⟨ok.1, List.forall_mem_singleton.2 (Scan.forced ok.2.1), List.forall_mem_singleton.2 (Experts.forced ok.2.2)⟩ G hi fun _ _ _ _ => rfl).2 _ (.tail _ (.head _))
  obtain ⟨sets, W, D, rfl, R⟩ := F; have mem := List.mem_range.2 hi
  obtain ⟨n, cut, dead⟩ := G.frame.live thin ok.1 (D.mono fun _ m => .tail _ (List.mem_append_right _ ((List.mem_append.1 m).elim (List.mem_append_left _) fun m => List.mem_append_right _ (List.mem_append_left _ m)))) ((R.of_all (.head _)).of_all (by simp))
  obtain rfl : Strict.width X W.weights = n := by rw [Strict.width, if_pos thin, Floats.held, (cut.norms _ _ (.inr ⟨rfl, rfl⟩)).1, Nat.ceil_natCast, min_eq_left cut.within.2]
  replace R := R.of_all (.tail _ (.head _))
  have empty (H) (m) (lt : H.bit < Sizes.bits X.Z) := @vacant W _ H lt D.1 (sets _ (List.mem_append_right _ (.head _))) fun e o =>
    List.forall_mem_flatMap.1 (R.of_all (.tail _ (.head _)) e o).zero H (List.mem_flatMap.2 ⟨i, mem, m⟩)
  have set {P : Mix.Part} (m : P ∈ (S.plan X.Z).parts) {q} (k : q ∈ P.shapes) := G.1 _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, mem, .tail _ (List.mem_flatMap.2 ⟨P, m, List.mem_map_of_mem k⟩)⟩))
  replace R r m : Spec.Rules.Hold r W := (R.of_all (.head _)).of_all (List.mem_flatMap.2 ⟨i, mem, m⟩)
  have past {key ixs d l} (h : Among.Holds { layer := i, key, ixs := .on [X.Z.d] :: ixs } W.weights) (m : (key, .on [X.Z.d] :: ixs) ∈ (S.plan X.Z).parts.flatMap (·.adding)) (far : Strict.width X W.weights ≤ d)
      (k : Spans (.on [X.Z.d] :: ixs) (d :: l)) : Bf16.numbers W.weights i key (d :: l) = 0 := by
    obtain ⟨e, o, v⟩ := exists_vals k.1 k.2.1 k.2.2; obtain ⟨y, a, -, c⟩ := counted_val h o le_rfl
    have z := (R _ (.head _) e o).zero _ (by rw [Plan.narrowed, if_pos (by exact thin)]; exact List.mem_map_of_mem m)
    erw [Ex.val_mul, Ex.val_sub, dead e o (far.trans_eq (by simpa using (List.cons.inj v).1.symm)), Ex.val_one, sub_zero, one_mul] at z
    simpa [h.zero o a (by simpa using z.add c.dvd), v] using a
  obtain ⟨a₁, a₂, a₃, a₄⟩ := of_decide_eq_true ok.2.1; have b := ok.2.2; have bits : 2 * i + 1 < Sizes.bits X.Z := by unfold Sizes.bits; omega
  simp only [Scan.members, Sizes.scan, Experts.ok, Sizes.experts] at a₁ a₂ a₃ a₄ b
  refine ⟨?_, fun d hd => ?_, fun d far hd => ⟨fun g hg c hc => past (set (.head _) (q := ("scan_out", .on [X.Z.d] :: S.scan.channels)) (by simp [Scan.part, Scan.shapes, Scan.matrices])) (.head _) far ?_,
    fun l hl => past (set (.tail _ (.head _)) (q := ("latent_out", each [X.Z.d, S.experts.entry])) (by simp [Experts.part, Experts.shapes])) (.tail _ (.head _)) far ?_, fun l hl => past (set (.tail _ (.head _)) (q := ("shared_down", .on [X.Z.d] :: S.experts.fellows)) (by simp [Experts.part, Experts.shapes])) (.tail _ (.tail _ (.head _))) far ?_⟩, ?_, (fit.count ok.2.2).1, lone i, named⟩
  on_goal 6 =>
    have : S.heads / S.groups ≤ S.heads := Nat.div_le_self ..
    obtain ⟨x, a, le, c⟩ := Whole.totals_val (X := S.scan.near) (i := i) (key := "scan_numbers") (by show S.heads / S.groups * 64 < _; omega) (set (.head _) (q := ("scan_numbers", each [number, piece])) (by simp [Scan.part, Scan.shapes])) ok_zero
    have z := ((R _ (.tail _ (.head _))).of_all (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) _ ok_zero).zero _ (.head _)
    rw [Ex.val_sub, Ex.val_num, show (Ex.sum piece _).val W _ = (Frame.normTotals (i, "scan_numbers")).val W fun _ => 0 by simp [Frame.normTotals, Whole.counted, Ex.val_upTo], show S.scan.frame.width = S.heads / S.groups * 64 from rfl] at z
    rw [abs_le] at le; have := zero_of_le (z.add c.dvd) (by omega) (by omega)
    rw [Floats.held, a, show x = 2 ^ 64 * (S.heads / S.groups * 64 : ℕ) by omega]; generalize S.heads / S.groups * 64 = y; push_cast; ring
  on_goal 1 => split <;> rename_i u; refine fun g hg c hc d hd => empty _ (.tail _ (.head _)) (Nat.lt_of_succ_lt bits) (iff_of_true u rfl) (ixs := S.scan.channels ++ each [X.Z.d]) ?_ fun j hj => ?_
  on_goal 3 => refine fun h hh => empty _ (.head _) (Nat.lt_of_succ_lt bits) (iff_of_false u nofun) (ixs := each [X.Z.head]) ?_ fun j hj => ?_
  on_goal 5 =>
    split <;> rename_i u
    refine ⟨fun l hl => empty _ (.tail _ (.tail _ (.tail _ (.head _)))) bits (iff_of_true u rfl) (ixs := S.experts.fellows ++ each [X.Z.d]) ?_ fun j hj => ?_,
      fun e he l hl k hk => empty _ (.tail _ (.tail _ (.tail _ (.head _)))) bits (iff_of_true u rfl) (ixs := each [S.experts.member, S.experts.entry, S.experts.neuron]) ?_ fun j hj => ?_⟩
  on_goal 9 => refine fun l hl => ⟨empty _ (.tail _ (.tail _ (.head _))) bits (iff_of_false u nofun) (ixs := each [X.Z.neuron, X.Z.d]) ?_ fun j hj => ?_,
    fun e he => empty _ (.tail _ (.tail _ (.head _))) bits (iff_of_false u nofun) (ixs := each [X.Z.expert, X.Z.d, X.Z.neuron]) ?_ fun j hj => ?_⟩
  all_goals first
    | (simp [Plan.shapes, Bf16.shapes, lone, Sizes.plan, Scan.part, Scan.shapes, Scan.matrices, Experts.part, Experts.shapes]; done)
    | (simp [Spans, ixVars, each, Ix.top, Scan.channels, Experts.fellows, Scan.group, Scan.member, Scan.lane64, Experts.band, Experts.inch, Experts.member, Experts.entry, Mix.Experts.neuron, Frame.d, Frame.head, Frame.neuron, Frame.expert, Axis.limb, Scan.members, Sizes.scan, Sizes.experts]; omega)
/-- **On the filled weights**, for frames by kinds too. -/
theorem housed_laid (F : (S.laid X.Z).Format X w) (ok : X.Z.ok X.B ∧ S.scan.ok ∧ S.experts.ok) (few : X.Z.mix ≠ [] → S.ok X.Z X.B) (thin : X.Z.narrow) (lone : ∀ i, X.Z.hidden i = 0) {i} (hi : i < X.Z.layers) :
    Housed X S (S.filled X.Z w) i (Bf16.numbers (S.filled X.Z w) i) := housed (Sizes.whole few F) ok thin lone hi (Sizes.named few w hi)
end KL.Says.Blend
