-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The windows of a scan on requests within a slot. -/
import Direct.MenuMambaScan
import KL.MambaSums
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct.Mamba
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid Function Finset
open KL.Super.Hybrid (head more)
open KL.Super.Hybrid.MambaRules (upper)
open KL.Super.MambaRules (high)
open Nemotron (tok cell)
open Nemotron.Axis (keyspan)
open Scan (windowAt)
variable [Setting] [M : Outline] [Hybrid.Bounds] [Super.Hybrid.Shape] [S : Scene] [C : Classy S.B] [G : Geo]
instance : Stands high [axis "high_span" 32] 69 := stands
abbrev nearKeys (B : Batch) : Dict := [(keyspan B, [keySpan]), (Nemotron.Axis.key, [Model.key])]
variable (i : ℕ) {K : Masks} {Z : Zone} [Zn Z] {x : Both} {η : Place} {e : Env} {hots : List Tensor.V} {D : Dict}
abbrev marksCell : Spec.Cell := S.marksAt i (.on [Super.Axis.edge]) (.on [Nemotron.Axis.mark])
/-- The one-hots are the planes of the marks. -/
def Hots (Z : Zone) (x : Both) (hots : List Tensor.V) : Prop :=
  List.Forall₂ (fun a k => Zoned Z x (onHeads [edgeD, markD]) a (((marksCell i).plane k).val x.W)) hots (List.range edgeDigits.length)
def markedBy (k n : ℕ) (z : Spec.Ex) : Spec.Ex := .sum Nemotron.Axis.mark ((S.marksAt i (.num k) (.on [Nemotron.Axis.mark])).plane n * z)
def nearAhead (k : ℕ) : Spec.Ex := let at' (n name v) := markedBy i k n (KL.Mamba.known name [[v], [Nemotron.Axis.mark]])
  if more S.B = 0 then at' 0 "super/less_mark" (keyspan S.B) + at' 0 "super/same_mark" (keyspan S.B) * at' 1 "mamba/less" Nemotron.Axis.key
  else .sums [upper S.B, high] (.tie (var (keyspan S.B)) (radix [upper S.B, high]) * (at' 0 "super/less_upper" (upper S.B) +
    at' 0 "super/same_upper" (upper S.B) * at' 1 "mamba/less" high + at' 0 "super/same_upper" (upper S.B) * at' 1 "super/same_high" high * at' 2 "mamba/less" Nemotron.Axis.key))
variable {i}
theorem digit_by {a n c A own k z} {p : ℕ → ℕ → Bool} (ha : Zoned Z x (onHeads [edgeD, markD]) a (((marksCell i).plane k).val x.W))
    (V : Dict.Valid ([markD] ++ D)) (sub : onHeads [edgeD] ⊆ D) (m : Match D η e) (iz : Z.In D η)
    (d : ∀ ξ ε, Match ([markD] ++ D) ξ ε → z.val x.W ε = if p own[index A ξ]! (ε Nemotron.Axis.mark) then 1 else 0) :
    Scan.Digit.by x.θ η (a, n, c, A, own) p = (markedBy i (e Super.Axis.edge) k z).val x.W e := by
  refine (m.sumOn' V (g := fun e => ((marksCell i).plane k).val x.W e * z.val x.W e) fun ξ ε y w => ?_).trans ?_
  · have j := In.append (KindZone.all ([mark] ++ [])) iz V w
    have o : onHeads [edgeD, markD] ⊆ [markD] ++ D := fun q m => by have := @sub q; simp only [List.cons_append, List.nil_append, List.mem_cons] at *; tauto
    have b := y.get (.head _); rw [index_one] at b
    rw [ha.1.2 ξ ε (y.mono o) (j.mono o), d ξ ε y, ← b, Scan.truth, Int.cast_mul]; simp
  · refine congrArg _ (sum_congr rfl fun b hb => ?_)
    simp [summed, Cell.bits, Scene.marksAt, update_of_ne (show Super.Axis.edge ≠ Nemotron.Axis.mark by decide)]
theorem digit_near (u name) {a n c k v} {p : ℕ → ℕ → Bool} (ha : Zoned Z x (onHeads [edgeD, markD]) a (((marksCell i).plane k).val x.W))
    (V : Dict.Valid ([markD] ++ D)) (sub : (u, [v]) :: onHeads [edgeD] ⊆ D) (m : Match D η e) (iz : Z.In D η)
    (d : ∀ a ≤ u.top, ∀ b ≤ 31, x.W ⟨.data, 0, name⟩ [a, b] = if p a b then 1 else 0) :
    Scan.Digit.by x.θ η (a, n, c, [v], List.range v.size) p = (markedBy i (e Super.Axis.edge) k (KL.Mamba.known name [[u], [Nemotron.Axis.mark]])).val x.W e :=
  digit_by ha V (fun _ m => sub (.tail _ m)) m iz fun ξ ε y => by
    have a := y.same _ (List.mem_append_right _ (sub (.head _))); have := y.ok u
    simp only [volume_cons, volume_nil, mul_one] at a
    simp [KL.Mamba.known, d _ this _ (y.ok Nemotron.Axis.mark), ← a.1, a.2, Nat.lt_succ_of_le this]
theorem markedBy_away {v : Var} {k n z} (h : v.name ∉ [0, 1, 2, 3, 4, 5, 8, 9, 10, 14, 210, 211, 212]) (o : v ∉ z.free) : v ∉ (markedBy i k n z).free := by
  have := (away (v := v) (by simp_all) (fs := [head]) (by simp)).1
  simp only [markedBy, Scene.marksAt, Scene.heads, Free.inSum, Free.mul, Free.plane, Free.append, Free.num, Free.on, Free.nil, List.mem_append]
  have : v ≠ Nemotron.Axis.mark := by rintro rfl; simp at h
  simp [*]
theorem nearAhead_away {v : Var} {k} (h : v.name ∉ [0, 1, 2, 3, 4, 5, 8, 9, 10, 14, 68, 69, 210, 211, 212]) : v ∉ (nearAhead i k).free := by
  have n (u : Var) (m : u.name ∈ [4, 5, 14, 68, 69] := by simp) : v ≠ u := by rintro rfl; revert m h; simp; omega
  have a (j name u) (m : u.name ∈ [4, 5, 14, 68, 69] := by simp) := markedBy_away (i := i) (v := v) (k := k) (n := j) (z := KL.Mamba.known name [[u], [Nemotron.Axis.mark]])
    (by simp_all) (by simp [KL.Mamba.known, Free.leaf, Free.on, Free.nil, n u m, n Nemotron.Axis.mark])
  unfold nearAhead; dsimp only; split <;>
    simp [Free.add, Free.mul, Free.sums, Free.tie, Free.var, radix_vars', a _ _ (keyspan S.B), a _ _ Nemotron.Axis.key, a _ _ (upper S.B), a _ _ high, n (keyspan S.B),
      n (upper S.B), n high, -Ex.sums_cons]
theorem windows_near (d : Based (Super.Hybrid.MambaRules.data S.B) x.W) (no : K.Lacks [14, 68, 69]) (near : Hybrid.far = false) (keyed : G.keyed = nearKeys S.B)
    (h : S.past = KL.Mamba.past S.B ∧ S.ahead = nearAhead i) (whole : 32 ∣ M.spans) (hh : Hots i Z x hots) : Windows K Z x hots := by
  intro η e m iz
  have V := Dict.valid ([markD] ++ ([edgeD] ++ (G.keyed ++ onHeads [windowD])))
  have V' (_ : Stands (upper S.B) [axis "upper_span" (ceilDiv M.spans 32)] 68) := Dict.valid ([markD] ++ ([edgeD, (upper S.B, [axis "upper_span" (ceilDiv M.spans 32)]),
    (high, [axis "high_span" 32])] ++ (G.keyed ++ onHeads [windowD])))
  rw [keyed] at m iz V V'
  obtain ⟨-, -, -, -, d1, d2, d3, d4, -⟩ := KL.Mamba.data_val (B := S.B) ⟨d.small, fun q m => d.data q (List.mem_append_left _ m)⟩
  have g (key top f) (hm : (⟨.data, 0, key⟩, [top, 31], KL.Mamba.truth f) ∈ Super.Hybrid.MambaRules.data S.B := by simp [Super.Hybrid.MambaRules.data]) :
      ∀ a ≤ top, ∀ b ≤ 31, x.W ⟨.data, 0, key⟩ [a, b] = if f a b 0 then 1 else 0 := fun a _ b _ => d.data _ hm _ (by simp; omega)
  have past : Scan.pastAt η = ((K.sums (KL.Mamba.past S.B)).val x.W e : ℤ) := by
    have a := m.get (v := keyspan S.B) (A := [keySpan]) (.head _); have b := m.get (v := Nemotron.Axis.key) (A := [Model.key]) (.tail _ (.head _))
    have c := m.get (v := S.B.span) (A := [span]) (by simp [Seats.dict]); have d := m.get (v := Spec.pos) (A := [Model.pos]) (by simp [Seats.dict])
    rw [index_one] at a b c d
    simp [Scan.pastAt, near, KL.Mamba.past, KL.Mamba.known, ← a, ← b, ← c, ← d, Scan.truth, d1 _ (m.ok (keyspan S.B)) _ (m.ok S.B.span),
      d2 _ (m.ok (keyspan S.B)) _ (m.ok S.B.span), d4 _ (m.ok Nemotron.Axis.key) _ (m.ok Spec.pos)]
  have w := m.get (v := Super.MambaRules.window) (A := [window]) (by simp); rw [index_one] at w
  have w1 : e Super.MambaRules.window ≤ 1 := m.ok _
  have same (k) : K.sums (nearAhead i k) = nearAhead i k := by
    have a (v) (h : v.name ∈ [14, 68, 69] := by simp) {z} : K.masked v z = z := Masks.masked_none (no.find h)
    unfold nearAhead markedBy KL.Mamba.known; dsimp only; split <;> simp [a Nemotron.Axis.mark, a (upper S.B), a high]
  let sign (e : Env) : ℤ := [-1, 0, 1, -1].getD (2 * e Super.MambaRules.window + e Super.Axis.edge) 0
  have signs {D ξ ε} (y : Match D ξ ε) (s : [windowD, edgeD] ⊆ D) : ([-1, 0, 1, -1] : List ℤ).getD (index [window, edge] ξ) 0 = sign ε := by
    have a := y.get (s (.head _)); have b := y.get (s (.tail _ (.head _))); rw [index_one] at a b
    rw [show [window, edge] = [window] ++ [edge] from rfl, index_append, index_one, index_one, ← a, ← b]; rfl
  have last (A : ℕ → ℤ) : (([1, 0] : List ℤ).getD (e Super.MambaRules.window) 0 * (K.sums (KL.Mamba.past S.B)).val x.W e +
      ∑ k ∈ range 2, sign (update e Super.Axis.edge k) * A k) =
      if e Super.MambaRules.window = 0 then (K.sums (KL.Mamba.past S.B)).val x.W e - A 0 else A 0 - A 1 := by
    obtain z | z := Nat.le_one_iff_eq_zero_or_eq_one.1 w1 <;>
      simp [sign, sum_range_succ, z, update_of_ne (show Super.MambaRules.window ≠ Super.Axis.edge by decide)] <;> ring
  unfold windowAt windowed; unfold Hots at hh; unfold edgeDigits at hh ⊢
  simp only [near, past, ← w, Bool.toNat_false, List.drop_zero, List.take_zero, List.sum_nil, mul_zero, sumOn_zero, add_zero, h, same,
    Bool.false_eq_true, if_false, List.nil_append, ← last fun k => (nearAhead i k).val x.W e] at hh ⊢
  push_cast; congr 1
  by_cases c : M.spans ≤ 32
  · have z : more S.B = 0 := if_pos (C.spans.1 ▸ c)
    simp only [if_pos c, List.map, List.length, List.range_succ, List.range_zero, List.nil_append, List.cons_append] at hh ⊢
    obtain _ | ⟨h0, _ | ⟨h1, _ | _⟩⟩ := hh
    refine (m.sumOn' (E := [edgeD]) V.tail (g := fun e => sign e * (nearAhead i (e Super.Axis.edge)).val x.W e) fun ξ ε y u => ?_).trans ?_
    · have j := In.append (KindZone.all ([edge] ++ [])) iz V.tail u
      simp only [List.zip_cons_cons, List.zip_nil_left, Scan.aheads]
      rw [digit_near (keyspan S.B) _ h0 V (by part_of) y j (g "super/less_mark" _ fun a b _ => a < b), digit_near (keyspan S.B) _ h0 V (by part_of) y j (g "super/same_mark" _ fun a b _ => a = b),
        digit_near Nemotron.Axis.key "mamba/less" h1 V (by part_of) y j (by simpa using d3), signs y (by part_of)]
      simp [nearAhead, z]
    · simp [summed, val_away (nearAhead_away (v := Super.Axis.edge) (by decide))]
  have z : more S.B ≠ 0 := by unfold more; rw [C.spans.1, if_neg c]; split <;> simp
  replace V := V' ⟨rfl, by obtain ⟨k, u⟩ := whole; simp [upper, axis, ceilDiv, C.spans.1, u] at c ⊢; omega⟩
  simp only [if_neg c, List.map, List.length, List.range_succ, List.range_zero, List.nil_append, List.cons_append, spanDigits, List.getElem!_cons_zero,
    List.getElem!_cons_succ] at hh ⊢
  obtain _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | _⟩⟩⟩ := hh
  let at' (k n name v) := markedBy i k n (KL.Mamba.known name [[v], [Nemotron.Axis.mark]])
  let inner (k) := Spec.Ex.tie (var (keyspan S.B)) (radix [upper S.B, high]) * (at' k 0 "super/less_upper" (upper S.B) +
    at' k 0 "super/same_upper" (upper S.B) * at' k 1 "mamba/less" high + at' k 0 "super/same_upper" (upper S.B) * at' k 1 "super/same_high" high * at' k 2 "mamba/less" Nemotron.Axis.key)
  refine (m.sumOn' (E := [edgeD, (upper S.B, [axis "upper_span" (ceilDiv M.spans 32)]), (high, [axis "high_span" 32])]) V.tail
    (g := fun e => sign e * (inner (e Super.Axis.edge)).val x.W e) fun ξ ε y u => ?_).trans ?_
  · have j := In.append (KindZone.all ([edge] ++ ([axis "upper_span" _] ++ ([axis "high_span" 32] ++ [])))) iz V.tail u
    have a := y.get (v := keyspan S.B) (A := [keySpan]) (by simp); rw [index_one] at a
    have b := (y.radix (E := [(upper S.B, [axis "upper_span" (ceilDiv M.spans 32)]), (high, [axis "high_span" 32])]) (by part_of)).1
    simp only [List.zip_cons_cons, List.zip_nil_left, Scan.aheads]
    rw [digit_near (upper S.B) _ h0 V (by part_of) y j (g "super/less_upper" _ fun a b _ => a < b), digit_near (upper S.B) _ h0 V (by part_of) y j (g "super/same_upper" _ fun a b _ => a = b),
      digit_near high "mamba/less" h1 V (by part_of) y j (by simpa using d3), digit_near high _ h1 V (by part_of) y j (g "super/same_high" _ fun a b _ => a = b),
      digit_near Nemotron.Axis.key "mamba/less" h2 V (by part_of) y j (by simpa using d3), signs y (by part_of), ← a]
    simp only [show index [axis "upper_span" (ceilDiv M.spans 32), axis "high_span" 32] ξ = _ from b.symm]
    simp [inner, at', add_assoc]
  · simp only [← Int.cast_mul, ← Int.cast_sum]
    refine congrArg _ (sum_congr rfl fun k _ => ?_)
    rw [← val_away (v := Super.Axis.edge) (j := k) (nearAhead_away (by decide)), nearAhead, if_neg z]
    have n (u : Var) (m : u.name ∈ [68, 69] := by simp) : Super.MambaRules.window ≠ u ∧ Super.Axis.edge ≠ u := by constructor <;> rintro rfl <;> simp at m
    simp only [summed, List.map, sign, update_of_ne (n (upper S.B)).1, update_of_ne (n (upper S.B)).2, update_of_ne (n high).1, update_of_ne (n high).2, update_self,
      ← mul_sum]; rfl
end Readable.Direct.Mamba
