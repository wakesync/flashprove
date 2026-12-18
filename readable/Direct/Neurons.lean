-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The neurons' tables are those of KL.Ten. -/
import Direct.Norm
import Direct.Varying
import Direct.Twins.Layer
import Direct.Booking
import Direct.LayerMath
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model Finset Function
open Nemotron (tok each)
open Llama (member)
variable [Setting] [Booked] [M : Model] (B : Batch) [Seats B] (i : ℕ) (L : Model.Layer) (H : Ten.Half) (half : String)
abbrev neuronDict : Dict := (H.axis, (neurons L H).take 2) :: (member, (neurons L H).drop 2) :: Seats.dict B
abbrev neuronCuts : List Axes := Seats.groups B ++ neuronGroups L H
omit [Setting] [Booked] in
theorem Seats.named (B) [Seats B] : Names tokens ("card" :: "slot" :: spanNames ++ ["pos"]) :=
  have := Seats.spans (B := B); by unfold tokens position; infer_instance
omit [Setting] [Booked] in
theorem spells_neurons : Spells (neuronDict B L H) (tok B [H.axis, member]) (neuronCuts B L H) :=
  (Seats.spells.mono (by simp)).append (.one (by simp) (.one (by simp) .nil))
def neuronKeys := ["u", "neurons", "a", "b", "s", "h"].map (half ++ ·)
def keptNeuron := honest (cellName i (half ++ "h")) (tok B [H.axis, member]) 23
variable {L H} {t : Grid.V}
/-- The entry constraint of stage k. -/
def stagePair (t : Grid.V) (S : Ten.Steps) (k : ℕ) : Tensor.V × Tensor.V :=
  let steps := (S.stages.map (·.1)).splitLengths (Tensor.bits.V (t.run (S.left + 1) (stepSizes S.stages).length))
  let ends := S.stages.map (·.2) ++ [S.left]; let sign := t.run S.left 1
  (added.V ((steps.getD (k + 1) [] ++ Tensor.bits.V (Tensor.slice.V (t.run 0 S.left) ends[k]! ends[k + 1]!)).map (· - sign)),
    added.V ((steps.getD k []).map (1 - sign - ·)))
omit M in
theorem enters_stage {S : Ten.Steps} (ok : S.ok) (G : t.Good) (w : S.planes ≤ t.table.width) {k} (lt : k < S.stages.length) :
    Enters t [.entry t [stagePair t S k]] ([stepRule · S.left (S.left + 1) S.stages k]) := by
  obtain ⟨a, b⟩ := fits_ends (of_decide_eq_true ok).2.2.2.2.2 lt
  have ends (j) (h : j ≤ S.stages.length) : (S.stages.map (·.2) ++ [S.left])[j]! = (S.stages.getD j (0, S.left)).2 := by
    rcases h.lt_or_eq with h | rfl <;> simp [*]
  have size (j) : (S.stages.map (·.1)).getD j 0 = (S.stages.getD j (0, S.left)).1 := by simp; cases S.stages[j]? <;> rfl
  have next (j) : ((S.stages.map (·.1)).take (j + 1)).sum = ((S.stages.map (·.1)).take j).sum +
      (S.stages.getD j (0, S.left)).1 := by
    rw [← size, List.take_add_one, List.sum_append]; simp; cases S.stages[j]? <;> rfl
  have most (j) : ((S.stages.map (·.1)).take j).sum ≤ (S.stages.map (·.1)).sum := (List.take_sublist ..).sum_le_sum (by simp)
  unfold Ten.Steps.planes at w
  refine .product fun x D c s => ?_
  have one (j) (h : j < t.table.width) : Is x D (t.run j 1) fun e => c.bits x.W e j := (Is.run s h).congr fun _ _ _ => by simp
  have sign := one S.left (by omega); have := next (k + 1); have := next k; have := most (k + 1 + 1)
  rw [ends k lt.le, ends _ lt, length_stepSizes, bits_run w, splitLengths_range, splitLengths_range, slice_run (by omega),
      bits_run (by omega),
    size, size, min_eq_left b, List.map_append, List.map_map, List.map_map, List.map_map]
  refine ⟨_, _, .added' (List.rel_append (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2
      (List.forall₂_same.2 fun j m => (one _ ?_).sub sign)))
    (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun j m => (one _ ?_).sub sign)))),
    .added fun j m => (Is.ofNat.sub sign).sub (one _ ?_), fun e => ?_⟩
  iterate 3 have := List.mem_range.1 m; omega
  simp [stepRule, sum_map_range, Function.comp_def, add_assoc, -List.map_take, next, -List.getD_eq_getElem?_getD]

theorem Does.activation [NeZero H.groups.size] {name gate up} {times : Tensor.V} {curves : Axis → V Tensor.V} (ok : H.toSteps.ok)
    (y u : Spec.Ex) {most}
    (c : ∀ plane, Name plane "plane" → plane.size = H.planes + 1 → Makes (curves plane) fun a => ∀ θ, Has a θ fun η =>
      H.coef most (index ((neurons L H).take 2) η) (η three) (η plane))
    (τ : ∀ θ, Has times θ fun η => (((96 / (H.group (index ((neurons L H).take 2) η)).gate : ℕ) : ℤ) - 1 : ℤ)) :
    Does (activation.V name tokens (neurons L H) H.stages H.left H.shift curves times gate up) fun r l =>
      Tells (fun x => Based (H.data most i half) x.W ∧ Is x (neuronDict B L H) gate (y.val x.W) ∧
          Is x (neuronDict B L H) up (u.val x.W)) l
        ((neuronKeys half).map (cellName i))
        (fun x => x.Zero (H.on B i half "u" - u) ∧ (H.table B i half y).own.Hold x.W ∧
            (x.honest → x.Within (keptNeuron B i H half)))
        [H.table B i half y] (Named · (cellName i (half ++ "h")) (neuronCuts B L H) r.2) ∧
      Clamps l [] ∧ .table r.1 (cellName i (half ++ "neurons")) (neuronCuts B L H) ∈ l := by
  obtain ⟨n0, n1, n2, n3, N, -⟩ := neurons_eq L H
  have := Seats.named B; have nm : Names (tokens ++ neurons L H) _ := inferInstance
  have V : (neuronDict B L H).Valid := Dict.valid _
  have sp := spells_neurons B L H
  have cov {A : Axes} (n : A.Nodup) (p : A.Perm (tokens ++ neurons L H)) : Covers (neuronCuts B L H) A :=
    Seats.covers B n (by simpa [neuronGroups] using p)
  have keep (key : String) {a} := Does.stored (a := a) (name := name ++ key) (cellName i (half ++ key)) (neuronCuts B L H) nm.bare
  have kept {y : Atom.V} (h : y.axes = tokens ++ neurons L H ∧ Proper (tokens ++ neurons L H)) := cov (h.1 ▸ h.2.1) (h.1 ▸ .rfl)
  unfold activation.V
  refine .one (keep "u") fun U ⟨Ua, Uh⟩ => .one (.table (cellName i (half ++ "neurons")) (neuronCuts B L H) fun a m =>
      nm.bare a ?_)
    fun t ⟨F, tc, t1, ta, t2, ts, tl⟩ => ?_
  · simp [N, tokens] at m ⊢; tauto
  have pl : H.planes = H.left + 1 + (stepSizes H.stages).length := by rw [length_stepSizes]; rfl
  have w : t.table.width = H.planes + H.shift := by simp [F.width, pl, add_assoc]
  have P : (Grid.axes.V t).Perm (tokens ++ neurons L H) := by
    simp only [Grid.axes.V, Grid.place.V, tc, t1, ta, t2, ts, tl, N, tokens];
        simpa using List.perm_append_comm_assoc [n0, n1] (slot :: position) [n2, n3]
  have e4 : Grid.field.V t "rest" = t.run H.planes H.shift := by simp [F.field, offset, pl, add_assoc]
  have e3 : Grid.field.V t "steps" = t.run (H.left + 1) (stepSizes H.stages).length := by simp [F.field, offset]
  have e2 : Grid.field.V t "sign" = t.run H.left 1 := by simp [F.field, offset]
  have e1 : Grid.field.V t "left" = t.run 0 H.left := by simp [F.field, offset]
  simp only [e1, e2, e3, e4]
  refine (Does.forIn (fun done _ log => log = done.flatMap fun q => [.entry t [stagePair t H.toSteps q.2]]) rfl ?_).bind ?_
  · rintro done ⟨stage, k⟩ rest _ _ e rfl
    have := List.mem_zipIdx_iff_getElem?.1 (e ▸ List.mem_append_right done List.mem_cons_self)
    exact .one .zeroProduct fun _ _ => .pure ⟨_, rfl, by simp [stagePair, this]⟩
  rintro _ l hl
  have E : Enters t l (Ten.stepRules · H.left (H.left + 1) H.stages) := hl ▸ (Enters.flatMap fun q m =>
    enters_stage ok F.good (by omega) (by simpa using List.snd_lt_of_mem_zipIdx m)).congr fun c W e => by
      rw [← List.map_eq_flatMap, stepRules_eq, ← Function.comp_def (stepRule c _ _ _) Prod.snd, ← List.map_map,
          List.zipIdx_map_snd,
        List.length_splitLengths, List.length_map, List.range_eq_range']
  have C : Clamps l [] := by rw [hl]; generalize List.zipIdx _ _ = z; induction z <;> simp_all [Clamps]
  clear hl
  generalize hp : axis s!"plane{t.table.width - H.shift}" (1 + t.table.width - H.shift) = plane
  have np : Name plane "plane" := hp ▸ Name.of_stem "plane" _
  have ps : plane.size = H.planes + 1 := by rw [← hp, w]; simp only [axis]; omega
  have far := Names.nodup (three :: axis "form" 4 :: plane :: (tokens ++ neurons L H))
  refine .made (makes_mapOf Names.bare rfl) fun mp hm => .made (c plane np ps) fun cv hc =>
    .made (makes_numbers Names.bare (by simp; omega)) fun ar ha => (Does.varying F.good
        ⟨((P.cons _).cons _).nodup_iff.2 far.of_cons,
      fun a m => Names.bare a (((P.cons _).cons _).subset m), by simpa [ps, axis] using F.good.axes.2.2⟩ fun θ =>
      (((hm.2 θ).mul (hc θ)).summed (by simp) Names.bare).add (((Has.number (c := (1 : ℕ)) (by simp)).add (τ θ)).mul
          (ha.2 θ))).bind ?_
  rintro f _ ⟨⟨keeps, rfl⟩, hf⟩
  have off (a) (m : a ∉ tokens ++ neurons L H) (η j) : index ((neurons L H).take 2) (update η a j) =
      index ((neurons L H).take 2) η :=
    index_congr fun b q => update_of_ne (by rintro rfl; exact m (List.mem_append_right _ (List.mem_of_mem_take q))) ..
  simp only [List.nodup_cons, List.mem_cons, not_or] at far
  obtain ⟨⟨x1, x2, x3⟩, ⟨x4, x5⟩, x6, -⟩ := far
  simp only [sumOn, index, off _ x3, off _ x5, off _ x6, update_self, update_of_ne (Ne.symm x1), update_of_ne (Ne.symm x2),
      update_of_ne x4, ps,
    volume_nil, volume_cons, mul_one, one_mul, add_zero, Nat.add_sub_cancel] at hf
  let T : Spec.Cell := ⟨cellName i (half ++ "neurons"), tok B [H.axis, member]⟩
  have low {x} (d : Based (H.data most i half) x.W) (s : Sits x (neuronDict B L H) t T) (j) (lt : j < 3) :
      let coef k := Ten.given i (half ++ "silu") [.on [H.axis], .num j, .num k]
      Is x (neuronDict B L H) (f j) ((coef 0 + .upTo H.planes fun k => coef (k + 1) * T.plane k).val x.W) :=
    .of (hf j (lt.trans (by decide)) _) fun η e m => by
      have v (k) (h : k ≤ H.planes) := d.data _ List.mem_cons_self [e H.axis, j, k]
          (.cons (m.ok _) (.cons (by omega) (.cons h .nil)))
      have z (k) (h : k ≤ H.planes) (l : List ℤ) : (List.replicate (3 * (H.planes + 1) + 1) 0 ++ l).getD ((H.planes + 1) * j + k)
          0 = 0 := by
        rw [List.getD_append _ _ _ _ (by simp; nlinarith)]; simp
      have u (k) : ∑ a ∈ range three.size, (if j = [0, 1, 2].getD a 0 then 1 else 0) * (H.coef most (e H.axis) a k : Direct.F) =
          H.coef most (e H.axis) j k := by
        interval_cases j <;> simp [three, axis, sum_range_succ]
      simp only [← m.get List.mem_cons_self, u, Ex.val_add, Ex.val_upTo, Ex.val_mul, Ten.given, Ex.val_leaf, vals_cons, vals_nil,
          Ix.val_one,
        Ix.val_num, Cell.val_plane, Int.cast_add, Int.cast_sum, Int.cast_mul]
      refine congrArg₂ _ ?_ (sum_congr rfl fun k h => ?_)
      · have := z 0 (by omega); rw [add_zero] at this; rw [this, v 0 (by omega)]; simp
      · have := mem_range.1 h; rw [z _ this, v _ this, s.2 η e m k (by omega)]; simp
  have high {x} (d : Based (H.data most i half) x.W) (s : Sits x (neuronDict B L H) t T) : Is x (neuronDict B L H) (f 3)
      (((1 + Ten.given i (half ++ "times") (each [H.axis])) * Ten.stepValue T H.left (H.left + 1) H.stages).val x.W) :=
    .of (hf 3 (by decide) _) fun η e m => by
      have v := d.data _ (.tail _ List.mem_cons_self) [e H.axis] (.cons (m.ok _) .nil)
      have z (k) (l : List ℤ) : (List.replicate (3 * (H.planes + 1) + 1) 0 ++ l).getD ((H.planes + 1) * 3 + (k + 1)) 0 =
          l.getD k 0 := by
        rw [List.getD_append_right _ _ _ _ (by simp; omega)]; congr 1; simp; omega
      rw [List.getD_append _ _ _ _ (by simp; omega), Ex.val_mul, ← argument_val H.toSteps]
      rw [sum_congr rfl fun k (h : k ∈ range H.planes) => congrArg (_ * ·) (s.2 η e m k (by have := mem_range.1 h; omega))]
      simp only [z, ← m.get List.mem_cons_self]
      simp [three, axis, sum_range_succ, Ten.given, each, v, mul_sum, mul_assoc]
  clear hf
  refine .one .own fun _ _ => .one (keep "a") fun a ⟨aa, ah⟩ => .one (keep "b") fun b ⟨ba, bh⟩ => .assoc <|
      .one (keep "s") fun s ⟨sa, sh⟩ =>
    .pure_bind <| .one (.stored' (cellName i (half ++ "h")) (neuronCuts B L H) nm.bare) fun h ⟨hr, ha, hh⟩ => .one .whole fun _ _ =>
        .pure ⟨?_, by simpa [Clamps] using C.append (c' := []) (by simp [Clamps]), by simp⟩
  have r1 {x} (d : Based (H.data most i half) x.W) (g : Is x (neuronDict B L H) gate (y.val x.W))
      (q : Sits x (neuronDict B L H) t T) :=
    (((Is.ofNat (k := 96)).mul g).sub (high d q)).congr (g := (96 * y - _ : Spec.Ex).val x.W) fun _ _ _ =>
        (Ex.val_sub (96 * y) _).symm
  have r4 {x} (d : Based (H.data most i half) x.W) (q : Sits x (neuronDict B L H) t T)
      (p : Named x (cellName i (half ++ "a")) (neuronCuts B L H) a)
      (p' : Named x (cellName i (half ++ "b")) (neuronCuts B L H) b) :=
          ((((p.is sp).mul (p'.is sp)).add (low d q 2 (by omega))).of_has sh).congr
    (g := (H.on B i half "a" * H.on B i half "b" + _).val x.W) fun _ _ _ =>
        (Ex.val_add (H.on B i half "a" * H.on B i half "b") _).symm
  have r5 {x} (q : Sits x (neuronDict B L H) t T) (p : Named x (cellName i (half ++ "s")) (neuronCuts B L H) s)
      (p' : Named x (cellName i (half ++ "u")) (neuronCuts B L H) U) :
      (h : Tensor.V).Good ∧ (Called x (cellName i (half ++ "h")) (neuronCuts B L H) h ↔
          x.Zero (Ints.pow2 H.shift * H.on B i half "h" -
        (H.on B i half "s" * H.on B i half "u" + Ints.pow2 (H.shift - 1) - T.number H.planes H.shift))) := by
    simp only [Both.Zero, Ex.val_sub]; exact ((((p.is sp).mul (p'.is sp)).add Is.ofNat.pow).sub (.run q w.ge)).called_div V sp hh
  refine (Tells.kept V sp (kept Ua) u (fun x k => k.2.2.of_has Uh) <| .table V sp F.good (cov F.good.axes.1 P) w
      (.enters E V (fun x k => k.2.2) <|
    .skip (v := .chunks t keeps) ⟨rfl, trivial, trivial, fun _ => ⟨trivial, fun _ _ _ => trivial⟩⟩ <|
        .own V _ (fun x k => r1 k.1.1.1 k.1.1.2.1 k.2.2) <|
    .kept V sp (kept aa) _ (fun x k => (low k.1.1.1 k.2.2 0 (by omega)).of_has ah) <|
    .kept V sp (kept ba) _ (fun x k => (low k.1.1.1.1 k.1.2.2 1 (by omega)).of_has bh) <|
    .kept V sp (kept sa) _ (fun x k => r4 k.1.1.1.1.1 k.1.1.2.2 k.1.2 k.2) <|
    .kept' (kept ha) (fun x k => r5 k.1.1.1.2.2 k.2 k.1.1.1.1.2) <| .whole V (by omega) (fun x k => k.2.is sp) <| .nil fun x k =>
        k.2)
    fun _ => ⟨_, List.mem_cons_self, _, V, ⟨rfl, w.symm⟩, sp, fun x k inner η e m o => ?_⟩).mono (fun _ => id) .rfl
        (fun x _ => ?_) fun _ => id
  · have q := Spread.sits (k.2 _ List.mem_cons_self) F.good sp; have d := k.1.1.1
    have get (y : Atom.V) (key) (m : key ∈ ["a", "b", "s", "h"]) (p) : Called x (cellName i (half ++ key)) (neuronCuts B L H) y :=
      inner (.kept y _ _) p _ rfl (List.mem_map_of_mem (List.mem_map_of_mem m))
    have A := (low d q 0 (by omega)).of_has ah; have A' := get a "a" (by simp) (by simp)
    have B := (low d q 1 (by omega)).of_has bh; have B' := get b "b" (by simp) (by simp)
    have S := r4 d q ⟨A.1, A'⟩ ⟨B.1, B'⟩; have S' := get s "s" (by simp) (by simp)
    have Z := r5 q ⟨S.1, S'⟩ k.1.2; have Z' := get h "h" (by simp) (by simp)
    have := ((Is.called Z.1 Z' sp).small_at m (by rw [bound_eq hr]; split <;> omega)).1 (o (.whole t h 23) (by simp) rfl)
    rw [bound_eq hr] at this
    refine at_iff.2 ⟨?_, List.forall_mem_singleton.2 (w ▸ (q.bits_at m).1 (o _ List.mem_cons_self rfl)),
        List.forall_mem_singleton.2 ?_⟩
    · simp only [Ten.Half.table, Ten.neurons, Ints.tab, List.forall_mem_cons]
      exact ⟨((r1 d k.1.1.2.1 q).zero_at m).1 (o (.own t _) (by simp) rfl), Ex.val_sub .. ▸ (A.called_iff V sp).1 A' e m.ok,
        Ex.val_sub .. ▸ (B.called_iff V sp).1 B' e m.ok, Ex.val_sub .. ▸ (S.called_iff V sp).1 S' e m.ok, Z.2.1 Z' e m.ok,
        E.own q m fun v p => o v (by simp [p])⟩
    · revert this; split <;> exact .imp (le_trans (by norm_num [Ints.whole])) (le_trans · (by norm_num [Ints.whole]))
  · simp only [Both.hold_iff, Ten.Half.table, Ten.neurons, Ints.tab, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true]
    exact ⟨fun ⟨a, b, c, d, e, f, g, h, j, k⟩ => ⟨a, ⟨⟨d, e, f, g, h, c⟩, b, j⟩, k⟩, fun ⟨a, ⟨⟨d, e, f, g, h, c⟩, b, j⟩, k⟩ =>
        ⟨a, b, c, d, e, f, g, h, j, k⟩⟩
end Readable.Direct
