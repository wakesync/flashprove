-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- At all settings, bf16's rules read own arrays inside their shapes, its exact rules read none, and its data agree. -/
import Direct.BatchDoorInside
import Floats.DoorLate
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bf16 Lean Meta Elab Tactic
variable {T : Ends.Terms} {α β : Type} {P : β → Prop}
structure Off (T) (x : Dy) : Prop where near : Near T [] x.ex
structure Offs (T) (R : Both) : Prop where
  (plain : Nears T [] R.plain) (zero : All (Off T) R.exact.zero) (sized : All (Off T ·.1) R.exact.sized)
theorem All.each {f : α → β} {l : List α} (h : All (fun a => P (f a)) l) : All P (l.map f) := ⟨List.forall_mem_map.2 h.1⟩
theorem All.mapIdx {f : ℕ → α → β} {l : List α} (h : ∀ i a, P (f i a)) : All P (l.mapIdx f) := ⟨fun _ m =>
    let ⟨_, _, e⟩ := List.mem_mapIdx.1 m; e ▸ h ..⟩
theorem All.flatMap {f : α → List β} {l : List α} (h : ∀ a, All P (f a)) : All P (l.flatMap f) :=
    ⟨List.forall_mem_flatMap.2 fun a _ => (h a).1⟩
namespace Off
variable {a b : Dy}
theorem mk' {x p} (h : Near T [] x) : Off T ⟨x, p⟩ := ⟨h⟩
theorem doubled (h : Off T a) {k} : Near T [] (a.ex.doubled k) := by unfold Ex.doubled; split; exacts [h.1, Near.num.mul h.1]
theorem add (h : Off T a) (g : Off T b) : Off T (a + b) := ⟨h.doubled.add g.doubled⟩
theorem mul (h : Off T a) (g : Off T b) : Off T (a * b) := ⟨h.1.mul g.1⟩
theorem neg (h : Off T a) : Off T (-a) := ⟨Near.num.mul h.1⟩
theorem sub (h : Off T a) (g : Off T b) : Off T (a - b) := h.add g.neg
theorem num {n} : Off T (OfNat.ofNat n) := ⟨.num⟩
theorem sums {vs} (h : Off T a) : Off T (a.sums vs) := by induction vs; exacts [h, ⟨Near.summed ‹Off ..›.1⟩]
end Off
theorem Offs.mk' {p z s l} (x : Nears T [] p) (y : All (Off T) z) (u : All (Off T ·.1) s) : Offs T ⟨p, z, s, l⟩ := ⟨x, y, u⟩
theorem Offs.all {l} (h : All (Offs T) l) : Offs T (.all l) := ⟨.all (.each ⟨(h.1 · · |>.1)⟩),
  ⟨List.forall_mem_flatMap.2 (List.forall_mem_map.2 (h.1 · · |>.2.1))⟩, ⟨List.forall_mem_flatMap.2
    (List.forall_mem_map.2 (h.1 · · |>.3.1))⟩⟩
theorem Offs.aloof {R} (h : Offs T R) : Aloof R := fun L L' same x e o => by
  have v (a : Spec.Ex) (k : Near T [] a) : a.val L' e = a.val L e := val_inside (fun n l y => congrFun (same n (by
    simpa using y)) l) a e k.1 o
  have u (a : Dy) (k : Off T a) : a.val L' e = a.val L e := by rw [Dy.val, v _ k.1]; rfl
  have k := h.1.1
  simp only [ownInside, Bool.and_eq_true, List.all_eq_true, List.forall_mem_append, List.forall_mem_map, decide_eq_true_eq] at k
  exact ⟨⟨fun z m => v z ⟨k.1 z m⟩ ▸ (x e o).plain.zero z m, fun q m => by
    simpa only [Spec.Cell.bits, same _ (k.2.1 q m)] using (x e o).plain.bits q m,
    fun q m => same _ (k.2.2 q m) ▸ (x e o).plain.within q m⟩, fun a m => u a (h.2.1 a m) ▸ (x e o).exact.zero a m,
    fun a m => u a.1 (h.3.1 a m) ▸ (x e o).exact.sized a m, fun q m => by
      rw [same _ (by simp), same _ (by simp)]; exact (x e o).exact.limbs q m⟩
/-- One step on long numbers. -/
elab "offer" : tactic => withMainContext do
  let g ← getMainGoal; let goal := (← instantiateMVars (← g.getType)).headBeta
  if goal.isMData then return ← replaceMainGoal [← g.replaceTargetDefEq goal.consumeMData]
  let P := goal.appFn!; let x := goal.appArg!.headBeta
  let head := x.getAppFn.constName?.getD .anonymous
  let rules := if P.isAppOf ``Off then [(``HAdd.hAdd, ``Off.add), (``HMul.hMul, ``Off.mul), (``HSub.hSub, ``Off.sub),
    (``Neg.neg, ``Off.neg),
      (``OfNat.ofNat, ``Off.num), (``Dy.sums, ``Off.sums), (``Dy.mk, ``Off.mk')]
    else [(``Both.all, ``Offs.all), (``Both.mk, ``Offs.mk'), (``Dy.ex, ``Off.near), (``List.flatMap, ``All.flatMap),
      (``List.mapIdx, ``All.mapIdx)] ++
      if head == ``List.map && ((x.getArg! 0).isForall || [``Plate, ``Site].any (x.getArg! 0).isConstOf) then [(``List.map,
        ``All.each)] else []
  let some c := rules.lookup head | throwError "no rule"
  replaceMainGoal (← g.apply (← mkConstWithFreshMVarLevels c))
macro "off" more:ident* : tactic => `(tactic| repeat' first
  | (show _ ≠ _; first | exact Kind.noConfusion | (apply_assumption -exfalso; done)) | (intro _; try contradiction)
  | (with_reducible apply_assumption -exfalso; done) | offer | nearer $more* | split)
namespace Float
section
variable {s : Site} (h : s.table.table.kind ≠ .own) {S : Dy}
include h
theorem near_form {f} : Near T [] (s.form f) := by off
theorem near_is {r f} : Off T (s.is r f) := by off near_form
theorem parts : All (Off T) s.parts.1 ∧ Off T s.parts.2 := by
    unfold Site.parts; dsimp only; split <;> constructor <;> off near_form near_is
theorem near_laid : Nears T [] s.laid := by off
theorem near_rules (g : Off T S) : Offs T (s.rules S) := by have ⟨_, _⟩ := parts (T := T) h; off near_form near_is near_laid
theorem near_strict {f w} : Offs T (s.strict f w) := by off near_form near_rules
theorem near_hashed : Offs T s.hashed := by off near_form near_laid
end
theorem near_tights {s : Site} : Offs T s.tights := by off
theorem words {t : Words} : Offs T t.rules := by off
variable {Z : Frame} {B : Spec.Batch} {i : ℕ} {x : Dy} {X : Bf16.Whole}
theorem near_streamEx : Off T (streamEx Z B i) := by cases i <;> off
theorem near_normRules {a b} (h : Off T x) : Offs T (normRules Z B i a b x) := by have := @words T; off
theorem near_layerRules {r} : Offs T (@layerRules Z B i r) := by
    have := @words T; off near_rules near_streamEx near_normRules near_form
theorem near_bodyMore {r} : Offs T (@bodyMore r Z B) := by off near_strict near_streamEx near_hashed near_tights
theorem near_atRow : Off T (X.atRow i) := by off near_streamEx
theorem near_levels : Off T (X.levels i) := by cases i <;> off
theorem exact : Offs T X.exact := by
    have := @words T; off near_rules near_streamEx near_normRules near_layerRules near_atRow near_levels
theorem more : Offs T X.more := by off near_strict near_tights near_bodyMore
end Float
theorem longs (X : Bf16.Whole) : Longs X.late X.more := by
  let f (n : Nm) : List ℕ → ℤ := if n.key = "powers" then (Bf16.powers 0).2.2 else if n.key = "words" then
    (wordData 0 (n.layer / 100 % 100 + n.layer / 1530000 * 100) (n.layer % 100)).2.2
    else ((stepData.lookup n).map (·.2)).getD 0
  have all : ∀ q ∈ X.late.longData, q.1.kind = .long ∧ q.2.2 = f q.1 := by
    simp only [Whole.late, Whole.bodyLong, longData, Words.data, normWords, queryWords, routeWords, stepData, List.map,
      List.cons_append, List.nil_append,
      List.forall_mem_cons]
    repeat' first | exact ⟨rfl, rfl⟩ | exact List.forall_mem_nil _ | constructor
  exact ⟨(all · · |>.1), fun q m q' m' e => by rw [(all q m).2, (all q' m').2, e], (Float.exact (T := X.ends.toTerms)).aloof,
    (Float.more (T := X.ends.toTerms)).aloof⟩
set_option maxHeartbeats 1600000 in
theorem floats_inside {X : Bf16.Whole} {own} (some : 0 < X.B.cards ∧ 0 < X.B.slots ∧ 0 < X.B.spans) (cut : Cut X.ends own) :
    Nears X.ends.toTerms own X.rules := by
  have verdict : Nears X.ends.toTerms own X.verdictRules := by near
  have cold : X.ends.heats = 0 := rfl
  replace some : 0 < X.ends.cards ∧ 0 < X.ends.slots ∧ 0 < X.ends.spans := some
  unfold Whole.rules Whole.turnRules; rw [show X.question = X.ends.question from rfl]; generalize X.ends = S at *
  refine .all ?_; (near)
  all_goals
    refine ⟨decide_eq_true fun _ => (cut _ (by unfold Terms.keys; split <;> first | decide +kernel | contradiction)).imp fun q =>
      .imp_right (.imp_right fun e => ?_)⟩
    simp [ownShape, topOf, KL.volume, KL.tops, Nat.sub_add_cancel, Nat.succ_le_iff, mul_comm, mul_left_comm, *]
open Direct in
theorem coherent_floats_behind {X : Bf16.Whole} (ok : X.ok) (K L) : Coherent (X.late.data ++ Behind.data X.ends K ++ X.B.layout
    L) := by
  have body : From (fixedEntries (@bodyData X.B X.B.reach)) (@bodyData X.B X.B.reach) := from_fixed (by
    have : Slight Bf16.rotation[0] := fun
      | [a, b, c], .cons x (.cons y (.cons z .nil)) => by interval_cases a <;> interval_cases b <;> interval_cases c <;> decide
    simp only [bodyData, Bf16.rotation, tileData, spares_off]
    split_ifs <;> simp only [List.forall_mem_cons, List.cons_append, List.nil_append] <;>
      repeat' first | exact this | exact slight_bit | exact List.forall_mem_nil _ | constructor)
  refine (From.append (.both ((body.append (from_ends (S := X.ends) (Sized.of_ok (S := X.ends.alone 1) ok.1))).mono
    (List.subset_append_left _ (behindEntries _ K)))
    ((from_behind K).mono (by rw [List.append_assoc]; exact List.subset_append_right ..))) (from_layout L)).coherent ?_
  simp only [bodyData, Bf16.rotation, tileData, spares_off, Batch.layout]
  split_ifs <;> simp only [endEntries, behindEntries, fixedEntries, Behind.data, Behind.nearby, Behind.across, List.take,
    List.map_append, List.map] <;> decide +kernel
end Readable.Roll
