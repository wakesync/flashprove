-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The lines and the budgets of a class. -/
import Direct.ClassUsual
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec
open KL (Var Env Ok ok_zero)
open KL.Menu (Depth Family)
open KL.Narrow (Word Line)
local notation "𝔽" => Direct.F
local notation "Ex" => KL.Spec.Ex
variable {W : KL.Spec.World} {name : String} {n : ℕ}
/-- Bounds on single numbers have limbs just if these spell them. -/
theorem rooms_pass {R : Rules} {Z : Prop} {L : List (ℕ × Room)} (b : Based [] W) (h : ∀ U, Twin [] W U → (R.Hold U ↔ Z ∧ ∀ q ∈ L, (q.2.rules q.1).Hold U))
    (one : ∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 → p.2.key = q.2.key → p = q) (off : ∀ q ∈ L, ∀ v ∈ q.2.axes, v.name ≠ 26)
    (val : ∀ q ∈ L, ∀ U, Twin [] W U → ∀ e, Ok e → (q.2.a.val U e : 𝔽) = q.2.a.val W 0) :
    R.Passes [] W.weights ↔ Z ∧ ∀ q ∈ L, Spelled q.2.limbs (q.2.a.val W 0) := by
  classical
  refine ⟨fun ⟨U, a, w, k⟩ => ((h U ⟨a, w⟩).1 k).imp_right fun k q m => ?_, fun ⟨z, k⟩ => ?_⟩
  · have := spelled_sum (f := fun j => U ⟨.cell, q.1, q.2.key⟩ (j :: vals 0 (KL.Nemotron.each q.2.axes))) fun j (lt : j < q.2.limbs) => by
      have := (k q m _ (ok_zero.update (v := KL.Nemotron.Axis.limb q.2.limbs) (i := j) (by simp; omega))).within _ (.head _)
      rwa [show vals _ (KL.Nemotron.each (_ :: q.2.axes)) = j :: vals 0 (KL.Nemotron.each q.2.axes) from List.cons_eq_cons.2 ⟨by simp, by
        simp only [vals, KL.Nemotron.each, List.map_map]
        exact List.map_congr_left fun v i => by simp [update_of_ne fun c : v = KL.Nemotron.Axis.limb q.2.limbs => off q m v i (c ▸ rfl)]⟩] at this
    refine ⟨_, this.1, this.2, (val q m U ⟨a, w⟩ 0 ok_zero).symm.trans ?_⟩
    simpa [sub_eq_zero] using Cutting.cast_nil.1 ((k q m 0 ok_zero).zero _ (.head _))
  choose! g x y v using k
  let U : KL.Spec.World := fun c l => if k : ∃ q ∈ L, c = ⟨.cell, q.1, q.2.key⟩ then g k.choose / 128 ^ l.headD 0 % 128 else W c l
  have t : Twin [] W U := ⟨⟨fun c l => by
    dsimp only [U]; split; exacts [by rw [prime_val, abs_of_nonneg] <;> omega, b.small ..], nofun⟩, funext₂ fun _ _ => funext fun _ => dif_neg (by simp)⟩
  refine ⟨U, t.1, t.2, (h U t).2 ⟨z, fun q m e he => ?_⟩⟩
  have u l : U ⟨.cell, q.1, q.2.key⟩ l = g q / 128 ^ l.headD 0 % 128 := by
    have k : ∃ p ∈ L, (⟨.cell, q.1, q.2.key⟩ : Nm) = ⟨.cell, p.1, p.2.key⟩ := ⟨q, m, rfl⟩
    rw [show U _ l = _ from dif_pos k, ← one q m _ k.choose_spec.1 (congrArg Nm.layer k.choose_spec.2) (congrArg Nm.key k.choose_spec.2)]
  refine ⟨List.forall_mem_singleton.2 (Cutting.cast_nil.2 ?_), nofun, List.forall_mem_singleton.2 (by rw [u]; dsimp only; omega)⟩
  rw [Ex.val_sub, Int.cast_sub, val q m U t e he, v q m, ← Int.emod_eq_of_lt (x q m) (Int.lt_of_le_sub_one (y q m)), ← sum_limbs]; simp [u]
theorem without_front {a b : String} : without a (a ++ b) = b := by
  have (l m : List Char) : (l ++ m).dropPrefix? l = some m := by induction l <;> simp [List.dropPrefix?, *]
  simp [without, this]
theorem mem_of_table {α} {l : List α} {f : α → String} {x y} (h : (Std.HashMap.ofList (l.map fun a => (f a, a)))[x]? = some y) : y ∈ l ∧ f y = x := by
  simp only [Std.HashMap.ofList_eq_insertMany_empty, Std.HashMap.getElem?_insertMany_list, Std.HashMap.getElem?_empty, Option.or_none,
    List.findSomeRev?_eq_findSome?_reverse] at h
  obtain ⟨_, m, e⟩ := List.exists_of_findSome?_eq_some h; obtain ⟨a, k, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 m)
  obtain ⟨rfl, rfl⟩ : f a = x ∧ a = y := by simpa using e
  exact ⟨k, rfl⟩
theorem mapM_some {α β} {f : α → Option β} {l m} (h : l.mapM f = some m) : List.Forall₂ (f · = some ·) l m := by
  induction l generalizing m with
  | nil => cases h; exact .nil
  | cons a l ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, a, _, b, rfl⟩ := h; exact .cons a (ih b)
theorem left_of {α β} {R : α → β → Prop} {l m a} (h : List.Forall₂ R l m) (k : a ∈ l) : ∃ b, R a b := by
  obtain ⟨i, j, rfl⟩ := List.getElem_of_mem k; exact ⟨_, h.get j (h.length_eq ▸ j)⟩
theorem same_cuts : KL.Menu.cutAt = cutAt ∧ KL.Menu.numberIn = numberIn := ⟨rfl, rfl⟩
attribute [local irreducible] cutAt numberIn backwards without
section
variable (words : String → Option Word) (runs : String → Option KL.Menu.Views.Run)
def plainOf (x : String) : Option Word := match cutAt ['@'] x with
  | [r, j] => (numberIn j).bind fun j => (runs r).map (·.at j) | _ => if x.startsWith KL.Narrow.top then some (KL.Narrow.own x) else words x
def wordIn (x : String) : Option Word := if x.startsWith "!" then (plainOf words runs (x.drop 1).toString).map (·.not) else plainOf words runs x
abbrev parts (x : String) := (cutAt ['~'] x).filter (· ≠ "")
variable {words runs}
theorem read_line {t x k g y} (h : KL.Menu.readLine words runs t = some x) (e : cutAt ['[', ']'] t = [k, g, y]) : ∃ G, (parts g).mapM (wordIn words runs) = some G ∧
    (k = "off~" → x = .off G) ∧ ∀ a s, k = "most~" → parts y = [a, s] → ∃ l, (cutAt ['*'] s).tail.mapM (wordIn words runs) = some l ∧
      x = .most G (numberIn a).get! ⟨(numberIn (cutAt ['*'] s).head!).get!, l⟩ := by
  simp only [KL.Menu.readLine, same_cuts, e] at h
  obtain ⟨G, p, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨G, p, ?_, ?_⟩
  · rintro rfl; rw [show (cutAt ['~'] "off~").filter (· ≠ "") = ["off"] by decide +kernel] at h
    generalize List.filter _ (cutAt _ y) = ys at h; rcases ys with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at h; exact h.symm
  rintro a s rfl q; rw [show (cutAt ['~'] "most~").filter (· ≠ "") = ["most"] by decide +kernel] at h; rw [parts] at q; rw [q] at h
  rcases c : cutAt ['*'] s with _ | ⟨n, l⟩ <;> simp only [c, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  · simp at h
  obtain ⟨_, u, _, ⟨_, v, l, w, rfl⟩, rfl⟩ := h; exact ⟨l, w, by simp [u, v]⟩
end
variable [Setting] [Depth] {a b : Tensor.V} {x y : Ex}
def Valued (x : Ex) (v : 𝔽) : Prop := ∀ W : KL.Spec.World, Told W.weights → ∀ e, (x.val W e : 𝔽) = v
/-- a is the number x of the rules. -/
def Counts (a : Tensor.V) (x : Ex) : Prop := ∃ v, Lone a v ∧ Valued x v
theorem Counts.congr (h : Counts a x) (e : ∀ W e, y.val W e = x.val W e) : Counts a y := h.imp fun _ => .imp_right fun k W t i => e W i ▸ k W t i
theorem Counts.num : Counts n (.num n) := ⟨n, ⟨rfl, fun _ => .natCast⟩, fun _ _ _ => by simp⟩
theorem Counts.join (h : Counts a x) (g : Counts b y) : Counts (a * b) (x * y) ∧ Counts (a + b) (x + y) ∧ Counts (a - b) (x - y) := by
  obtain ⟨u, p, q⟩ := h; obtain ⟨v, r, s⟩ := g
  refine ⟨⟨u * v, ⟨?_, fun θ => (p.2 θ).mul (r.2 θ)⟩, ?_⟩, ⟨u + v, ⟨?_, fun θ => (p.2 θ).add (r.2 θ)⟩, ?_⟩, u - v, ⟨?_, fun θ => (p.2 θ).sub (r.2 θ)⟩, ?_⟩ <;>
    first | exact fun W t e => by simp [q W t e, s W t e] | exact List.eq_nil_iff_forall_not_mem.2 (by simp [mem_mul, mem_add, mem_sub, p.1, r.1])
/-- The mask of this name is the row k. -/
def Rowed (name : String) (k : Nm) (n : ℕ) : Prop :=
  InFile ("mask/" ++ name) n ∧ ∀ W : KL.Spec.World, Told W.weights → ∀ j < n, W k [j] = wordOf ("mask/" ++ name) j
def Tallied (m : KL.Menu.Mask) (name : String) : Prop := Rowed name ⟨.weight, m.layer, m.key⟩ (m.coarse.top + 1)
section
variable (f : Filing) {key : String} {i : ℕ}
include f
theorem rowed_model (m : (key, .flat ("mask/" ++ name) [n]) ∈ modelReadings) : Rowed name ⟨.weight, 0, key⟩ n :=
  ⟨by simpa [Reading.Listed] using (f.listed _ (List.mem_map.2 ⟨_, List.mem_append_left _ m, rfl⟩)), fun _ t => (t.model m).1.row⟩
theorem rowed_layer (lt : i < KL.Menu.layers) (m : (key, .flat ("mask/" ++ name) [n]) ∈ layerReadings s!"layer{i}") : Rowed name ⟨.weight, i + 1, key⟩ n :=
  ⟨by simpa [Reading.Listed] using (f.listed _ (List.mem_map.2 ⟨_, List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 lt, m⟩), rfl⟩)), fun _ t => (t.layer lt m).1.row⟩
theorem rowed_switch (lt : i < KL.Menu.layers) {q} (m : q ∈ kinds) (k : key ∈ q.2) : Rowed s!"{s!"layer{i}"}/{q.1}/{key}" ⟨.weight, i + 1, "mask/" ++ q.1 ++ "/" ++ key⟩ 1 :=
  rowed_layer f lt (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, m, List.mem_map_of_mem k⟩))))
omit f [Setting] [Depth] in
/-- The text's name of a mask. -/
def nameOf (i : ℕ) (own : Bool) (key : String) : String :=
  (if own then s!"layer{i}/" else "") ++ without "mask/" key ++ if key ∈ ["mask/routed0", "mask/s0"] then "_groups" else ""
variable {c spans} (u : Usual c spans)
include u
theorem tallied : let fs := usual Depth.far Depth.grain; (∀ m ∈ KL.Menu.bytes :: KL.Menu.masksAt fs 0, Tallied m (nameOf i false m.key) ∧ m.layer = 0 ∧ m.key.startsWith "mask/") ∧
    (i < KL.Menu.layers → ∀ m ∈ fs.flatMap (·.masks (i + 1)), Tallied m (nameOf i true m.key) ∧ m.layer = i + 1 ∧ m.key.startsWith "mask/") := by
  refine ⟨fun m k => ?_, fun lt m k => ?_⟩
  · obtain ⟨⟨q, j, a, b, c⟩, z⟩ : (∃ q ∈ modelMasks, m.key = "mask/" ++ q.1 ∧ nameOf 0 false m.key = q.2.1 ∧ m.coarse.top + 1 = q.2.2.1) ∧ m.layer = 0 := by
      revert m; rcases u.grain with r | r <;> rw [modelMasks, r, u.picks] <;> cases Depth.far <;> decide +kernel
    refine ⟨?_, z, by simp [a]⟩
    rw [Tallied, show nameOf i false _ = _ from b, z, c, a]
    exact rowed_model f (by simp only [modelReadings, List.append_assoc]; exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, j, .head _⟩))
  obtain ⟨q, j, v, rfl⟩ : ∃ q ∈ layerMasks, ∃ v, m = mask (i + 1) q.1 q.2 1 v := by revert m; simp [usual, lean, layerMasks, mask]
  have : 0 < q.2 ∧ "mask/" ++ q.1 ∉ ["mask/routed0", "mask/s0"] := by clear k; revert q; decide +kernel
  refine ⟨?_, rfl, by simp [mask]⟩
  simp only [Tallied, mask, KL.Menu.Mask.coarse, mul_one, Nat.div_one, Nat.sub_add_cancel this.1, nameOf, without_front, if_neg this.2, String.append_empty]
  exact rowed_layer f lt (by simp only [layerReadings, List.append_assoc]; exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem j, .head _⟩))
theorem tallied_all : ∀ m ∈ KL.Menu.masks (usual Depth.far Depth.grain), ∃ name, (KL.Menu.Views.grains m).shown = "mask/" ++ name ∧ Tallied m name := by
  have k i own (m : KL.Menu.Mask) (h : Tallied m (nameOf i own m.key) ∧ (m.layer = if own then i + 1 else 0) ∧ m.key.startsWith "mask/") :
      ∃ name, (KL.Menu.Views.grains m).shown = "mask/" ++ name ∧ Tallied m name := ⟨_, by
    obtain ⟨l, e⟩ : "mask/".toList <+: m.key.toList := by simpa using h.2.2
    have e : m.key = "mask/" ++ .ofList l := String.toList_inj.1 (by simpa using e.symm)
    simp only [KL.Menu.Views.grains, KL.Menu.Views.shown, h.2.1, nameOf, u.made.1, true_and, ← String.append_assoc]
    refine congrArg (· ++ _) (String.toList_inj.1 ?_)
    rw [e, without_front]; cases own <;> simp [toString], h.1⟩
  have z m h := k 0 false m ((tallied f u).1 m h)
  exact List.forall_mem_cons.2 ⟨z _ (.tail _ (.head _)), List.forall_mem_cons.2 ⟨z _ (.head _), List.forall_mem_flatMap.2 fun
    | 0, _, m, h => z m (.tail _ (.tail _ h)) | i + 1, l, m, h => k i true m ((tallied f u).2 (by simpa using l) m h)⟩⟩
end
theorem usual_kinds : (usual Depth.far Depth.grain).all fun F => (F.whole :: F.parts.flatMap fun q => q.1 :: q.2).all fun k => kinds.any fun q => F.name = q.1 ∧ k ∈ q.2 := by
  unfold kinds; cases Depth.far <;> same_terms
variable [Fact Sane]
theorem makes_maskNamed (h : InFile ("mask/" ++ name) n) {k} (p : 0 < k) : Makes (maskNamed.V name k) fun a =>
    Sized [a] ∧ a.size = (n + k - 1) / k ∧ ∀ i < a.size, liveAt a i = wordOf ("mask/" ++ name) (k * i) := by
  rw [maskNamed.V, pure_bind, h.1]
  refine makes_newMask.bind ?_; rintro _ ⟨rfl, f, q⟩; refine .pure ?_
  have one {m : Mask} {s} (h : m.Fits m.bound) : Sized [{ axis s m.bound with masks := [m] }] :=
    ⟨List.forall_mem_singleton.2 (List.forall_mem_singleton.2 h), List.forall_mem_singleton.2 rfl⟩
  have w i (lt : i < n) := (q.value lt).symm.trans (f.2 i lt)
  simp only [liveAt, List.forall_mem_singleton]; split
  · have le i (lt : i < (n + k - 1) / k) : k * i < n := by rw [Nat.lt_div_iff_mul_lt p, mul_comm] at lt; omega
    exact ⟨one (q.coarser p le).1, rfl, fun i lt => (congrArg ind (propext ((q.coarser p le).2 i))).trans (w _ (le i lt))⟩
  · obtain rfl : k = 1 := by omega
    exact ⟨one q, by simp; rfl, fun i lt => (one_mul i).symm ▸ w i lt⟩
/-- The live runs of k entries. -/
def Runs (v : Axis) (x : Ex) : Prop := Sized [v] ∧ Valued x (∑ i ∈ range v.size, liveAt v i)
theorem Rowed.switch {i key} (h : Rowed name ⟨.weight, i, key⟩ 1) : Makes (maskNamed.V name 1) (Runs · (KL.Menu.word i key)) :=
  (makes_maskNamed h.1 one_pos).mono fun v ⟨s, e, k⟩ => ⟨s, fun W t _ => by simp [KL.Menu.word, e, k, h.2 W t]⟩
theorem Tallied.upper {m} (h : Tallied m name) {k} (p : 0 < k) : Makes (maskNamed.V name k) (Runs · (m.upper k)) :=
  (makes_maskNamed h.1 p).mono fun v ⟨s, e, q⟩ => ⟨s, fun W t _ => by
    rw [sum_congr rfl fun i m => q i (mem_range.1 m), e, show _ + 1 + k - 1 = m.coarse.top + k by omega, Nat.add_div_right _ p, KL.Menu.Mask.upper]
    split
    · subst k; simp +contextual [KL.Menu.Mask.raw, -mem_range, fun j m => h.2 W t j (mem_range.1 m)]
    rw [Ex.val_sum, Int.cast_sum]; refine sum_congr rfl fun j i => ?_
    have : k * j < m.coarse.top + 1 := by have := (Nat.le_div_iff_mul_le p).1 (Nat.le_of_lt_succ (mem_range.1 i)); rw [mul_comm]; omega
    rw [← h.2 W t _ this]; simp [KL.Menu.Mask.raw, KL.Aff.val, KL.var, KL.Menu.Mask.coarse] at this ⊢; omega⟩
theorem makes_counts {A l} (h : List.Forall₂ Runs A l) : Makes (entries.V A) (Counts · (l.foldr (· * ·) 1)) := by
  refine (makes_entries ⟨?_, ?_⟩).mono fun _ k => ⟨_, k, fun W t e => ?_⟩ <;> try clear k
  all_goals induction h; · simp [Fitted, counted]
  all_goals rename_i p _ ih
  exacts [fitted_append.2 ⟨p.1.1, ih⟩, List.forall_mem_cons.2 ⟨p.1.2 _ (.head _), ih⟩, by simp [ih, p.2 W t e, counted]]
section
variable (f : Filing) {c spans} (u : Usual c spans) {words : String → Option Word} {runs : String → Option KL.Menu.Views.Run}
  (hw : ∀ x y, words x = some y → y ∈ KL.Menu.Views.words (usual Depth.far Depth.grain) ∧ y.shown = x)
  (hr : ∀ x y, runs x = some y → y ∈ KL.Menu.Views.runs (usual Depth.far Depth.grain) ∧ y.1 = x)
include f u hw hr
theorem makes_lineWord {s w} (h : plainOf words runs s = some w) : Makes (lineWord.V s) (Counts · w.ex) := by
  have rest (h : (if s.startsWith KL.Narrow.top then some (KL.Narrow.own s) else words s) = some w) (r : s.toList.getLast? ≠ '+' ∧ !s.startsWith "model/spec") :
      Makes (if s.startsWith "mask/" then maskNamed.V (without "mask/" s) 1 >>= (entries.V [·]) else
        V.require (decide ((backwards s).head! ≠ if Depth.far then "still" else "heats")) >>= fun _ => fitted.V s []) (Counts · w.ex) := by
    rw [KL.Narrow.top, if_neg (Bool.eq_false_iff.1 (Bool.not_eq_true' _ ▸ r.2 :))] at h; obtain ⟨m, rfl⟩ := hw _ _ h
    have mask {name x} (e : w.shown = "mask/" ++ name) (k : Makes (maskNamed.V name 1) (Runs · w.ex)) :
        Makes (if w.shown.startsWith "mask/" then maskNamed.V (without "mask/" w.shown) 1 >>= (entries.V [·]) else x) (Counts · w.ex) := by
      rw [e, if_pos (by simp), without_front]; exact k.bind fun _ k => (makes_counts (.cons k .nil)).mono fun _ k => k.congr (by simp)
    have one {k x p} (e : w.ex = .leaf k [.num 0]) (no : ¬w.shown.startsWith "mask/") (le : bitsOf (backwards w.shown) ≤ 48)
        (h : p → ∀ W : KL.Spec.World, Told W.weights → Reads W k (.flat w.shown [1])) :
        Makes (if w.shown.startsWith "mask/" then x else V.require p >>= fun _ => fitted.V w.shown []) (Counts · w.ex) := by
      rw [if_neg no]; exact .bind .require fun _ q => makes_number.mono fun _ k => ⟨_, k, fun W t i => e ▸ ((h q W t).one le i).symm⟩
    obtain m | m := List.mem_append.1 m <;> obtain ⟨y, j, m⟩ := List.mem_flatMap.1 m
    · obtain ⟨name, e, k⟩ := tallied_all f u y j
      obtain rfl | rfl := List.mem_pair.1 m; exacts [mask e (k.upper one_pos), absurd (by simp [KL.Menu.Views.fromOne]) r.1]
    obtain _ | i := y <;> obtain m | m := List.mem_append.1 m
    · cases List.mem_singleton.1 m
      refine one rfl (by decide +kernel) (by decide +kernel) fun q W t => (t.model ?_).1
      cases z : Depth.far <;> rw [z] at q; exacts [absurd q (by decide +kernel), by simp [modelReadings, modelNumbers, z, KL.Menu.Views.heats]]
    · obtain ⟨F, j, m⟩ := List.mem_flatMap.1 m; cases List.mem_singleton.1 m
      have j : F.name ∈ ["ints", "super", "wide"] := List.mem_map_of_mem (f := (·.name)) j
      refine mask (name := s!"{"start"}/{F.name}/{"family"}") (String.toList_inj.1 (by simp [KL.Menu.Views.switch, toString])) (Rowed.switch (rowed_model f ?_))
      simp only [modelReadings, List.append_assoc]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem j, .head _⟩))
    all_goals have lt : i < KL.Menu.layers := by simpa using j
    · have e (a b : String) : "layer" ++ toString (i + 1 - 1) ++ ("/" ++ a ++ "/" ++ b) = s!"{s!"layer{i}"}/{a}/{b}" := by simp [toString, String.append_assoc]
      have v (a b : String) : backwards s!"{s!"layer{i}"}/{a}/{b}" = _ := backwards_append ..
      obtain rfl | rfl := List.mem_pair.1 m
      · have e : (KL.Menu.Views.turns (i + 1)).shown = _ := e "ints" "turns"
        refine one rfl (by simp [e, toString]) (by rw [e, v]; exact of_decide_eq_true (by same_terms)) fun _ W t => (t.layer lt ?_).1
        exact e ▸ List.mem_append_left _ (List.mem_append_right _ (Worded.one (x := intsLayer) (key := "turns") (by decide +kernel) (.tail _ (.head _))))
      have e : (KL.Menu.Views.still (i + 1)).shown = _ := e "wide" "still"
      refine one rfl (by simp [e, toString]) (by rw [e, v]; exact of_decide_eq_true (by same_terms)) fun q W t => (t.layer lt ?_).1
      rw [e, v] at q; rw [layerReadings, e]
      cases z : Depth.far <;> rw [z] at q; swap; · exact (of_decide_eq_true q (by same_terms)).elim
      exact List.mem_append_right _ (List.mem_append_left _ (Worded.one (x := wideLayer) (key := "still") (by simp [wideLayer]) (.tail _ (.head _))))
    obtain ⟨F, j, m⟩ := List.mem_flatMap.1 m; obtain ⟨k, o, rfl⟩ := List.mem_map.1 m
    obtain ⟨q, a, b, c⟩ : ∃ q ∈ kinds, F.name = q.1 ∧ k ∈ q.2 := by
      simpa using List.all_eq_true.1 (List.all_eq_true.1 usual_kinds F j) k o
    exact mask (String.toList_inj.1 (by simp [KL.Menu.Views.switch, toString, b])) (b ▸ (rowed_switch f lt a c).switch)
  unfold lineWord.V; unfold plainOf at h
  rcases e : cutAt ['@'] s with _ | ⟨r, _ | ⟨j, _ | _⟩⟩ <;> rw [e] at h
  on_goal 3 =>
    obtain ⟨i, p, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 h; obtain ⟨m, rfl⟩ := hr _ _ q
    by_cases z : y.1.startsWith "mask/"; swap
    · refine Makes.bind (Q := fun _ => True) ?_ fun _ _ => .bind .require fun _ k => (z (of_decide_eq_true k).1).elim
      rw [maskNamed.V, pure_bind]; cases Setting.parameters.words.lookup _; exacts [.fail, makes_newMask.bind fun _ _ => .pure trivial]
    obtain ⟨n, k, rfl⟩ : ∃ m ∈ KL.Menu.masks (usual Depth.far Depth.grain), KL.Menu.Views.bits m = y := by
      obtain rfl | m := List.mem_cons.1 m; · exact absurd z (by decide +kernel)
      refine List.mem_map.1 ((List.mem_append.1 m).resolve_right fun m => ?_); obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m
      obtain rfl | rfl := List.mem_pair.1 m <;> simp [KL.Menu.Views.picked, KL.Menu.Views.lost, toString] at z
    obtain ⟨name, e, k⟩ := tallied_all f u n k
    simp only [KL.Menu.Views.bits, e, without_front, p, Option.get!_some]
    exact (makes_maskNamed k.1 one_pos).bind fun v ⟨s, z, q⟩ => .bind .require fun _ lt => by
      replace lt := (of_decide_eq_true lt).2
      exact (makes_entry s).mono fun _ o => ⟨_, o, fun W t _ => by rw [if_pos lt, q i lt, one_mul, ← k.2 W t i (by simpa [z] using lt)]; rfl⟩
  all_goals exact .bind .require fun _ r => rest h (of_decide_eq_true r)
theorem makes_lineProduct {l G} (h : l.mapM (wordIn words runs) = some G) : Makes (lineProduct.V n l) (Counts · (KL.Spec.Ex.num n * KL.Narrow.product G)) := by
  have k := Counts.num (n := n); replace h := mapM_some h
  rw [lineProduct.V]; generalize (n : Tensor.V) = a, KL.Spec.Ex.num n = x at *
  induction h generalizing a x with
  | nil => exact .pure (k.congr (by simp [KL.Narrow.product]))
  | @cons s w _ _ p _ ih =>
    rw [List.foldlM_cons]
    refine Makes.bind (Q := (Counts · (x * w.ex))) ?_ fun _ q => (ih _ _ q).mono fun _ q => q.congr (by simp [KL.Narrow.product, mul_assoc])
    unfold wordIn at p; split <;> rename_i z <;> simp only [z, if_true, if_false, Bool.false_eq_true] at p
    · replace p := Option.map_eq_some_iff.1 p; obtain ⟨y, p, rfl⟩ := p
      obtain ⟨t, e⟩ : "!".toList <+: s.toList := by simpa using z
      obtain rfl : s = "!" ++ .ofList t := String.toList_inj.1 (by simpa using e.symm)
      rw [show String.Slice.toString _ = .ofList t from String.toList_inj.1 (by simp)] at p; rw [without_front]
      exact (makes_lineWord f u hw hr p).bind fun _ q => .pure (k.join ((Counts.num (n := 1)).join q).2.2).1
    have : without "!" s = s := by
      have z : ¬['!'] <+: s.toList := by simpa using z
      refine String.toList_inj.1 ?_; simp only [without, String.toList_ofList]; generalize s.toList = l at z; cases l; · rfl
      exact congrArg (Option.getD · _) (if_neg fun c => z (List.cons_prefix_cons.2 ⟨(eq_of_beq c).symm, List.nil_prefix⟩) : _ = none)
    exact this.symm ▸ (makes_lineWord f u hw hr p).bind fun _ q => .pure (k.join q).1
end
theorem counts_added {l xs} (h : List.Forall₂ Counts l xs) : Counts (added.V l) (.total xs) := by
  have k : Counts 0 0 := Counts.num (n := 0)
  refine Counts.congr (x := 0 + .total xs) ?_ (by simp); rw [added.V]; generalize (0 : Tensor.V) = a, (0 : Ex) = x at *
  induction h generalizing a x with
  | nil => exact k.congr (by simp)
  | cons p _ ih => exact (ih _ _ (k.join p).2.1).congr (by simp [add_assoc])
def excess (g : List Word) (high : ℕ) (a : KL.Narrow.Size) : Ex := KL.Narrow.product g * (.num high - a.ex) - 0
def Standing : Line → Prop | .off g => ∃ v, Valued (KL.Narrow.product g) v | .most g high a => ∃ v, Valued (excess g high a) v | _ => False
def Claim (W : KL.Spec.World) : Line → Prop
  | .off g => ((KL.Narrow.product g).val W 0 : 𝔽) = 0 | .most g high a => Spelled ((high.size + 6) / 7) ((excess g high a).val W 0) | _ => False
omit [Setting] [Depth] [Fact Sane] in
theorem tagged_is (l : List Line) (k n) : (KL.Narrow.tagged l k n).map (·.1) = l ∧
    ((KL.Narrow.tagged l k n).filter (·.1 matches .most ..)).map (·.2) = List.range' n (l.countP (· matches .most ..)) := by
  induction l generalizing k n with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih => cases x <;> simp [KL.Narrow.tagged, ih, List.range'_succ]
theorem more_iff {D : KL.Llama.Dial} {l} (e : KL.Menu.narrowing D = some l) (none : Depth.kinds = []) (cheap : KL.Menu.affordable Depth.budgets (KL.Menu.families D))
    (b : Based [] W) (t : Told W.weights) : let fs := KL.Menu.families D; let all := KL.Menu.budgetLines Depth.budgets (KL.Menu.switches fs)
    let room := KL.Menu.budgetRoom (KL.Menu.masksAt fs); let X := KL.Menu.more D; (∀ x ∈ l, Standing x) → (∀ y ∈ all, ∃ v, Valued (room y).a v) →
    (X.rules.Passes X.data W.weights ↔ (∀ x ∈ l, Claim W x) ∧ ∀ y ∈ all, Spelled (room y).limbs ((room y).a.val W 0)) := by
  intro fs all room X s s'
  obtain ⟨p, q⟩ := tagged_is l 0 0; set T := KL.Narrow.tagged l 0 0
  rw [← p] at s ⊢; simp only [List.forall_mem_map] at s ⊢
  have val {x U} (h : ∃ v, Valued x v) (u : Twin [] W U) e : (x.val U e : 𝔽) = x.val W 0 := let ⟨_, h⟩ := h; (h U (u.2 ▸ t) e).trans (h W t 0).symm
  have hall {l U} : (Rules.all l).Hold U ↔ ∀ R ∈ l, R.Hold U := ⟨fun h _ => h.of_all, .all⟩
  let of : Line × ℕ → Option (ℕ × Room) | (.most g h a, k) => some (0, KL.Ints.atMost (KL.Narrow.limbs k) [] 0 (KL.Narrow.product g * (.num h - a.ex)) h.size) | _ => .none
  have mem {r} : r ∈ T.filterMap of ++ all.mapIdx (·, room ·) ↔ (∃ g h a k, (.most g h a, k) ∈ T ∧ of (.most g h a, k) = some r) ∨ ∃ k, ∃ h : k < all.length, (k, room all[k]) = r := by
    rw [List.mem_append, List.mem_mapIdx, List.mem_filterMap]
    exact or_congr_left ⟨fun ⟨⟨x, k⟩, m, z⟩ => by cases x <;> cases z; exact ⟨_, _, _, _, m, rfl⟩, fun ⟨_, _, _, _, m⟩ => ⟨_, m⟩⟩
  have each {P : ℕ × Room → Prop} : (∀ r ∈ T.filterMap of ++ all.mapIdx (·, room ·), P r) ↔
      (∀ y ∈ T, ∀ r ∈ of y, P r) ∧ ∀ r ∈ all.mapIdx (·, room ·), P r := List.forall_mem_append.trans (and_congr_left' List.forall_mem_filterMap)
  rw [show X.data = [] by
    simp only [X, KL.Menu.more, e, Option.getD_some]; exact List.flatMap_eq_nil_iff.2 fun ⟨x, _⟩ m => by have := s _ m; cases x <;> first | rfl | exact this.elim,
    rooms_pass (Z := ∀ y ∈ T, ∀ g, y.1 = .off g → ((KL.Narrow.product g).val W 0 : 𝔽) = 0) (L := T.filterMap of ++ all.mapIdx (·, room ·)) b ?_ ?_ ?_ ?_, each, ← and_assoc,
    ← forall₂_and]
  · refine and_congr (forall₂_congr fun ⟨x, k⟩ m => ?_) (by simp only [List.forall_mem_iff_getElem, List.getElem_mapIdx, List.length_mapIdx])
    have := s _ m; cases x <;> first | cases this; done | simp [of, Claim, excess, KL.Ints.atMost]
  · intro U u
    simp only [X, KL.Menu.more, e, Option.getD_some, KL.Menu.cutOf, if_pos none, Rules.hold_append, KL.Narrow.more, hall, List.forall_mem_map, each, ← and_assoc, ← forall₂_and]
    refine and_congr ((and_iff_right fun _ _ => ⟨nofun, nofun, nofun⟩).trans (forall₂_congr fun ⟨x, k⟩ m => ?_)) ?_
    · have := s _ m; cases x <;> try (cases this; done)
      · simp only [of, Line.off.injEq, forall_eq', Option.not_mem_none, false_imp_iff, implies_true, and_true]
        exact ⟨fun h => val this u 0 ▸ Cutting.cast_nil.1 ((h 0 ok_zero).zero _ (.head _)),
          fun h i _ => ⟨List.forall_mem_singleton.2 (Cutting.cast_nil.2 ((val this u i).trans h)), nofun, nofun⟩⟩
      · simp [of, Line.rules]
    simp only [KL.Menu.budgeting, KL.Menu.budgetRules, KL.Menu.budgetRulesIn, if_pos cheap]; split
    · exact iff_of_true (fun _ _ => ⟨nofun, nofun, nofun⟩) (by simp [all, KL.Menu.budgetLines, *])
    · simp only [hall, List.forall_mem_iff_getElem, List.getElem_mapIdx, List.length_mapIdx]; rfl
  · have ne k : KL.Narrow.limbs k ≠ "budget" := fun z => by simpa [KL.Narrow.limbs, toString] using congrArg String.toList z
    intro x i y j v w; rw [mem] at i j
    obtain ⟨_, _, _, k, i, ⟨⟩⟩ | ⟨k, i, rfl⟩ := i <;> obtain ⟨_, _, _, k', j, ⟨⟩⟩ | ⟨k', j, rfl⟩ := j
    · cases List.inj_on_of_nodup_map (f := Prod.snd) (q ▸ List.nodup_range') (List.mem_filter.2 ⟨i, rfl⟩) (List.mem_filter.2 ⟨j, rfl⟩)
        (Nat.repr_injective ((String.append_right_inj _).1 w)); rfl
    exacts [(ne _ w).elim, (ne _ w.symm).elim, by cases v; rfl]
  all_goals intro x i; rw [mem] at i; obtain ⟨_, _, _, k, i, ⟨⟩⟩ | ⟨k, i, rfl⟩ := i
  iterate 2 simp only [room, KL.Menu.budgetRoom, KL.Ints.atMost]; split <;> simp [KL.Ints.anyCard]
  exacts [fun U u e _ => val (s _ i) u e, fun U u e _ => val (s' _ (List.getElem_mem i)) u e]
variable [M : Outline] [Stating] {H : Tabs 𝔽 → Tensors → Prop}
theorem Counts.says (h : Counts a x) {most} : Says (knows H []) (holds.V a) (fun W => (x.val W 0 : 𝔽) = 0) ∧
    Says (knows H []) (StateT.lift (Format.notNegative.V a most)) fun W => Spelled (Format.limbsFor most).size (x.val W 0) := by
  obtain ⟨v, ⟨-, p⟩, q⟩ := h; have G := (p 0).1; have big (u : Axis) m k : 1 < u.size := (G.plain u m k).elim
  have e {P : 𝔽 → Prop} θ W (o : knows H [] θ W) : (∀ η, InRange η → a.Lit η → P (a.val θ η)) ↔ P (x.val W 0) :=
    (q W o.2.1 0).symm ▸ ⟨fun k => (congrArg P ((p θ).2 0 .zero)).mp (k 0 .zero G.lit), fun k η i _ => ((p θ).2 η i).symm ▸ k⟩
  exact ⟨.holds G.toFair big (e (P := (· = 0))), (Adds.notNegative' G.toFair big fun θ θ' _ _ _ η i _ => ((p θ).2 η i).trans ((p θ').2 η i).symm).given
    fun _ θ W o => ⟨fun k => (e θ W o).1 (k θ o), fun k ϑ o => (e ϑ W o).2 k⟩⟩
theorem Adds.forAll {U α : Type} {N : Tabs 𝔽 → U → Prop} {l : List α} {k : α → PUnit → GV (ForInStep PUnit)} {P : α → Prop} {C : α → U → Prop}
    (h : ∀ y ∈ l, Adds N (k y ⟨⟩) (· = .yield ⟨⟩ ∧ P y) (C y)) :
    Adds N (ForIn.forIn l ⟨⟩ k >>= fun _ => Pure.pure ()) (fun _ => ∀ y ∈ l, P y) fun z => ∀ y ∈ l, C y z := by
  induction l with
  | nil => exact (Adds.pure nofun).congr (by simp)
  | cons y l ih =>
    rw [List.forIn_cons]
    refine (assoc ((h y (.head _)).bind (D := fun z => ∀ y ∈ l, C y z) ?_)).congr fun _ _ _ => by rw [List.forall_mem_cons]
    rintro _ ⟨rfl, p⟩; exact (ih fun y m => h y (.tail _ m)).mono fun _ q => List.forall_mem_cons.2 ⟨p, q⟩
variable (f : Filing) {c spans} (u : Usual c spans)
include f u
theorem says_narrowing {l} (e : KL.Menu.narrowing ⟨some c⟩ = some l) : Adds (knows H []) narrowing.V (fun _ => ∀ x ∈ l, Standing x) fun W => ∀ x ∈ l, Claim W x := by
  have m F i : (outer F).masks i = F.masks i := by cases i <;> rfl
  have o fs : KL.Menu.Views.words fs = KL.Menu.Views.words (fs.map outer) ∧ KL.Menu.Views.runs fs = KL.Menu.Views.runs (fs.map outer) := by
    simp only [KL.Menu.Views.words, KL.Menu.Views.runs, KL.Menu.masks, List.flatMap_map, m, and_true]; rfl
  obtain ⟨words, runs, hw, hr, e⟩ : ∃ words runs, (∀ x y, words x = some y → y ∈ KL.Menu.Views.words (usual Depth.far Depth.grain) ∧ y.shown = x) ∧
      (∀ x y, runs x = some y → y ∈ KL.Menu.Views.runs (usual Depth.far Depth.grain) ∧ y.1 = x) ∧
      List.Forall₂ (KL.Menu.readLine words runs · = some ·) ((cutAt [';'] Depth.lines).filter (· ≠ "")) l := by
    rw [KL.Menu.narrowing] at e; split at e
    · cases e; exact ⟨fun _ => none, fun _ => none, nofun, nofun, by rw [‹Depth.lines = _›, show (cutAt [';'] "").filter (· ≠ "") = [] by decide +kernel]; exact .nil⟩
    dsimp only at e; rw [(o _).1, (o _).2, families_usual u, KL.Menu.readLines, same_cuts.1] at e; replace e := mapM_some e
    refine ⟨_, _, fun _ _ => mem_of_table, fun _ _ => mem_of_table, ?_⟩
    rwa [List.filter_eq_self.2 fun t m => decide_eq_true ?_]
    rintro rfl; obtain ⟨_, z⟩ := left_of e m; simp [KL.Menu.readLine, KL.Menu.cutAt] at z
  have each (P : Line → Prop) : (∀ t ∈ (cutAt [';'] Depth.lines).filter (· ≠ ""), ∀ x ∈ KL.Menu.readLine words runs t, P x) ↔ ∀ x ∈ l, P x := by
    generalize List.filter _ _ = ts at e; clear * - e; induction e; · simp
    rename_i z _ ih; rw [List.forall_mem_cons, List.forall_mem_cons, ih, z]; simp
  simp only [← each]
  refine .forAll fun t m => ?_
  obtain ⟨x, z⟩ := left_of e m; clear each e o m; simp only [z, Option.mem_def, Option.some.injEq, forall_eq']
  rcases e : cutAt ['[', ']'] t with _ | ⟨k, _ | ⟨g, _ | ⟨y, _ | _⟩⟩⟩ <;> try exact .made (Q := fun _ => False) .fail nofun
  obtain ⟨G, p, off, most⟩ := read_line z e
  refine .made (makes_lineProduct f u hw hr p) fun gate q => ?_; replace q := q.congr (y := KL.Narrow.product G) (by simp)
  split
  · cases off ‹_›; exact Adds.congr ((q.says (most := 0)).1.next (.pure ⟨rfl, q.imp fun _ => And.right⟩)) fun _ _ _ => and_iff_left trivial
  rcases e : (cutAt ['~'] y).filter (· ≠ "") with _ | ⟨a, _ | ⟨s, _ | _⟩⟩ <;> try exact .made (Q := fun _ => False) .fail nofun
  refine .made .require fun _ r => ?_; obtain ⟨r, pos⟩ := of_decide_eq_true r; obtain ⟨ws, p, rfl⟩ := most a s r e
  refine .made (makes_lineProduct f u hw hr p) fun size v => ?_
  have k := (q.join (Counts.num.join v).2.2).1.congr (y := excess G (numberIn a).get! ⟨_, ws⟩) fun _ _ => by rw [excess, Ex.val_sub, Ex.val_zero, sub_zero]; rfl
  refine Adds.congr (k.says.2.next (.pure ⟨rfl, k.imp fun _ => And.right⟩)) fun _ _ _ => ?_
  simp only [Format.limbsFor, axis, Int.toNat_natCast, max_eq_left (show 1 ≤ _ from Nat.size_pos.2 pos), and_true]; rfl
open KL.Budget in
theorem says_budgets (e : M.layers = KL.Menu.layers) : let fs := KL.Menu.families ⟨some c⟩; let all := KL.Menu.budgetLines Depth.budgets (KL.Menu.switches fs)
    let room := KL.Menu.budgetRoom (KL.Menu.masksAt fs)
    Adds (knows H []) budgets.V (fun _ => ∀ y ∈ all, ∃ v, Valued (room y).a v) fun W => ∀ y ∈ all, Spelled (room y).limbs ((room y).a.val W 0) := by
  have m F i : (outer F).masks i = F.masks i := by cases i <;> rfl
  have o fs : KL.Menu.switches fs = KL.Menu.switches (fs.map outer) ∧ KL.Menu.masksAt fs = KL.Menu.masksAt (fs.map outer) := by
    constructor <;> funext <;> simp only [KL.Menu.switches, KL.Menu.masksAt, List.flatMap_map, List.map_map, m]; rfl
  dsimp only; rw [(o _).1, (o _).2, families_usual u]; set fs := usual Depth.far Depth.grain
  have offered i k : decide ((k ≠ if Depth.grain = 256 then Kind.coarse else .fine) ∧ (KL.Menu.ofWide k → Depth.broad)) = KL.Menu.offeredIn (KL.Menu.switches fs) i k := by
    simp only [KL.Menu.offeredIn, KL.Menu.switches, u.families.2.2, fs]; unfold KL.Menu.switchKey
    rcases u.grain with r | r <;> rw [r] <;> cases Depth.far <;> cases k <;> same_terms
  simp only [budgets.V, e]; simp only [KL.Menu.budgetLines, ← offered]
  refine .forAll fun (y : KL.Budget.Line) j => .quiet ((Adds.mapM (l := y.costs) (S := fun q a => Counts a (KL.Menu.costEx (KL.Menu.masksAt fs) q)) (C := fun _ _ => True) fun ⟨i, x⟩ z => ?_).congr (by simp))
    fun costs h => ?_; swap
  · have k := ((Counts.num (n := y.most)).join (counts_added (List.forall₂_map_right_iff.2 h.flip))).2.2
    refine Adds.congr (k.says.2.next (.pure ⟨rfl, k.imp fun _ => And.right⟩)) fun _ _ _ => ?_
    simp only [Format.limbsFor, axis, Int.toNat_natCast, and_true, show max y.most.size 1 = (max y.most 1).size from (Monotone.map_max (b := 1) fun _ _ => Nat.size_le_size).symm]; rfl
  obtain ⟨lt, ok, -⟩ := KL.Menu.line_ok (fs := fs) (by simpa only [KL.Menu.budgetLines, ← offered] using j) _ z
  have all {L xs} (h : List.Forall₂ (fun p x => Makes (maskNamed.V p.1 p.2) (Runs · x)) L xs) :
      Adds (knows H []) (L.mapM fun p : String × ℕ => StateT.lift (StateT.lift (maskNamed.V p.1 p.2))) (List.Forall₂ Runs · xs) fun _ => True := by
    induction h with
    | nil => exact .pure .nil
    | cons p _ ih => rw [List.mapM_cons]; exact .made p fun _ a => ih.quiet fun _ b => .pure (.cons a b)
  refine (all ?_).quiet fun _ h => .made (makes_counts h) fun _ h => .pure (Counts.num.join h).1
  have sizes : List.Forall₂ (fun p x => Makes (maskNamed.V p.1 p.2) (Runs · x)) (x.sizes.map fun s => ((nameOf i).uncurry (KL.Menu.maskKey x.kind s.1), s.2))
      (x.sizes.map fun s => (KL.Menu.maskIn (KL.Menu.masksAt fs) i x.kind s.1).elim 0 (·.upper s.2)) := by
    refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun s t => ?_))
    obtain ⟨r, pos⟩ := of_decide_eq_true (List.all_eq_true.1 ok s t)
    have : x.kind.reads.all fun s => let q := KL.Menu.maskKey x.kind s; (KL.Menu.maskIn (KL.Menu.masksAt fs) i x.kind s).isSome ∧ (q.1 → q.2 ≠ "mask/d0") := by
      cases x.kind <;> same_terms
    obtain ⟨a, b⟩ := of_decide_eq_true (List.all_eq_true.1 this _ r); obtain ⟨m, a⟩ := Option.isSome_iff_exists.1 a
    have k := List.mem_of_find?_eq_some a; have v := of_decide_eq_true (List.find?_some (p := fun m : KL.Menu.Mask => m.key = _) a)
    rw [a]; refine Tallied.upper ?_ pos
    generalize KL.Menu.maskKey _ _ = q at *; obtain ⟨_ | _, _⟩ := q <;> cases v
    exacts [((tallied f u).1 m (.tail _ k)).1, ((tallied f u).2 lt m ((List.mem_cons.1 k).resolve_left fun z => b rfl (z ▸ rfl))).1]
  dsimp only; split; · exact sizes
  refine .cons (Rowed.switch ?_) sizes
  obtain ⟨q, a, k, b, v, w⟩ : ∃ q ∈ kinds, ∃ k ∈ q.2, let key := KL.Menu.switchKey x.kind; key = "mask/" ++ (q.1 ++ "/" ++ k) ∧ key ∉ ["mask/routed0", "mask/s0"] := by
    revert ‹¬_›; unfold kinds KL.Menu.switchKey; cases Depth.far <;> cases x.kind <;> decide +kernel
  rw [if_neg w, v, without_front]; simpa only [toString, String.append_assoc, String.append_empty, if_true] using rowed_switch f lt a b
omit f u
variable [R : Menu.Reach] [B : Hybrid.Bounds] {weight} (r : Ready H weight c)
include r
theorem states_lines (read : (KL.Menu.narrowing ⟨some c⟩).isSome) (cheap : KL.Menu.affordable Depth.budgets (KL.Menu.families ⟨some c⟩)) :
    let X := KL.Menu.more ⟨some c⟩; States H (narrowing.V >>= fun _ => budgets.V) (X.rules.Passes X.data) :=
  let ⟨_, _, _, e, u⟩ := r.sizes; let ⟨_, l⟩ := Option.isSome_iff_exists.1 read
  ((says_narrowing r.filing u l).bind fun _ p => (says_budgets r.filing u (e ▸ rfl)).mono fun _ => And.intro p).given
    fun p _ _ k => (more_iff l u.made.2.1 cheap k.1 k.2.1 p.1 p.2).symm
end Readable.Menu.Said
