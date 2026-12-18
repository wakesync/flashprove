-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The curve silu on a part of a table is that of KL.Super. -/
import Direct.MenuPieces
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec KL.Super Readable.Menu.Hybrid
open KL.Nemotron (Pieces roundRule rounded ones)
variable [Setting] {K : Masks} {Z : Zone} {D : Dict} {p : Part.V} {c : Spec.Cell} {g : List Axes} {S : Berth K Z D p.grid c g}
  {H : Known} {a b : Tensor.V} {z z' : Spec.Ex} {x : Both} {n : Nm} {f k j : ℕ} {L : List Tensor.V} {μ : Env → ℕ → ℤ} {vs : List ℤ} {t : Grid.V}
/-- Entry i of L has the value μ (k + i). -/
def InTurn (Z : Zone) (x : Both) (D : Dict) (L : List Tensor.V) (μ : Env → ℕ → ℤ) (k : ℕ) : Prop := ∀ i (h : i < L.length), Zoned Z x D L[i] (μ · (k + i))
namespace InTurn
theorem all (h : InTurn Z x D L μ k) : List.Forall₂ (Zoned Z x D) L ((List.range L.length).map fun i e => μ e (k + i)) :=
  List.forall₂_iff_get.2 ⟨by simp, fun i a _ => by simpa using h i a⟩
theorem pick (h : InTurn Z x D L μ k) (le : vs.length ≤ L.length) : Zoned Z x D (pick.V L vs) fun e => weigh (μ e) k vs := by
  refine (Zoned.pick h.all).congr fun _ e _ _ => ?_
  generalize L.length = m at le; clear h
  induction vs generalizing k m with
  | nil => rfl
  | cons v vs ih =>
    obtain _ | m := m; · cases le
    simp [List.range_succ_eq_map, weigh, ← ih (k := k + 1) m (by simpa using le), Function.comp_def, add_assoc, add_comm 1]
theorem added (h : InTurn Z x D L μ k) : Zoned Z x D (added.V L) fun e => weigh (μ e) k (.replicate L.length 1) :=
  (Zoned.added' h.all).congr fun _ e _ _ => by rw [weigh_ones, List.map_map]; rfl
theorem drop (h : InTurn Z x D L μ k) : InTurn Z x D (L.drop j) μ (k + j) := fun i a => by
  rw [List.getElem_drop, add_assoc]; exact h _ _
theorem take (h : InTurn Z x D L μ k) : InTurn Z x D (L.take j) μ k := fun i a => by rw [List.getElem_take]; exact h _ _
theorem get (h : InTurn Z x D L μ k) (lt : j < L.length) : Zoned Z x D L[j]! (μ · (k + j)) := by rw [getElem!_pos L j lt]; exact h j lt
theorem bits (s : SitsOn Z x D t c) (w : k + j ≤ t.table.width) : InTurn Z x D (Tensor.bits.V (t.run k j)) (c.bits x.W) k := by
  rw [bits_run w]; intro i a
  simp only [List.length_map, List.length_range] at a
  simpa using (Zoned.run (first := k + i) (k := 1) s (by omega)).congr fun _ _ _ _ => by simp
theorem less {φ} (h : InTurn Z x D L μ k) (s : Zoned Z x D a φ) : InTurn Z x D (L.map (· - a)) (fun e i => μ e i - φ e) k := fun i b => by
  rw [List.getElem_map]; exact (h i _).sub s
end InTurn
section
variable {C : Silu} {W : Spec.World} {e : Env} {v : Run → ℤ} {us : Run → List ℤ}
omit [Setting]
/-- The planes less the sign. -/
def xored (C : Silu) (c : Spec.Cell) (f : ℕ) (W : Spec.World) (e : Env) (k : ℕ) : ℤ := c.bits W e k - c.bits W e (C.signAt f)
def marked (C : Silu) (c : Spec.Cell) (f : ℕ) (W : Spec.World) (e : Env) : ℕ → ℤ
  | 0 => (C.marker c f 0).val W e | j + 1 => xored C c f W e (f + C.total + j)
theorem val_xored : (C.form c f k vs).val W e = weigh (xored C c f W e) k vs := by
  simp only [Silu.form, Silu.sign, Ex.val_sub, Ex.val_mul, Ex.val_num, Cell.val_form, Cell.val_plane]
  induction vs generalizing k with
  | nil => simp [weigh]
  | cons v vs ih => simp only [weigh, ← ih, List.sum_cons, xored]; ring
theorem first_succ : C.first (k + 1) = C.first k + (1 + (C.run k).more.length) := by simp [Silu.first, List.range_succ]
theorem first_le (h : j ≤ k) : C.first j ≤ C.first k := by
  induction h with | refl => rfl | step _ ih => rw [first_succ]; omega
theorem marked_first : marked C c f W e (C.first k) = (C.marker c f k).val W e := by
  obtain _ | k := k; · rfl
  have : C.first (k + 1) = (C.first k + (C.run k).more.length) + 1 := by rw [first_succ]; omega
  rw [Silu.marker, this]; simp [marked, xored, Silu.sign, ← add_assoc]
theorem runs_eq : C.runs = (List.range C.runs.length).map C.run := List.ext_getElem (by simp) fun i h _ => by simp [Silu.run, h]
theorem weigh_append {b : ℕ → ℤ} {l} : weigh b k (vs ++ l) = weigh b k vs + weigh b (k + vs.length) l := by
  induction vs generalizing k <;> simp [weigh, *, add_assoc, add_comm 1]
theorem val_pick (h : ∀ R, (us R).length = R.more.length) :
    (C.runs.flatMap fun R => v R :: us R).length = C.first C.runs.length ∧
      (C.pick c f v us).val W e = weigh (marked C c f W e) 0 (C.runs.flatMap fun R => v R :: us R) := by
  rw [Silu.pick, Ex.val_upTo, show C.runs.flatMap _ = ((List.range C.runs.length).map C.run).flatMap _ from congrArg _ runs_eq]
  induction C.runs.length with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    simp only [List.range_succ, List.map_append, List.flatMap_append, List.length_append, weigh_append, Finset.sum_range_succ, ih.1, ← ih.2, first_succ,
      List.map_singleton, List.flatMap_singleton, List.length_cons, h, weigh, zero_add, marked_first, Ex.val_add, Ex.val_mul, Ex.val_num, val_xored]
    exact ⟨by omega, congrArg _ (congrArg _ (weigh_congr _ fun i _ => by rw [add_right_comm (C.first m), marked, ← add_assoc]))⟩
theorem val_flags : (C.pick c f v fun _ => []).val W e = weigh (fun r => (C.marker c f r).val W e) 0 (C.runs.map v) := by
  rw [show C.runs.map v = _ from congrArg _ runs_eq, List.map_map, weigh_range]; simp [Silu.pick, val_xored, weigh]
@[simp] theorem sums_xor : K.sums (C.form c f k vs) = C.form c f k vs := by simp [Silu.form, Silu.sign]
@[simp] theorem sums_later : K.sums (C.later c f) = C.later c f := by simp [Silu.later, Silu.sign]
@[simp] theorem sums_marker : K.sums (C.marker c f k) = C.marker c f k := by cases k <;> simp [Silu.marker, Silu.sign]
@[simp] theorem sums_pick : K.sums (C.pick c f v us) = C.pick c f v us := by simp [Silu.pick]
theorem free_xor {u} : u ∈ (C.form c f k vs).free ↔ u ∈ varsOf c.ixs := by frees [Silu.form, Silu.sign]
theorem free_later {u} : u ∈ (C.later c f).free ↔ 1 < C.runs.length ∧ u ∈ varsOf c.ixs := by
  free_simp [Silu.later, Silu.sign]; exact ⟨fun ⟨_, a, b⟩ => ⟨by omega, b⟩, fun ⟨a, b⟩ => ⟨0, by omega, b⟩⟩
theorem free_marker {u} : u ∈ (C.marker c f k).free ↔ u ∈ varsOf c.ixs := by cases k <;> frees [Silu.marker, Silu.sign, free_later]
theorem free_pick {u} : u ∈ (C.pick c f v us).free ↔ 0 < C.runs.length ∧ u ∈ varsOf c.ixs := by
  free_simp [Silu.pick, free_marker, free_xor]; exact ⟨fun ⟨_, a, b⟩ => ⟨by omega, b⟩, fun ⟨a, b⟩ => ⟨0, a, b⟩⟩
theorem firsts_eq : ((C.runs.map (1 + ·.more.length)).scanl (· + ·) 0).dropLast = (List.range C.runs.length).map C.first ∧
    (C.runs.map (1 + ·.more.length)).sum = C.first C.runs.length := by
  have (l : List ℕ) (s : ℕ) : (l.scanl (· + ·) s).dropLast = (List.range l.length).map fun r => s + (l.take r).sum := by
    induction l generalizing s with
    | nil => rfl
    | cons y l ih => rw [List.scanl_cons, List.dropLast_cons_of_ne_nil (by simp), ih]; simp [List.range_succ_eq_map, add_assoc]
  have e : C.runs.map (1 + ·.more.length) = (List.range C.runs.length).map fun j => 1 + (C.run j).more.length := (congrArg _ runs_eq).trans List.map_map
  rw [this, List.length_map, e]
  exact ⟨List.map_congr_left fun r m => by rw [← List.map_take, List.take_range, min_eq_left (List.mem_range.1 m).le, zero_add]; rfl, rfl⟩
end
variable [Booked]
theorem Tending.forIn {α} {S : Berth K Z D t c g} {l : List α} {m : α → RV PUnit} {q : α → Prop} [DecidablePred q] {r : α → Spec.Ex}
    (h : ∀ y ∈ l, ¬q y → Tending S H (m y) [] { zero := [r y] } {} fun _ _ => True) :
    Tending S H (forIn l PUnit.unit fun y _ => if q y then Pure.pure (.yield ⟨⟩) else m y >>= fun _ => Pure.pure (.yield ⟨⟩)) []
      { zero := (l.filter (¬q ·)).map r } {} fun _ _ => True := by
  induction l with
  | nil => exact pure fun _ _ _ => trivial
  | cons y l ih =>
    have ih := ih fun y j => h y (.tail _ j)
    rw [List.forIn_cons]; by_cases c : q y
    · rw [if_pos c, List.filter_cons_of_neg (by simpa)]; exact ih
    · rw [if_neg c, List.filter_cons_of_pos (by simpa)]; exact step (k := fun _ => _) (h y (.head _) c) ih
def siluBits (C : Silu) : ℕ := ((C.most.toNat + 1) * 2 ^ (C.slope - C.shift)).size
def SiluFits (C : Silu) : Prop := 1 < C.runs.length ∧ (0 < C.slope ∧ C.slope ≤ C.cut ∧ C.cut + C.held < C.total) ∧ (0 < C.shift ∧ C.shift ≤ 38 ∧ siluBits C ≤ 88) ∧
  ((C.runs.map (·.width)).eraseDups.sortBy fun a b => a ≤ b).dropLast = (List.range C.total).filter (· ∈ C.runs.map (·.width))
instance {C} : Decidable (SiluFits C) := by unfold SiluFits; infer_instance
omit [Setting] [Booked] in
theorem silu_fits : (∀ finer, SiluFits (xSilu finer)) ∧ SiluFits bcSilu ∧ ∀ finer, SiluFits (zSilu finer) := by decide +kernel
theorem Tending.silu {C : Silu} (n) (F : Fielded p (siluFields C) f) (ok : SiluFits C) (o : K.stored n) (h : Feeds S H a z) :
    Tending S H (silu.V p C a) [n] { zero := C.all c f z (.leaf n c.ixs), within := [whole n c.ixs] }
      { within := [(n, c.ixs, -2 ^ siluBits C, 2 ^ siluBits C)] } fun y x => S.Named x n y := by
  obtain ⟨two, ⟨s0, s1, s2⟩, ⟨h0, h1, h2⟩, sorted⟩ := ok
  have m : 2 ≤ C.first C.runs.length := by have := first_le (C := C) two; simp only [first_succ] at this; omega
  have w := F.width; have fld := F.field; have pl := S.plain
  simp only [siluFields, firsts_eq.2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.forall_mem_cons] at w fld
  simp only [offset, String.reduceEq, if_true, if_false, List.map_cons, List.mem_cons, or_true, true_or, add_zero] at fld
  have at' : C.signAt f = f + (C.total + (C.first C.runs.length - 1)) := by unfold Silu.signAt; omega
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := fld
  replace e3 : _ = p.grid.run (C.signAt f) 1 := at' ▸ e3
  replace e4 : _ = p.grid.run (C.signAt f + 1) 1 := e4.trans (by congr 1; omega)
  replace e5 : _ = p.grid.run (C.signAt f + 2) C.shift := e5.trans (by congr 1; omega)
  unfold silu.V; extract_lets sign past one offs laid firsts later marks start slope zero number u
  have top : Tensor.top.V (p.grid.run (f + C.total) (C.first C.runs.length - 1)) 1 = p.grid.run (C.signAt f - 1) 1 := by
    rw [Tensor.top.V, from_run (by omega), bits_run (by omega), List.length_map, List.length_range]; congr 1 <;> omega
  have fs : firsts = (List.range C.runs.length).map C.first := firsts_eq.1
  have lo : offs.length = C.total := by simp only [offs, e1, bits_run (show f + C.total ≤ p.grid.table.width by omega), List.length_map, List.length_range]
  have ll : laid.length = C.first C.runs.length - 1 := by
    simp only [laid, e2, bits_run (show f + C.total + (C.first C.runs.length - 1) ≤ p.grid.table.width by omega), List.length_map, List.length_range]
  have lm : marks.length = C.first C.runs.length := by simp only [marks, List.length_cons, ll]; omega
  have lt r (i : r < C.runs.length) : C.first r + (C.run r).more.length < C.first C.runs.length := by
    have := first_le (C := C) i; rw [first_succ] at this; omega
  have plane {x} (s : S.Has x) k (i : k < p.grid.table.width) : Zoned Z x D (p.grid.run k 1) ((c.plane k).val x.W) :=
    (Zoned.run s.2 i).congr fun _ _ _ _ => by simp
  have sg {x} (s : S.Has x) : Zoned Z x D sign ((C.sign c f).val x.W) := by simp only [sign, e3]; exact plane s _ (by omega)
  have ps {x} (s : S.Has x) : Zoned Z x D past ((C.level c f).val x.W) := by simp only [past, e4]; exact plane s _ (by omega)
  have on {x} (s : S.Has x) : Zoned Z x D one fun e => 1 - 2 * (C.sign c f).val x.W e := Zoned.ofNat.sub (Zoned.ofNat.mul (sg s))
  have of {x} (s : S.Has x) : InTurn Z x D offs (xored C c f x.W) f := by simp only [offs, e1]; exact (InTurn.bits s.2 (by omega)).less (sg s)
  have la {x} (s : S.Has x) : InTurn Z x D laid (xored C c f x.W) (f + C.total) := by simp only [laid, e2]; exact (InTurn.bits s.2 (by omega)).less (sg s)
  have lr {x} (s : S.Has x) : Zoned Z x D later ((C.later c f).val x.W) := by
    refine (Zoned.added (f := fun i e => xored C c f x.W e (f + C.total + (i - 1))) fun i j => (la s).get ?_).congr fun _ e _ _ => ?_ <;>
      rw [fs, ← List.map_tail, List.tail_range, List.range'_eq_map_range, List.map_map] at *
    · obtain ⟨r, q, rfl⟩ := List.mem_map.1 j; have := lt (1 + r) (by have := List.mem_range.1 q; omega)
      have := first_succ (C := C) (k := r); rw [add_comm r 1] at this; simp only [Function.comp]; omega
    · rw [Silu.later, Ex.val_upTo, List.map_map]
      refine (show _ = ∑ r ∈ .range _, _ from rfl).trans (Finset.sum_congr rfl fun r _ => ?_)
      have := first_succ (C := C) (k := r)
      simp only [Function.comp, add_comm 1 r, xored, Silu.sign, Ex.val_sub, Cell.val_plane]; congr 2; omega
  have mk {x} (s : S.Has x) : InTurn Z x D marks (marked C c f x.W) 0 := fun i j => by
    obtain _ | i := i
    · exact ((on s).sub (lr s)).congr fun _ _ _ _ => by simp [marked, Silu.marker]
    · exact (la s i (by simpa [marks] using j)).congr fun _ _ _ _ => by rw [zero_add, marked]
  have mr {x} (s : S.Has x) r (i : r < C.runs.length) : Zoned Z x D marks[C.first r]! ((C.marker c f r).val x.W) :=
    ((mk s).get (by have := lt r i; omega)).congr fun _ _ _ _ => by rw [zero_add, marked_first]
  have pk {x} (s : S.Has x) (v : Run → ℤ) (us : Run → List ℤ) (k : ∀ R, (us R).length = R.more.length) :
      Zoned Z x D (pick.V marks (C.runs.flatMap fun R => v R :: us R)) ((C.pick c f v us).val x.W) :=
    ((mk s).pick (by rw [(val_pick (c := c) (f := f) (W := x.W) (e := 0) k).1, lm])).congr fun _ _ _ _ => (val_pick k).2.symm
  have nb {x} (s : S.Has x) low k v (i : low + k ≤ C.total) : Zoned Z x D (number low k v) ((C.form c f (f + low) ((List.range k).map v)).val x.W) :=
    ((of s).drop.pick (by simp; omega)).congr fun _ _ _ _ => val_xored.symm
  have st {x} (s : S.Has x) : Zoned Z x D start ((C.start c f).val x.W) := by
    have e (R : Run) : R.more.mapIdx (fun i _ => (2 : ℤ) ^ (R.width - C.cut + i)) = (List.range R.more.length).map fun i => 2 ^ (R.width - C.cut + i) :=
      List.ext_getElem (by simp) (by simp)
    simp only [start, e]
    exact ((pk s _ _ (by simp)).add (Zoned.ofNat.pow.mul (ps s))).congr fun _ _ _ _ => by simp [Silu.start]
  have rd {x} (s : S.Has x) : Zoned Z x D u ((C.read c f).val x.W) :=
    ((st s).add (nb s _ _ _ s2.le)).congr fun _ _ _ _ => by simp [Silu.read, Silu.offset]
  have sl {x} (s : S.Has x) : Zoned Z x D slope ((C.slopes c f).val x.W) :=
    ((pk s _ _ (by simp)).sub (Zoned.ofNat.pow.mul (ps s))).congr fun _ _ _ _ => by simp [Silu.slopes]
  have lv {x} (s : S.Has x) : Zoned Z x D (u - zero) ((C.lever c f).val x.W) :=
    ((rd s).sub ((pk s _ _ (by simp)).add ((Zoned.ofNat.mul .intCast).mul (ps s)))).congr fun _ _ _ _ => by simp [Silu.lever]
  have pu {x} (s : S.Has x) : Zoned Z x D (2 ^ (C.slope - 1) * u + number (C.cut - C.slope) C.slope fun i => (2 ^ i + 1) / 2) ((C.plus c f).val x.W) :=
    ((Zoned.ofNat.pow.mul (rd s)).add (nb s _ _ _ (by omega))).congr fun _ _ _ _ => by simp [Silu.plus]
  have pos : 0 < C.runs.length := by omega
  have hz := h.free
  have ws : Wears sign (Grid.sized.V p.grid) := by simp only [sign, e3]; exact .run S.fair
  have nt {x} (s : S.Has x) := nb s 0 C.total (2 ^ ·) (by omega)
  clear_value u number zero slope start marks later firsts laid offs one past sign
  rw [e1, e2, top]
  refine (step (bit (C.sign c f + C.later c f) ⟨.mul, by frees [Silu.sign, free_later]⟩ fun x s _ => ((sg s).add (lr s)).congr fun _ _ _ _ => by simp [Silu.sign]) <|
    step (R := { zero := ((List.range C.total).filter (· ∈ C.runs.map (·.width))).map (fun w =>
      C.pick c f (fun R => if R.width = w then 1 else 0) (fun _ => []) * C.form c f (f + w) (List.replicate (C.total - w) 1)) }) ?_ <|
    step (R := { zero := ((List.range C.runs.length).filter fun r => (C.run r).more ≠ []).map (fun r =>
      (1 - 2 * C.sign c f - C.marker c f r) * C.form c f (f + C.total + C.first r) ((C.run r).more.map fun _ => 1)) }) ?_ <|
    step (product (C.level c f * (C.sign c f + 1 - c.plane (C.signAt f - 1))) ⟨.mul, by frees [Silu.sign, Silu.level]⟩ fun x s _ => ⟨_, _, ps s,
      ((sg s).add .ofNat).sub (plane s _ (by omega)), by simp [Silu.sign, Silu.level]⟩) <|
    step (product ((1 - C.level c f - C.sign c f) * Nemotron.ones c (f + (C.cut + C.held)) (C.total - (C.cut + C.held))) ⟨.mul, by frees [Silu.sign, Silu.level]⟩
      fun x s _ => ⟨_, _, (Zoned.ofNat.sub (ps s)).sub (sg s), (InTurn.bits s.2 (by omega)).drop.added, fun e => by
        simp [Silu.sign, Silu.level, weigh_ones, bits_run (show f + C.total ≤ p.grid.table.width by omega)]⟩) <|
    step (rule rfl (.num (2 ^ C.cut) * C.start c f + C.offset c f 0 C.total - C.sign c f - z)
      ⟨.sub rfl, by frees [Silu.sign, Silu.start, Silu.level, Silu.offset, free_xor, free_pick]⟩ fun x s k => ?_) <|
    (spare rfl _ fun x s _ => (sl s).1).bind fun y => (spare rfl _ fun x s _ => (lv s).1).bind fun y' =>
      shift' (p := Part.part.V p "shift") (z := C.top c f) (f := C.signAt f + 2) (k := C.shift) n ⟨?_, by simp [Part.part.V]; omega⟩ ⟨h0, by unfold siluBits at h2; omega⟩ o
        ⟨by frees [Silu.top, Silu.slopes, Silu.lever, Silu.plus, Silu.read, Silu.start, Silu.offset, Silu.level, free_xor, free_pick], fun x s k => ?_⟩
        fun x s k => ⟨_, _, k.1.2.on.mul k.2.on, pu s⟩).same .rfl ?_ ?_
  · rw [silence.V, sorted]
    refine forM fun w q => product _ ⟨.mul, by frees [free_xor, free_pick]⟩ fun x s _ => ⟨_, _,
      InTurn.pick (μ := fun e r => (C.marker c f r).val x.W e) (k := 0) (fun i j => ?_) (by simp [flags, fs]), (of s).drop.added, fun e => ?_⟩
    · simp only [fs, List.getElem_map, List.getElem_range, zero_add]; exact mr s i (by simpa [fs] using j)
    · simp [val_flags, val_xored, lo, flags, Function.comp_def]
  · have e : C.runs.zip firsts = (List.range C.runs.length).map fun r => (C.run r, C.first r) := by
      rw [fs, ← List.zip_map', ← runs_eq]
    rw [e, List.forIn_map]
    refine (Tending.forIn (q := fun r => (C.run r).more.isEmpty = true) (r := fun r => (1 - 2 * C.sign c f - C.marker c f r) *
      C.form c f (f + C.total + C.first r) ((C.run r).more.map fun _ => 1)) fun r q _ => product _ ⟨.mul, by frees [Silu.sign, free_xor, free_marker]⟩
      fun x s _ => ⟨_, _, (on s).sub (mr s r (List.mem_range.1 q)), (mk s).drop.take.added, fun e => ?_⟩).same .rfl ((congrArg (fun l => Same { zero := l } _) ?_).mpr .rfl) .rfl
    · have := lt r (List.mem_range.1 q)
      simp only [Masks.sums_mul, Masks.sums_sub, Masks.sums_ofNat, sums_marker, sums_xor, Silu.sign, Masks.sums_plane, Ex.val_mul, Ex.val_sub, val_xored,
        List.length_take, List.length_drop, lm, min_eq_left (show (C.run r).more.length ≤ C.first C.runs.length - (C.first r + 1) by omega), List.map_const']
      exact congrArg₂ _ (by simp) (weigh_congr _ fun i _ => by rw [zero_add, add_right_comm (C.first r), marked, ← add_assoc])
    · simp
  · have q := ((((Zoned.ofNat (k := 2)).pow (k := C.cut)).mul (st s)).add (nt s)).sub (sg s)
    refine ⟨(q.sub (h.on x s k)).congr fun _ _ _ _ => by simp [Silu.start, Silu.level, Silu.offset, Silu.sign], (Wears.left (Wears.right ?_ ?_).2 (h.on x s k).fair).2⟩
    exacts [((Zoned.ofNat (k := 2).pow.mul (st s)).add (nt s)).fair, ws]
  · simpa [Part.part.V, offset, toString, String.append_assoc] using e5
  · exact ((k.1.2.on.mul k.2.on).add (pu s)).congr fun _ _ _ _ => by
      simp [Silu.top, Silu.slopes, Silu.lever, Silu.plus, Silu.read, Silu.start, Silu.offset, Silu.level]
  · rw [min_eq_left (by omega)]; same_rules [Silu.all, Silu.rules]
  · same_rules [siluBits]
end Readable.Direct.Super
