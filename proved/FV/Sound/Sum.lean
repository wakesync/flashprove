-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Lower/Sum.lean is sound. -/
import FV.Lower.Sum
import FV.Sound.Job
import FV.Sound.Through
namespace FV.Low
open KL (Var Env Ok sumOver)
variable {R : Base} {ν : Values}

theorem const_ok {words} : (const R words).Post ν fun r => ∀ i < words.length, (ν r).tab (R.on ν) i = (R.on ν).ofWord (words.getD i 0) := by
  refine emit_ok.mono fun r h i hi => ?_
  replace h : ν r = Op.Sum.constants (R.on ν) (words.flatMap fun n => [n % 2 ^ 64, n / 2 ^ 64]) := by cases R <;> exact h
  rw [h, Op.Sum.constants, Val.tab_table _ (by simpa using hi)]
  refine congrArg _ ?_
  clear h hi
  induction words generalizing i with
  | nil => rfl
  | cons n l ih => cases i with
    | zero => exact Nat.mod_add_div _ _
    | succ i => exact ih i

theorem limbs_ok {q table rows stride n} : (limbs q table rows stride n).Post ν fun r => ∀ i < rows, (ν r).tab (.late (ν q).half) i =
    ((∑ j ∈ Finset.range n, ((ν table).f (stride * i + j)).valMinAbs * 2 ^ (64 * j) : ℤ) : ZMod (2 * (ν q).half + 1)) :=
  emit_ok.mono fun _ h _ hi => h ▸ Val.tab_table (R := .late (ν q).half) _ hi

namespace Sums
open Op.Sum (At Nest through term)

theorem through_fuse {K : Type} [AddCommMonoid K] (f : At → K) (l : Loop) : ∀ ms, through f (fuse l ms) = through f (l :: ms)
  | [] => rfl
  | m :: ms => funext fun p => by
    unfold fuse; split_ifs with h
    · rw [Op.Sum.through_fuse, ← h]
    · rw [Op.Sum.through_swap, through, through_fuse f l ms, ← through]
theorem through_fused {K : Type} [AddCommMonoid K] (f : At → K) (ls) : through f (fused ls) = through f ls := by
  have (ms : List Loop) : through f (ms.foldr fuse []) = through f ms := by
    induction ms with
    | nil => rfl
    | cons m ms ih => funext p; rw [List.foldr_cons, through_fuse, through, ih, through]
  simp only [fused]
  rw [this, Op.Sum.through_perm f (List.mergeSort_perm ..), Op.Sum.through_filter]

theorem through_forwards {K : Type} [AddCommMonoid K] (f : Signed → K) (ls : List (ℕ × Signed)) :
    ∀ p s, ((forwards ls p).map fun q => through f q.2 (q.1 + s)).sum = through f ls (p + s) := by
  induction ls with
  | nil => simp [forwards]
  | cons l ls ih =>
    intro p s
    have kept (m : ℕ × Signed) (p) : (((forwards ls p).map fun q => (q.1, m :: q.2)).map fun q => through f q.2 (q.1 + s)).sum = through f (m :: ls) (p + s) := by
      simp only [List.map_map, Function.comp_def, through, add_assoc, ← ih p]
      induction forwards ls p <;> simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero, List.map_cons, List.sum_cons, Finset.sum_add_distrib, *]
    unfold forwards; split_ifs
    · exact kept ..
    · rw [kept, through, through, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => congrArg _ ?_
      obtain ⟨k, hk⟩ : ∃ k, l.1 - 1 = i + k := ⟨l.1 - 1 - i, by have := Finset.mem_range.1 hi; omega⟩
      simp only [hk, Nat.add_sub_cancel_left, add_smul, smul_neg]; abel
    · rw [through]
      induction l.1 with
      | zero => rfl
      | succ n more => simp only [List.range_succ, List.flatMap_append, List.map_append, List.sum_append, more, List.flatMap_singleton, ih, Finset.sum_range_succ, add_right_comm p s]

/-- What the place p adds to entry k. -/
noncomputable def Reads.term (R : Base) (ν : Values) (x : Reads) (k : ℕ) (p : Signed) : (R.on ν).K :=
  let v (i : ℕ) := (x.args.map ν).getD i .none
  if p.1 = k then Op.Sum.term (x.args.length + 1) x.step x.mask ((v 0).tab (R.on ν)) ((v 1).tab (R.on ν)) (v 2).byte k p.toAt else 0

theorem reads_ok {fs x} (h : reads fs = some x) (e : Env) (k : ℕ) (o : ℤ) :
    x.term R ν k (o, x.a.val e, x.b.val e, x.g.val e) = if o = k then product R ν fs e else 0 := by
  refine ite_congr rfl (fun same => ?_) fun _ => rfl
  obtain rfl : o = k := same
  unfold reads at h; split at h
  · cases h; simp [term, Signed.toAt, Fac.val, Kind.val]
  · cases h; simp [term, Signed.toAt, Fac.val, Kind.val]
  · obtain ⟨power, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h; rw [power]; simp [term, Signed.toAt, Fac.val, Kind.val]
  · cases h

noncomputable def Ready.val (R : Base) (ν : Values) (x : Ready) (k : ℕ) : (R.on ν).K := x.nest.val (R.on ν) (x.args.map ν) k
/-- The nests take just their own arguments, and add up to g. -/
structure Make (R : Base) (ν : Values) (g : ℕ → (R.on ν).K) (l : List Ready) : Prop where
  args : ∀ x ∈ l, x.nest.width = x.args.length + 1 ∧ x.args ≠ []
  sum : ∀ k, (l.map (·.val R ν k)).sum = g k

def signed : At →+ Signed := let c := Nat.castAddMonoidHom ℤ; c.prodMap (c.prodMap (c.prodMap c))
theorem signed_toAt {p : Signed} (h : p.natural) : signed p.toAt = p := by
  simp only [Signed.natural, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [signed, Signed.toAt, h]

theorem arranged_ok {x q} : (arranged R x q).Post ν fun y =>
    y.args = x.args ∧ y.nest.width = x.args.length + 1 ∧ ∀ k, y.val R ν k = through (x.term R ν k) q.2 q.1 := by
  mb need_ok => _ ⟨first, strides⟩
  mb need_ok => _ same
  refine .pure ⟨rfl, rfl, fun k => ?_⟩
  have loops : q.2 = (q.2.map fun l => (l.1, l.2.toAt)).map fun l => (l.1, signed l.2) := by
    rw [List.map_map]; exact (List.map_id _).symm.trans (List.map_congr_left fun l hl => by simp [signed_toAt (strides l hl)])
  conv_rhs => rw [loops, ← signed_toAt first, Op.Sum.through_map]
  simp only [Ready.val, Nest.val]
  rw [← Op.Sum.through_filter, Op.Sum.through_perm _ (List.isPerm_iff.1 same), through_fused]
  congr 1; funext p
  by_cases h : p.1 = k <;> simp [Reads.term, term, signed, Signed.toAt, h]

/-- A sum over variables of a function of affine places is a nest. -/
theorem sumOver_through {K : Type} [AddCommMonoid K] (f : Signed → K) (place : Env → Signed) (stride : Var → Signed)
    (moves : ∀ e v i, e v = 0 → place (Function.update e v i) = place e + i • stride v) :
    ∀ (vs : List Var) (e : Env), vs.Nodup → (∀ v ∈ vs, e v = 0) → sumOver vs (fun e => f (place e)) e = through f (vs.map fun v => (v.top + 1, stride v)) (place e)
  | [], _, _, _ => rfl
  | v :: vs, e, nodup, zero => by
    rw [List.nodup_cons] at nodup
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sumOver_through f place stride moves vs _ nodup.2 fun u hu => ?_, moves _ _ _ (zero v (by simp))]
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hu nodup.1), zero u (by simp [hu])]

theorem val_update (a : Lin) {e : Env} {v} (i) (zero : e v = 0) : a.val (Function.update e v i) = a.val e + i * a.weight v := by
  rw [a.val_without v, a.val_without (e := e) v, zero, Lin.val_congr (e' := e) fun u hu => Function.update_of_ne (ne_of_mem_of_not_mem hu (a.not_mem_without v)) ..]
  simp [mul_comm]

theorem inOrder_ok {j} : (inOrder R j).Post ν (Make R ν fun k => j.val R ν [(k : ℤ)]) := by
  mb found_ok => x read
  mb need_ok => _ ⟨coef, out, nodup⟩
  generalize j.out.headD default = o at out
  mb M.Post.any => _ -
  have some : x.args ≠ [] := by unfold reads at read; split at read <;> (try split at read) <;> cases read <;> simp
  refine (M.Post.mapM fun q _ => arranged_ok).mono fun l each => ?_
  have all {qs l} (each : List.Forall₂ (fun (q : Signed × List (ℕ × Signed)) (y : Ready) => y.args = x.args ∧ y.nest.width = x.args.length + 1 ∧
      ∀ k, y.val R ν k = through (x.term R ν k) q.2 q.1) qs l) : Make R ν (fun k => (qs.map fun q => through (x.term R ν k) q.2 (q.1 + 0)).sum) l := by
    induction each with
    | nil => exact ⟨by simp, by simp⟩
    | cons h _ ih => exact ⟨List.forall_mem_cons.2 ⟨h.1 ▸ ⟨h.2.1, some⟩, ih.args⟩, fun k => by simp only [List.map_cons, List.sum_cons, ih.sum, h.2.2, add_zero]⟩
  refine ⟨(all each).args, fun k => ?_⟩
  rw [(all each).sum, through_forwards, add_zero]
  refine (sumOver_through _ (fun e => (o.val e, x.a.val e, x.b.val e, x.g.val e)) _ (fun e v i zero => ?_) _ _ nodup fun _ _ => rfl).symm.trans ?_
  · simp only [val_update _ _ zero, Prod.smul_mk, Prod.mk_add_mk, nsmul_eq_mul]
  · simp [Job.val, coef, out, reads_ok read]

theorem ready_ok {j} : (ready R j).Post ν (Make R ν fun k => j.val R ν [(k : ℤ)]) := by
  have other {fs} (h : ∀ e, product R ν fs e = product R ν j.fs e) : (inOrder R { j with fs }).Post ν (Make R ν fun k => j.val R ν [(k : ℤ)]) := by
    rw [← Job.val_factors fun e _ => h e]; exact inOrder_ok
  unfold ready; split
  · rename_i f fs
    refine .ite (fun _ => const_ok.bind fun one h => other fun e => ?_) fun _ => inOrder_ok
    have : (ν one).tab (R.on ν) 0 = 1 := (h 0 Nat.one_pos).trans (Base.ofWord_one _)
    simp [fs, this]
  · rename_i f g fs
    have turned := other (fs := [g, f]) fun e => by simp [fs, mul_comm]
    refine .ite (fun _ => turned) fun _ => .ite (fun _ => inOrder_ok) fun _ => ?_
    mb inOrder_ok => x hx
    mb turned => y hy
    exact .pure (by split <;> assumption)
  · exact inOrder_ok

theorem Make.rolled {g l} (h : Make R ν g l) : Make R ν g (rolled l) := by
  have times (x : Ready) (n d k) : (x.times (n, d)).val R ν k = ∑ i ∈ Finset.range n, Ready.val R ν { x with nest := { x.nest with first := x.nest.first + i • d } } k := by
    unfold Ready.times; split; swap; rfl
    obtain rfl : n = 1 := ‹_›; simp
  have all (l : List Ready) (args : ∀ x ∈ l, x.nest.width = x.args.length + 1 ∧ x.args ≠ []) :
      Make R ν (fun k => (l.map (·.val R ν k)).sum) ((l.foldr roll []).map fun q => q.1.times q.2) := by
    induction l with
    | nil => exact ⟨args, fun _ => rfl⟩
    | cons x l ih =>
      obtain ⟨own, args⟩ := List.forall_mem_cons.1 args
      obtain ⟨args, sum⟩ := ih args
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, ← sum]
      generalize l.foldr roll [] = m at args
      unfold roll; split; exact ⟨by simpa [Ready.times] using own, fun _ => rfl⟩
      dsimp only; split; swap; exact ⟨List.forall_mem_cons.2 ⟨own, args⟩, fun _ => rfl⟩
      rename_i y n d _ same
      generalize y.nest.first - x.nest.first = e at same
      refine ⟨List.forall_mem_cons.2 ⟨by dsimp only [Ready.times]; split <;> exact own, (List.forall_mem_cons.1 args).2⟩, fun k => ?_⟩
      simp only [List.map_cons, List.sum_cons, times, Finset.sum_range_succ', zero_smul, add_zero]
      rw [← add_assoc, add_comm (x.val R ν k)]
      refine congrArg (· + _ + _) (Finset.sum_congr rfl fun i hi => ?_)
      have : i • d = i • e := same.2.1.elim (fun one => by simp [show i = 0 by simpa [one] using hi]) (· ▸ rfl)
      simp only [Ready.val, same.1, same.2.2, this, succ_nsmul', add_assoc]
  have made (le) := all (l.mergeSort le) fun x hx => h.args x (List.mem_mergeSort.1 hx)
  exact ⟨(made _).args, fun k => ((made _).sum k).trans ((((List.mergeSort_perm ..).map _).sum_eq).trans (h.sum k))⟩

theorem added_eq {l : List Ready} (h : ∀ x ∈ l, x.nest.width = x.args.length + 1 ∧ x.args ≠ []) (k) :
    Op.Sum.added (R.on ν) (l.map (·.nest)) ((l.flatMap (·.args)).map ν) k = (l.map (·.val R ν k)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨⟨width, some⟩, rest⟩ := List.forall_mem_cons.1 h
    simp only [List.map_cons, List.flatMap_cons, List.map_append, Op.Sum.added, List.sum_cons, ← ih rest]
    rw [List.drop_left' (by simp [width])]
    refine congrArg (· + _) ?_
    simp only [Ready.val, Nest.val, width]
    congr 1; funext p
    match x.args, some with
    | [_], _ | [_, _], _ | _ :: _ :: _ :: _, _ => simp [term]
end Sums

theorem nests_ok {size js} : (nests R size js).Post ν (Lays R ν size js) := by
  mb (M.Post.mapM fun j _ => Sums.ready_ok) => all each
  mb need_ok => _ same
  have made : Sums.Make R ν (fun k => total R ν js [(k : ℤ)]) all.flatten := by
    clear same
    induction each with
    | nil => exact ⟨by simp, by simp⟩
    | cons h _ ih => exact ⟨List.forall_mem_append.2 ⟨h.args, ih.args⟩, fun k => by simp only [List.flatten_cons, List.map_append, List.sum_append, h.sum, ih.sum]; rfl⟩
  replace made := made.rolled.rolled
  generalize Sums.rolled _ = l at made same
  refine emit_ok.mono fun r h i hi => ?_
  replace h : ν r = Op.Sum.sum (R.on ν) ((l.flatMap (·.args)).map ν) (size :: l.length :: l.flatMap (·.words)) := by cases R <;> exact h
  rw [h, Op.Sum.sum, Val.tab_table _ (by exact hi), same, Sums.added_eq made.args, made.sum]
end FV.Low
