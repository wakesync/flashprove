-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- References with implicit sums, and tables that are met as decoded. -/
import Floats.Taken
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open List Bfloat
variable [Setting] [Bfloat]
/-- A bill with the numbers of implicit sums, and their limbs. -/
structure Account extends Bill where (numbers : List ℕ) (imp : Tabs Dya → Tabs Direct.F)
abbrev Bfloat.Plan.V.bare (x : Plan.V) : Plan.V := { x with due := [] }
theorem Plated.unread {first all ys θ θ'} (P : Plated first all ys) {p : ℕ → Prop} (k : ∀ x ∈ all, x.hashed = false → ∀ j ∈ x.reads, p j)
    (e : ∀ i, p i → θ i = θ' i) : ∀ i, p i → reference all θ ys i = reference all θ' ys i := fun i lt => by
  suffices ∀ j, ∀ i, p i → settledTo all θ ys j i = settledTo all θ' ys j i from this _ i lt
  intro j; induction j with
  | zero => exact e
  | succ j ih =>
    intro i lt; simp only [settledTo, Function.update_apply]; split; swap; · exact ih i lt
    subst i; cases c : ys.find? _; · exact e _ lt
    have m := mem_of_find?_eq_some c
    exact P.setting_congr m fun x u l q _ => ih l (k x (mem_on.1 u).1 ((Site.V.frame ((P.tables _ m).2.2.2.1 x u)).2.2.2.trans
      (by simpa using (of_decide_eq_true (find?_some c :)).2)) l q)
theorem Plated.akin {first all ys θ θ' i} (P : Plated first all ys) (k : Akin all θ θ') (n : i ∉ ids (ys.filter (!·.hashed))) : θ i = θ' i :=
  k.1 i fun x m e => by_contra fun c => let ⟨y, j, o⟩ := mem_map.1 (P.sites x m).2.2.2; n (mem_map.2 ⟨y, mem_filter.2
    ⟨j, by simpa [(Site.V.frame ((P.tables y j).2.2.2.1 x (mem_on.2 ⟨m, o.symm⟩))).2.2.2] using c⟩, o.trans e⟩)
namespace Account
variable (X : Account) (Ω Ω' : Hashes) (v : Tabs Direct.F) (own rooted loose : List ℕ) (x : Plan.V) (Θ : Tabs Dya)
/-- The sums are v, and those in own count as weights. -/
abbrev given : Bill := { X.toBill with θ i := if i ∈ X.numbers then v i else X.θ i, weights := X.weights ++ own }
abbrev under : Bill := X.given (X.imp (X.toBill.exact Ω)) own
def ref : Tabs Direct.F := (X.under Ω []).ref Ω
def exact : Tabs Dya := (X.under Ω []).exact Ω
structure Ready : Prop where
  (ready : ∀ v own, (X.given v own).Ready) (low : ∀ i ∈ X.numbers, i < X.first ∧ i ∉ X.weights)
  apart : ∀ y ∈ X.all, y.hashed = false → ∀ i ∈ y.reads, i ∉ X.numbers
/-- A stage that fixes the sums in own, and reads no others. -/
structure Staged : Prop where
  (staged : (X.given 0 own).Staged rooted loose x.bare) (sub : own ⊆ X.numbers)
  due : ∀ a ∈ x.due, a.Good ∧ Tensor.reads.V a ⊆ X.integers ++ ids x.closing ++ x.stays
  fixes : ∀ i ∈ own, ∀ Θ Θ', (∀ j ∈ x.stays ++ x.loose, Θ j = Θ' j) → X.imp Θ i = X.imp Θ' i
/-- The references, but for the prescribed tables that close. -/
def but : Tabs Dya := fun i => if i ∈ x.prescribed then Θ i else X.exact Ω i
def Shown : Prop := ∃ Θ, Tame Θ ∧ Akin X.all (X.but Ω x Θ) (X.exact Ω) ∧ x.Met (X.but Ω x Θ) false
variable {X Ω Ω' v own rooted loose x Θ} (R : X.Ready) {i : ℕ}
theorem tame : Tame (X.exact Ω) := Tame.reference tame_up
theorem tame_but (t : Tame Θ) : Tame (X.but Ω x Θ) := fun i l e => by unfold but; split; exacts [t i l e, tame (X := X) (Ω := Ω) i l e]
include R
theorem Ready.plated : Plated X.first X.all X.ys := (R.ready 0 []).plated
theorem Ready.off (n : i ∉ X.numbers) : (X.given v own).exact Ω i = X.toBill.exact Ω i ∧ (X.given v own).ref Ω i = X.toBill.ref Ω i := by
  have b i (n : i ∉ X.numbers) : (X.given v own).base Ω i = X.toBill.base Ω i := by simp only [Bill.base, if_neg n]
  have e := R.plated.unread (p := (· ∉ X.numbers)) R.apart (fun i n => up_congr (named := X.named) (b i n)) i n
  refine ⟨e, ?_⟩; unfold Bill.ref tabsP Bill.exact; dsimp only; rw [e, b i n]
theorem Ready.table {y} (m : y ∈ X.ys) : y.id ∉ X.numbers := fun n => (R.low _ n).1.not_ge (R.plated.tables y m).2.1
theorem Ready.site {y} (m : y ∈ X.all) : y.id < X.lo := let ⟨z, k, e⟩ := mem_map.1 (R.plated.sites y m).2.2.2; e ▸ (R.ready 0 []).low.2.1 z k
theorem Ready.ref_number (n : i ∈ X.numbers) : X.ref Ω i = X.imp (X.toBill.exact Ω) i := ((R.ready _ []).ref_low (R.low i n).1).trans (if_pos n)
theorem Ready.up_ref : up X.named (X.ref Ω) = X.exact Ω := (R.ready _ []).up_ref
theorem Ready.ref_at {y} (m : y ∈ X.ys) (h : y.hashed) : X.ref Ω y.id = y.toGrid.table.under Ω := (R.ready _ []).ref_at m h
theorem Ready.ref_weight (m : i ∈ X.weights) (lt : i < X.first) : X.ref Ω i = X.θ i :=
  ((R.ready _ []).ref_low lt).trans (if_neg fun n => (R.low i n).2 m)
variable (T : X.Staged own rooted loose x)
include T
theorem Ready.tabled (m : i ∈ x.hashed ++ x.prescribed ∨ i ∈ x.stays ++ x.loose) : ∃ y ∈ X.ys, y.id = i := by
  simp only [mem_append] at m
  obtain (m | m) | m | m := m <;> [skip; skip; replace m := T.staged.stays m; replace m := T.staged.free m] <;>
    obtain ⟨y, m, e⟩ := mem_map.1 m <;> replace m := mem_of_mem_filter m
  exacts [⟨y, T.staged.closes m, e⟩, ⟨y, T.staged.closes m, e⟩, ⟨y, m, e⟩, ⟨y, m, e⟩]
/-- What a stage reads is fixed by the roots so far. -/
theorem Ready.fixed (e : ∀ y ∈ X.ys, y.id ∈ x.roots rooted → Ω'.bits (Table.asHashed.V y.toGrid.table) = Ω.bits (Table.asHashed.V y.toGrid.table)) :
    ∀ i ∈ x.here (X.weights ++ own), X.ref Ω' i = X.ref Ω i := fun i m => by
  have f := (R.ready 0 own).fixed T.staged e
  by_cases n : i ∈ X.numbers; swap; · exact (R.off n).2.trans (((R.off n).2.symm.trans (f i m)).trans ((R.off n).2.trans (R.off n).2.symm))
  have o : i ∈ own := by
    by_contra o; obtain ⟨y, k, rfl⟩ := R.tabled T (i := i) (by
      have := (R.low i n).2; simp only [Plan.V.here, Plan.V.left, mem_append] at m ⊢; tauto)
    exact R.table k n
  rw [R.ref_number n, R.ref_number n]; refine T.fixes i o _ _ fun j k => ?_
  obtain ⟨y, u, rfl⟩ := R.tabled T (.inr k)
  rw [← (R.off (v := 0) (own := own) (R.table u)).1, ← (R.off (v := 0) (own := own) (R.table u)).1, ← (R.ready ..).up_ref, ← (R.ready ..).up_ref]
  exact up_congr (f _ (by simp only [Plan.V.here, Plan.V.left, mem_append] at k ⊢; tauto))
theorem Ready.dueIn {a} (m : a ∈ x.due) (k : i ∈ Tensor.reads.V a) : i ∈ X.integers ++ x.roots rooted ∨ i ∈ x.prescribed := by
  have r := @T.staged.roots.mem_iff _ i; have := (T.due a m).2 k; simp only [mem_append] at *
  refine this.elim (Or.rec (.inl <| .inl ·) fun u => ?_) fun u => .inl (.inr (r.2 (.inr u)))
  obtain ⟨y, j, rfl⟩ := mem_map.1 u; have := x.part j; split at this; exacts [.inl (.inr (r.2 (.inl this))), .inr this]
theorem Ready.within (m : i ∈ X.integers ++ x.roots rooted ∨ i ∈ x.prescribed) : i ∈ x.here (X.weights ++ own) :=
  (R.plated.mem_here T.staged).2 (m.imp (fun m => mem_append.2 ((mem_append.1 m).imp_left (T.staged.whole ·))) (mem_append_left _))
theorem Ready.under (m : i ∈ x.here (X.weights ++ own)) : i < X.lo := (R.ready 0 own).here T.staged i m
theorem Ready.was (m : i ∈ rooted ++ loose) : i ∈ x.here (X.weights ++ own) := (R.plated.mem_here T.staged).2
  ((mem_append.1 m).imp (mem_append_right _ <| mem_append_right _ ·) (T.staged.loose ·))
theorem Ready.met {Θ' b} (t : Tame Θ) (t' : Tame Θ') (e : ∀ i ∈ x.here (X.weights ++ own), Θ i = Θ' i) (h : x.Met Θ b) : x.Met Θ' b :=
  { R.plated.met T.staged t t' e { h with due := nofun } with
    due a m η r := (T.due a m).1.val_reads (fun i k => e i (R.within T (R.dueIn T m k))) ▸ h.due a m η r }
/-- **A stage's tables as decoded.** -/
theorem Ready.shown {θ} (one : X.One) (e : ∀ i < X.lo, i ∉ x.prescribed → θ i = X.ref Ω' i) (met : x.Met (up X.named θ) false) :
    Akin X.all (up X.named θ) ((X.under Ω' own).beside Ω' (up X.named θ)) ∧
    ∀ Ω, (∀ i ∈ x.here (X.weights ++ own), X.ref Ω i = X.ref Ω' i) → X.Shown Ω x := by
  have Q := R.ready (X.imp (X.toBill.exact Ω')) own; have akin := (Q.sound T.staged one e { met with due := nofun }).1
  refine ⟨akin, fun Ω f => ⟨up X.named θ, tame_up, ⟨fun i u => if_neg fun m => ?_, fun y m a k η r => ?_⟩, R.met T tame_up (tame_but tame_up) (fun i m => ?_) met⟩⟩
  · obtain ⟨y, o, rfl⟩ := mem_map.1 m; rw [mem_filter] at o
    obtain ⟨z, a, b, c⟩ := R.plated.exists_site (T.staged.closes o.1) (by simpa using o.2); simp [u z a b] at c
  · obtain ⟨_, g, u, -⟩ := (R.plated.good y m).output a k
    by_cases c : y.id ∈ x.prescribed; swap; · exact g.val_reads fun i j => if_neg (u i j ▸ c)
    have h := R.within T (.inr c)
    refine (g.val_reads fun i j => if_pos (u i j ▸ c)).trans ((akin.2 y m a k η r).trans (g.val_reads fun i j => ?_))
    rw [u i j, Q.beside_eq, if_pos (Q.here T.staged _ h), ← R.up_ref, up_congr (f _ h), R.up_ref]; rfl
  · unfold but; split; · rfl
    rw [← R.up_ref, up_congr (f i m), up_congr (e i (Q.here T.staged i m) ‹_›)]
omit T in
/-- **One valuation meets all that is shown.** -/
theorem Ready.glue {plans : List Plan.V} (ys : X.ys = closings plans) (T : ∀ x ∈ plans, ∃ own rooted loose, X.Staged own rooted loose x) :
    ∃ Θ, Tame Θ ∧ Akin X.all Θ (X.exact Ω) ∧ ∀ x ∈ plans, X.Shown Ω x → x.Met Θ false := by
  classical
  have P := R.plated; let p i (x : Plan.V) := x ∈ plans ∧ X.Shown Ω x ∧ i ∈ x.prescribed
  let Θ : Tabs Dya := fun i => if h : ∃ x, p i x then h.choose_spec.2.1.choose i else X.exact Ω i
  have own {x i} (h : p i x) : Θ i = X.but Ω x h.2.1.choose i := by
    have e : ∃ x, p i x := ⟨x, h⟩; obtain ⟨a, -, b⟩ := e.choose_spec
    obtain ⟨y, c, u⟩ := mem_map.1 b; obtain ⟨z, d, w⟩ := mem_map.1 h.2.2; replace c := mem_of_mem_filter c; replace d := mem_of_mem_filter d
    obtain rfl := inj_on_of_nodup_map P.nodup (ys ▸ mem_flatMap.2 ⟨_, a, c⟩) (ys ▸ mem_flatMap.2 ⟨_, h.1, d⟩) (u.trans w.symm)
    have : e.choose = x := by_contra fun n => @Pairwise.forall _ _ _ ⟨fun _ _ => List.Disjoint.symm⟩ (nodup_flatMap.1 (ys ▸ P.nodup.of_map _ :)).2 _ a _ h.1 n _ c d
    exact (dif_pos e).trans (.trans (by subst this; rfl) (if_pos h.2.2).symm)
  have t : Tame Θ := fun i l e => by
    simp only [Θ]; split_ifs with c; exacts [c.choose_spec.2.1.choose_spec.1 i l e, tame (X := X) (Ω := Ω) i l e]
  have akin : Akin X.all Θ (X.exact Ω) := ⟨fun i u => by
      by_cases e : ∃ x, p i x; exacts [let ⟨_, h⟩ := e; (own h).trans (h.2.1.choose_spec.2.1.1 i u), dif_neg e], fun y m a k η r => by
    obtain ⟨_, g, u, -⟩ := (P.good y m).output a k
    by_cases e : ∃ x, p y.id x; swap; · exact g.val_reads fun i j => u i j ▸ dif_neg e
    obtain ⟨_, h⟩ := e; exact (g.val_reads fun i j => u i j ▸ own h).trans (h.2.1.choose_spec.2.1.2 y m a k η r)⟩
  refine ⟨Θ, t, akin, fun x m h => ?_⟩
  obtain ⟨_, _, _, T⟩ := T x m; obtain ⟨u, k, met⟩ := h.choose_spec; have U := T.staged
  have same i (c : i ∈ X.integers ++ x.roots _ ∨ i ∈ x.prescribed) : X.but Ω x h.choose i = Θ i := c.elim (fun c =>
    have n := P.bound U (mem_append.2 ((mem_append.1 c).imp_left (U.whole ·)))
    (if_neg fun e => n (P.free U (mem_append_left _ e))).trans (.symm (dif_neg fun ⟨z, e⟩ => n (ys ▸ ids_filter (fun _ j => mem_flatMap.2 ⟨z, e.1, j⟩) e.2.2))))
    fun c => (own ⟨m, h, c⟩).symm
  have blind {a : Tensor.V} (g : a.Good) b η (r : InRange η) := (k.blind (n := 8) P.good g b r).trans (akin.blind P.good g b r).symm
  refine ⟨fun y c η r => (met.1 y c η r).move (U.closing y c).2.1 fun _ _ => congrFun (at_congr (fun _ _ => rfl) (same _ ?_)) _,
    fun a c η r => (T.due a c).1.val_reads (fun i j => same i (R.dueIn T c j)) ▸ met.2 a c η r,
    fun a c η r => blind (U.good a c) (U.exact a c).1 η r ▸ met.3 a c η r, fun y c η r => ?_⟩
  · have := x.part c; split at this; exacts [.inl (mem_append_right _ (U.roots.symm.subset (mem_append_left _ this))), .inr this]
  obtain ⟨G, -, O, -⟩ := P.sites y (U.among c)
  exact G.at r r ((tame_but u).whole _ _) (t.whole _ _) (fun _ _ => congrFun (at_congr (fun _ _ => rfl) (same _
    ((mem_append.1 (U.sites y c).1).imp_left (mem_append_right _)))) _) (fun a j => blind (G.sums a j) (O.blind a j).1 η r) (met.4 y c η r)
end Account
end Readable.Direct.Dy
