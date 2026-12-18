-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The readers' checks give the mask and the bits, at any arrays and coins. -/
import Direct.Finish
import Protocol.Readers
namespace Readable.Direct
open KL Function

def Entail (reads : List Claim) (ts : List KL.Term) : Prop := (∀ k ∈ names ts, ∃ c ∈ reads, k ∈ names c.terms) ∧
  ∀ (p : ℕ) [Big p] (σ : Leaves (ZMod p)) ρ e, (∀ c ∈ reads, sumT σ e c.terms ρ = 0) → sumT σ e ts ρ = 0
/-- Checks that read own arrays give the mask, and the bits times coins, from other terms. -/
def Fastened (own : List ℕ) (told : ℕ) (checks : List Claim) : Prop := ∃ reads ⊆ checks, (∀ c ∈ reads, ∃ i ∈ ids c.terms, i ∈ own) ∧
  (∃ ts, mask ∉ ids ts ∧ Entail reads (one (leaf mask []) :: ts)) ∧
  ∃ ks : List KL.Name, ∃ ts, told ∉ ids ts ∧ Entail reads (⟨1, [], leaf told [] :: ks.map (.pow · 1, [])⟩ :: ts)
def _root_.Readable.Program.Pins (X : Program) : Prop := Fastened X.brought X.told X.checks ∧ X.mask = [] ∧ X.told ∈ X.own.map (·.id)
variable {own told checks reads ts} {f : KL.Name → KL.Name}
theorem sumT_moved {F : Type} [Field F] {σ : Leaves F} {ρ} (e ts) : sumT σ e (renamed f ts) ρ = sumT σ e ts (ρ ∘ f) := by
  rw [sumT, renamed, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun t _ => congrArg ((t.coef : F) * sumOver t.bound · e) (funext fun e => by
    rw [prodF, List.map_map]; exact congrArg List.prod (List.map_congr_left fun ⟨h, _⟩ _ => by cases h <;> rfl)))
theorem Entail.renamed (h : Entail reads ts) : Entail (reads.map fun c => { c with terms := renamed f c.terms }) (renamed f ts) := by
  refine ⟨names_renamed ts ▸ List.forall_mem_map.2 fun k m => ?_, fun p _ σ ρ e all => ?_⟩
  · obtain ⟨c, a, b⟩ := h.1 k m
    exact ⟨_, List.mem_map_of_mem a, names_renamed _ ▸ List.mem_map_of_mem b⟩
  · simp only [List.forall_mem_map, sumT_moved] at all ⊢; exact h.2 p σ _ e all
theorem Fastened.finish {s s' P} (run : finish s = .ok P s') (h : Fastened own told s.checks.toList) : Fastened own told P.checks := by
  obtain ⟨-, -, fed, orders, -, -, rfl⟩ := finish_ok run
  obtain ⟨reads, sub, a, ⟨ts, b, c⟩, ks, us, d, e⟩ := h
  rw [Program.arranged_eq]
  refine ⟨_, List.map_subset _ sub, List.forall_mem_map.2 fun x m => (ids_renamed x.terms).symm ▸ a x m, ⟨_, (ids_renamed ts).symm ▸ b, c.renamed⟩,
    ks.map (moving (placesOf orders)), renamed (moving (placesOf orders)) us, (ids_renamed us).symm ▸ d, ?_⟩
  simpa [Readable.renamed, comp_def, leaf] using e.renamed

/-! ## The checks of a batch -/
def settle (c : Bool) (ts : List KL.Term) : List KL.Term := (unmasked c ts).map overPrime
variable {c : Bool}
theorem settle_append (a b) : settle c (a ++ b) = settle c a ++ settle c b := by cases c <;> simp [settle, unmasked]
theorem settle_plain (h : ∀ t ∈ ts, ∀ f ∈ t.fs, halves f = none ∧ ∀ i ∈ f.1.ids, i < 2 ^ 40) : settle c ts = ts := by
  rw [settle, show unmasked c ts = ts from ?_]
  · exact (List.map_congr_left fun t m => if_pos (List.isEmpty_iff.2 (List.filterMap_eq_nil_iff.2 fun f u => (h t m f u).1))).trans (List.map_id _)
  cases c
  · refine List.filter_eq_self.2 fun t m => ?_
    simp only [ids, List.flatMap_singleton, Bool.not_eq_true', List.any_eq_false, List.forall_mem_flatMap, decide_eq_true_eq]
    exact fun f u i v w => absurd ((h t m f u).2 i v) w.1.not_gt
  refine (List.map_congr_left fun t m => congrArg (Term.mk _ _) ((List.map_congr_left fun ⟨a, _⟩ u => ?_).trans (List.map_id _))).trans (List.map_id _)
  have := (h t m _ u).2; cases a <;> simp_all [Head.reid, Head.ids, -Nat.reducePow, Nat.not_le_of_lt]
theorem ids_settle {i} (ne : i ≠ wordsNumber) (m : i ∈ ids (settle c ts)) : i ∈ ids ts := by
  obtain ⟨_, a, f, b, d⟩ := mem_ids.1 m
  obtain ⟨t, a', rfl⟩ := List.mem_map.1 a
  replace b : f ∈ t.fs := by unfold overPrime at b; dsimp only at b; split at b; exacts [b, List.mem_of_mem_filter b]
  cases c; · exact mem_ids.2 ⟨t, List.mem_of_mem_filter a', f, b, d⟩
  obtain ⟨t, u, rfl⟩ := List.mem_map.1 a'; obtain ⟨⟨g, _⟩, v, rfl⟩ := List.mem_map.1 b
  exact mem_ids.2 ⟨t, u, _, v, by cases g <;> simp only [Head.reid, Head.ids] at d ⊢ <;> grind⟩
variable {x : OwnCheck} {bits : Own} {all : List OwnCheck} {read : Own → Leaf}
def holding {F : Type} [Field F] (read : Own → Leaf) (σ : Leaves F) (x : OwnCheck) : F := ∑ i ∈ .range x.size, σ (read x.holder).id [x.first + i]
theorem hold_run (pos : 0 < x.size) (j) : ∃ vs args j', x.hold read j = ([⟨1, vs, [(.leaf (read x.holder).id, args)]⟩], j') ∧
    ∀ {F : Type} [Field F] (σ : Leaves F) ρ e fs, varsOf fs = [] →
      sumOver vs (prodF σ ρ ((.leaf (read x.holder).id, args) :: fs)) e = holding read σ x * prodF σ ρ fs e := by
  unfold OwnCheck.hold Ex.upTo holding
  rw [if_neg pos.ne']
  by_cases one : x.size = 1
  · erw [if_pos one]; exact ⟨[], _, j, rfl, fun σ ρ e fs _ => by simp [one]; exact .inl rfl⟩
  erw [if_neg one]
  refine ⟨[⟨x.size - 1, j⟩], _, j + 1, rfl, fun σ ρ e fs none => ?_⟩
  rw [sumOver_cons, Nat.sub_add_cancel pos, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => (prodF_cons ..).trans (congrArg₂ _ ?_ (prodF_env _ (by simp [none])))
  exact congrArg (σ _ [·]) ((Aff.val_add ..).trans (by simp))
theorem holds_run (pos : ∀ x ∈ all, 0 < x.size) (j) : let ts := (total (all.map (·.hold read)) j).1
    (∀ t ∈ ts, ∃ x ∈ all, ∃ args, t.fs = [(.leaf (read x.holder).id, args)]) ∧ ts.length = all.length ∧
    ∀ {F : Type} [Field F] (σ : Leaves F) ρ e, sumT σ e ts ρ = (all.map (holding read σ)).sum := by
  induction all generalizing j with
  | nil => exact ⟨nofun, rfl, fun _ _ _ => rfl⟩
  | cons x l ih =>
    obtain ⟨vs, args, j', e, v⟩ := hold_run (read := read) (pos x (.head _)) j
    obtain ⟨a, b, c⟩ := ih (fun y m => pos y (.tail _ m)) j'
    have : (total ((x :: l).map (·.hold read)) j).1 = (x.hold read j).1 ++ (total (l.map (·.hold read)) (x.hold read j).2).1 := by
      unfold total; rw [List.map_cons]; erw [List.mapM_cons]; rfl
    rw [this, e]
    exact ⟨List.forall_mem_cons.2 ⟨⟨x, .head _, _, rfl⟩, fun t m => (a t m).imp fun _ => .imp_left (.tail _)⟩, congrArg (· + 1) b,
      fun σ ρ e => by simp [c, Term.val, v σ ρ e [] rfl]⟩
/-- The rest reads neither mask nor bits, and coins are drawn. -/
def Unread (bits : Own) (read : Own → Leaf) (x : OwnCheck) : Prop := (0 < x.coin.size → x.coin.name ≠ noCoin) ∧ ∀ i ∈ [mask, (read bits).id], ∀ j,
  i ∉ ids (x.rest (fun o => read (if 0 < o.number ∧ o.number < bits.number then o else x.holder)) j).1
theorem pinned_checks (small : ∀ o, (read o).id < 2 ^ 40 ∧ (read o).id ∈ own) (zero : (read ⟨0, []⟩).id = mask) (ne : (read bits).id ≠ mask)
    (no : wordsNumber ∉ [mask, (read bits).id])
    (some : ∃ x ∈ all, 0 < x.coin.size) (each : ∀ x ∈ all, 0 < x.size ∧ (read x.holder).id ∉ [mask, (read bits).id] ∧ Unread bits read x) :
    Fastened own (read bits).id ((readersChecks bits all).map fun e => ⟨[], settle c (e read 0).1⟩) := by
  have m40 := zero ▸ small ⟨0, []⟩
  have whole x (m : x ∈ all) : ∃ vs args rest, (∀ i ∈ [mask, (read bits).id], i ∉ ids rest) ∧ let h : Factor := (.leaf (read x.holder).id, args)
      settle c (x.whole bits read 0).1 = ⟨1, vs, [h, leaf mask []]⟩ :: ((if x.coin.size = 0 then [] else
        [⟨1, vs, [h, (.pow x.coin.name 1, []), leaf (read bits).id []]⟩]) ++ rest) ∧
      settle c ((x.hold read * read bits [] - read bits []) 0).1 = [⟨1, vs, [h, leaf (read bits).id []]⟩, ⟨-1, [], [leaf (read bits).id []]⟩] ∧
      ∀ {F : Type} [Field F] (σ : Leaves F) ρ e fs, varsOf fs = [] → sumOver vs (prodF σ ρ (h :: fs)) e = holding read σ x * prodF σ ρ fs e := by
    obtain ⟨pos, -, coin, blind⟩ := each x m
    obtain ⟨vs, args, j, e, v⟩ := hold_run (read := read) pos 0
    have add (a b : Ex) j : ((a + b) j).1 = (a j).1 ++ (b (a j).2).1 := rfl
    have mul (a b : Ex) j : ((a * b) j).1 = (a j).1.flatMap fun s => (b (a j).2).1.map s.inside := rfl
    refine ⟨vs, args, _, fun i u w => blind i u _ (ids_settle (i := i) (by rintro rfl; exact no u) w), ((congrArg (settle c) (add ..)).trans (settle_append ..)).trans ((congrArg (· ++ _) ?_).trans List.cons_append), ?_, v⟩
    · refine (congrArg (settle c) ?_).trans (settle_plain ?_)
      · rw [mul, add, e, ← zero]; split <;> simp [Ex.factor, Coin.pow, pure, StateT.pure, Term.inside, one, leaf]
        exacts [rfl, ⟨_, rfl, rfl, rfl, rfl⟩]
      · split <;> simp only [List.forall_mem_cons] <;> simp [halves, leaf, Head.ids, small, m40, -Nat.reducePow]
        exact coin (by omega)
    · refine (congrArg (settle c) ?_).trans (settle_plain (by simp only [List.forall_mem_cons]; simp [halves, leaf, Head.ids, small, -Nat.reducePow]))
      erw [add, mul, e]; simp [Ex.factor, pure, StateT.pure, Term.inside, one, leaf]; rfl
  obtain ⟨form, len, added⟩ := holds_run (read := read) (fun x m => (each x m).1) 0
  have one : settle c ((total (all.map (·.hold read)) - 1) 0).1 = (total (all.map (·.hold read)) 0).1 ++ [⟨-1, [], []⟩] :=
    settle_plain (List.forall_mem_append.2 ⟨fun t m => by obtain ⟨x, -, _, e⟩ := form t m; simp [e, halves, Head.ids, small, -Nat.reducePow], by simp [Term.neg]⟩)
  obtain ⟨y, my, coin⟩ := some
  simp only [readersChecks, List.map_append, List.map_cons, List.map_map, comp_def, one]
  refine ⟨_, List.Subset.refl _, ?_, ⟨all.flatMap fun x => (settle c (x.whole bits read 0).1).tail, fun m => ?_, fun k m => ?_, fun p _ σ ρ e h => ?_⟩, [y.coin.name], ?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]
    refine ⟨fun x m => ?_, ?_, fun x m => ?_⟩
    · obtain ⟨_, _, _, -, e, -⟩ := whole x m; exact ⟨mask, by simp [e, ids, leaf, Head.ids], m40.2⟩
    · obtain ⟨t, m⟩ := List.exists_mem_of_length_pos (len ▸ List.length_pos_of_mem my)
      obtain ⟨x, -, _, e⟩ := form t m
      exact ⟨_, mem_ids.2 ⟨t, List.mem_append_left _ m, _, e ▸ List.mem_singleton_self _, .head _⟩, (small _).2⟩
    · obtain ⟨_, _, _, -, -, e, -⟩ := whole x (List.mem_of_mem_filter m); exact ⟨_, by simp [e, ids, leaf, Head.ids], (small bits).2⟩
  · rw [ids, List.flatMap_assoc] at m
    obtain ⟨x, mx, m⟩ := List.mem_flatMap.1 m
    obtain ⟨_, _, _, r, e, -⟩ := whole x mx
    have := (each x mx).2.1
    rw [e, List.tail_cons, List.flatMap_append] at m
    refine (List.mem_append.1 m).elim (fun m => ?_) (r _ (.head _))
    split at m <;> simp_all [leaf, Head.ids, eq_comm]
  · obtain ⟨t, a, b⟩ := List.mem_flatMap.1 (show k ∈ names (all.flatMap _) from m)
    obtain ⟨x, mx, a⟩ := List.mem_flatMap.1 a
    exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem mx), List.mem_flatMap.2 ⟨t, List.mem_of_mem_tail a, b⟩⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, sumT_append, added] at h
    have key : ∀ l ⊆ all, sumT σ e (l.flatMap fun x => (settle c (x.whole bits read 0).1).tail) ρ = -σ mask [] * (l.map (holding read σ)).sum := fun l => by
      induction l with
      | nil => simp
      | cons x l ih =>
        intro sub
        obtain ⟨_, _, _, -, u, -, v⟩ := whole x (sub (.head _))
        have := h.1 x (sub (.head _))
        rw [List.flatMap_cons, sumT_append, ih fun _ m => sub (.tail _ m), u, List.tail_cons] at *
        simp only [sumT_cons, Term.val, v σ ρ e [leaf mask []] rfl] at this
        simp [leaf] at this ⊢; linear_combination this
    have := h.2.1
    rw [sumT_cons, key _ (List.Subset.refl _)]
    simp [Term.val, KL.one, leaf] at this ⊢; linear_combination -σ mask [] * this
  obtain ⟨vs, args, rest, r, u, w, v⟩ := whole y my
  rw [if_neg coin.ne'] at u
  have mem := List.mem_map_of_mem (f := fun x => Claim.mk [] (settle c (x.whole bits read 0).1)) my
  refine ⟨⟨1, vs, [(.leaf (read y.holder).id, args), leaf mask []]⟩ :: rest, fun m => ?_, fun k m => ⟨_, List.mem_append_left _ mem, ?_⟩, fun p _ σ ρ e h => ?_⟩
  · have := (each y my).2.1
    refine (List.mem_append.1 m).elim (fun m => ?_) (r _ (.tail _ (.head _)))
    simp_all [leaf, Head.ids, eq_comm]
  · simpa [u, names, leaf, Head.names] using m
  · have a := h _ (List.mem_append_left _ mem)
    have b := h _ (List.mem_append_right _ (.tail _ (List.mem_map_of_mem (List.mem_filter.2 ⟨my, decide_eq_true coin⟩))))
    simp only [u, w, List.cons_append, List.nil_append, sumT_cons, Term.val, v σ ρ e [(.pow y.coin.name 1, []), leaf (read bits).id []] rfl, v σ ρ e [leaf (read bits).id []] rfl] at a b ⊢
    simp [leaf] at a b ⊢; linear_combination a - ρ y.coin.name 0 * b
end Readable.Direct
