-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NarrowGives.lean: values for the words of lines, part by part. -/
import KL.NarrowMet
namespace KL.Narrow
open Spec
theorem pathy_append {a b : String} (h : pathy a) : pathy (a ++ b) := by
  unfold pathy at *; obtain ⟨c, e, -⟩ := (Option.any_eq_true ..).1 h
  rwa [String.toList_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]
theorem names_append (a b) : names (a ++ b) = names a ++ names b := List.filterMap_append
section
variable (levers : Tools) (w : Tensors) (V : String → ℕ)
def Fair (A : List (String × ℕ)) (l : List Line) : Prop := (A.map (·.1)).Sublist (names l) ∧ ∀ q ∈ A, (∃ a b, .word q.1 a b ∈ l ∧ a ≤ q.2 ∧ q.2 ≤ b) ∧ (pathy q.1 ∨ ¬pathy q.1 ∧ q.2 = V q.1)
/-- Some words have values, the variables' from V, at which the lines are met. -/
def Gives (l : List Line) (G : Tensors → Prop) : Prop := ∃ A, Fair V A l ∧ ∀ u, Cousins u w → (∀ q ∈ A, u 0 q.1 [0] = q.2) → (∀ n ∈ names l, n.startsWith top) → G u → ∀ x ∈ l, x.Met levers u
/-- If it is sure, text and view don't part here. -/
def Serves (sure : Prop) (G : Tensors → Prop) : Tried → Prop | .error e => sure → e.1 | .ok l => Gives levers w V l G
end
variable {levers : Tools} {w : Tensors} {V : String → ℕ} {G G' : Tensors → Prop} {l l' : List Line} {sure : Prop} {r : Tried} {g : Gate}
local notation "Gi" => Gives levers w V
local notation "Se" => Serves levers w V
theorem Gives.plain (h : ∀ u, Cousins u w → G u → ∀ x ∈ l, x.Met levers u) : Gi l G := ⟨[], ⟨List.nil_sublist _, nofun⟩, fun u c _ _ => h u c⟩
theorem Gives.nil : Gi [] G := .plain fun _ _ _ => nofun
theorem Gives.mono (h : Gi l G) (k : ∀ u, Cousins u w → G' u → G u) : Gi l G' := h.imp fun _ h => ⟨h.1, fun u c a b z => h.2 u c a b (k u c z)⟩
/-- The second part may rest on the first part's values. -/
theorem Gives.after {A} (f : Fair V A l) (h : ∀ u, Cousins u w → (∀ q ∈ A, u 0 q.1 [0] = q.2) → (∀ n ∈ names l, n.startsWith top) → G u → (∀ x ∈ l, x.Met levers u) ∧ G' u) (k : Gi l' G') : Gi (l ++ l') G := by
  obtain ⟨B, f', k⟩ := k
  refine ⟨A ++ B, ⟨by rw [List.map_append, names_append]; exact f.1.append f'.1, List.forall_mem_append.2 ⟨fun q m => (f.2 q m).imp_left ?_, fun q m => (f'.2 q m).imp_left ?_⟩⟩, fun u c a b z => ?_⟩
  exacts [fun ⟨a, b, m, r⟩ => ⟨a, b, List.mem_append_left _ m, r⟩, fun ⟨a, b, m, r⟩ => ⟨a, b, List.mem_append_right _ m, r⟩, by
    rw [names_append] at b; rw [List.forall_mem_append] at a b ⊢; have := h u c a.1 b.1 z; exact ⟨this.1, k u c a.2 b.2 this.2⟩]
theorem Gives.append (h : Gi l G) (k : Gi l' G) : Gi (l ++ l') G := let ⟨_, f, h⟩ := h; .after f (fun u c a b z => ⟨h u c a b z, z⟩) k
theorem Gives.flatMap {α} {f : α → List Line} : ∀ {L : List α}, (∀ a ∈ L, Gi (f a) G) → Gi (L.flatMap f) G
  | [], _ => .nil | _ :: _, h => (h _ (.head _)).append (flatMap fun a m => h a (.tail _ m))
theorem Serves.mono (h : Se sure G r) (k : ∀ u, Cousins u w → G' u → G u) : Se sure G' r := by cases r; exacts [h, Gives.mono h k]
theorem Serves.refuse {p y} : Se sure G (refuse p y) := fun _ => rfl
theorem Serves.apart {p y} (h : ¬sure) : Se sure G (apart p y) := (absurd · h)
theorem Serves.either {p y} {c : Prop} [Decidable c] (h : sure → ¬c) : Se sure G ((if c then Narrow.apart else Narrow.refuse) p y) := by split; exacts [.apart (h · ‹_›), .refuse]
theorem mapM_cases {α β ε} {f : α → Except ε β} : ∀ l : List α, (∃ e, l.mapM f = .error e ∧ ∃ a ∈ l, f a = .error e) ∨ ∃ r, l.mapM f = .ok r ∧ List.Forall₂ (f · = .ok ·) l r
  | [] => .inr ⟨[], rfl, .nil⟩
  | a :: l => by
    rw [List.mapM_cons]; cases e : f a; · exact .inl ⟨_, rfl, a, .head _, e⟩
    obtain ⟨x, z, b, m, k⟩ | ⟨r, z, k⟩ := mapM_cases (f := f) l <;> rw [z]; exacts [.inl ⟨x, rfl, b, .tail _ m, k⟩, .inr ⟨_, rfl, .cons e k⟩]
theorem forall₂_right {α β} {R : α → β → Prop} {l r} (h : List.Forall₂ R l r) : ∀ b ∈ r, ∃ a ∈ l, R a b := by
  induction h with | nil => nofun | cons p _ ih => exact List.forall_mem_cons.2 ⟨⟨_, .head _, p⟩, fun b m => (ih b m).imp fun _ => .imp_left (.tail _)⟩
theorem forall₂_left {α β} {R : α → β → Prop} {l r} (h : List.Forall₂ R l r) : ∀ a ∈ l, ∃ b ∈ r, R a b := forall₂_right (R := flip R) h.flip
/-- Parts side by side, behind further lines. -/
theorem Serves.parts {α} {f : α → Tried} {L : List α} (k : Gi l G) (h : ∀ a ∈ L, Se sure G (f a)) : Se sure G ((L.mapM f).map (l ++ ·.flatten)) := by
  obtain ⟨e, z, a, m, y⟩ | ⟨r, z, y⟩ := mapM_cases (f := f) L <;> rw [z]; · exact (y ▸ h a m :)
  exact k.append (List.flatMap_id ▸ Gives.flatMap fun b m => let ⟨a, m, y⟩ := forall₂_right y b m; (y ▸ h a m :))
theorem soft_cases {β} {f : Option (List Line) → β} (r : Tried) : (∀ e, (soft r).map f = .error e → e.1) ∧ ∀ y, (soft r).map f = .ok y → (∃ l, r = .ok l ∧ y = f (some l)) ∨ (∃ e, r = .error (false, e)) ∧ y = f none := by
  obtain ⟨_ | _, e⟩ | l := r; exacts [⟨nofun, by rintro _ ⟨⟩; exact .inr ⟨⟨_, rfl⟩, rfl⟩⟩, ⟨by rintro _ ⟨⟩; rfl, nofun⟩, ⟨nofun, by rintro _ ⟨⟩; exact .inl ⟨_, rfl, rfl⟩⟩]
theorem Serves.whole {a : Tried Unit} {any} (h : Se sure G r) : Se any G (hard (a *> r)) := by cases a; exacts [fun _ => rfl, by cases r; exacts [fun _ => rfl, h]]
section
variable {α : Type} {L : List (α × String)} {try' : α → Gate → Tried} {none : Tried}
/-- The alternatives that are left. -/
theorem left_cases (L : List (α × String)) (try' : α → Gate → Tried) (g none) : (∃ e, pick L try' g none = .error (true, e)) ∨ ∃ left : List ((α × String) × List Line), ((∀ q ∈ left, q.1 ∈ L ∧ try' q.1.1 [own q.1.2] = .ok q.2) ∧
    ∀ q ∈ L, (∃ l, (q, l) ∈ left) ∨ ∃ e, try' q.1 [own q.2] = .error (false, e)) ∧
    (left = [] ∧ pick L try' g none = none ∨ (∃ q, left = [q] ∧ pick L try' g none = try' q.1.1 g) ∨ pick L try' g none = .ok (left.map (fun q => .word q.1.2 0 1) ++ [.one g (left.map (·.1.2))] ++ left.flatMap (·.2))) := by
  unfold pick; obtain ⟨⟨b, e⟩, z, a, -, y⟩ | ⟨r, z, y⟩ := mapM_cases (f := fun q : α × String => (soft (try' q.1 [own q.2])).map (·.map (q, ·))) L <;> rw [z]
  · obtain rfl : b = true := (soft_cases _).1 _ y; exact .inl ⟨e, rfl⟩
  refine .inr ⟨r.filterMap id, ⟨fun q m => ?_, fun q m => ?_⟩, ?_⟩
  · obtain ⟨_, k, rfl⟩ := List.mem_filterMap.1 m; obtain ⟨a, n, y⟩ := forall₂_right y _ k
    obtain ⟨l, e, ⟨⟩⟩ | ⟨-, ⟨⟩⟩ := (soft_cases _).2 _ y; exact ⟨n, e⟩
  · obtain ⟨b, m, y⟩ := forall₂_left y q m; obtain ⟨l, -, rfl⟩ | ⟨e, -⟩ := (soft_cases _).2 _ y; exacts [.inl ⟨l, List.mem_filterMap.2 ⟨_, m, rfl⟩⟩, .inr e]
  simp only [bind, Except.bind]
  obtain _ | ⟨_, _ | _⟩ := r.filterMap id; exacts [.inl ⟨rfl, rfl⟩, .inr (.inl ⟨_, rfl, rfl⟩), .inr (.inr (by simp [pure, Except.pure]))]
theorem picks_fair {left : List ((α × String) × List Line)} {A : List (String × ℕ)} (e : A.map (·.1) = left.map (·.1.2)) (p : ∀ q ∈ left, pathy q.1.2) (b : ∀ q ∈ A, q.2 ≤ 1) {g n} :
    let l := left.map (fun q => Line.word q.1.2 0 1) ++ [.one g n]; Fair V A l ∧ names l = left.map (·.1.2) := by
  intro l; have k : names l = left.map (·.1.2) := by simp [l, names, List.filterMap_map]
  refine ⟨⟨by rw [k, e], fun q m => ?_⟩, k⟩
  obtain ⟨x, y, z⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem m); exact ⟨⟨0, 1, List.mem_append_left _ (z ▸ List.mem_map_of_mem y), q.2.zero_le, b q m⟩, .inl (z ▸ p x y)⟩
variable (p : ∀ q ∈ L, pathy q.2) (off : ∀ q ∈ L, Serves levers w V False (fun u => q.2.startsWith top ∧ u 0 q.2 [0] = 0) (try' q.1 [own q.2]))
include p off
theorem pick_off (shut : ∀ u, G u → Shut u g) (one : ∀ q ∈ L, Se False G (try' q.1 g)) (no : Se False G none) : Se False G (pick L try' g none) := by
  obtain ⟨e, z⟩ | ⟨left, ⟨a, -⟩, ⟨-, z⟩ | ⟨q, rfl, z⟩ | z⟩ := left_cases L try' g none <;> rw [z]; exact nofun; exact no; exact one _ (a q (.head _)).1
  obtain ⟨f, k⟩ := picks_fair (V := V) (A := left.map (·.1.2, 0)) (by simp [Function.comp_def]) (fun q m => p _ (a q m).1) (List.forall_mem_map.2 (by simp)) (g := g) (n := left.map (·.1.2))
  refine Gives.after (G' := fun u => ∀ q ∈ left, q.1.2.startsWith top ∧ u 0 q.1.2 [0] = 0) f (fun u _ v n x => ?_) (.flatMap fun q m => Gives.mono ((a q m).2 ▸ off _ (a q m).1 :) fun _ _ h => h q m)
  rw [k] at n; rw [List.forall_mem_map] at v n
  exact ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => trivial, List.forall_mem_singleton.2 (.inr ⟨shut u x, List.sum_eq_zero (List.forall_mem_map.2 (List.forall_mem_map.2 v))⟩)⟩, fun q m => ⟨n q m, v q m⟩⟩
theorem pick_on {q} (m : q ∈ L) (on : ∀ g, Se True (On · g) (try' q.1 g)) : Se True (On · g) (pick L try' g none) := by
  obtain ⟨e, z⟩ | ⟨left, ⟨a, b⟩, z⟩ := left_cases L try' g none; · rw [z]; exact fun _ => rfl
  obtain ⟨l, y⟩ | ⟨e, y⟩ := b q m; swap; · exact nomatch (y ▸ on _ :) trivial
  obtain ⟨rfl, -⟩ | ⟨_, rfl, z⟩ | z := z; · cases y
  · obtain rfl := List.mem_singleton.1 y; exact z ▸ on g
  obtain ⟨s, t, rfl⟩ := List.append_of_mem y; rw [z]
  obtain ⟨f, k⟩ := picks_fair (V := V) (left := s ++ (q, l) :: t) (A := s.map (·.1.2, 0) ++ (q.2, 1) :: t.map (·.1.2, 0)) (by simp [Function.comp_def]) (fun q m => p _ (a q m).1) (by simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map]; simp) (g := g) (n := (s ++ (q, l) :: t).map (·.1.2))
  have a' := a; simp only [List.forall_mem_append, List.forall_mem_cons] at a'
  let Z (s : List ((α × String) × List Line)) (u : Tensors) := ∀ q ∈ s, q.1.2.startsWith top ∧ u 0 q.1.2 [0] = 0
  have rest {s : List ((α × String) × List Line)} (a : ∀ q ∈ s, q.1 ∈ L ∧ try' q.1.1 [own q.1.2] = .ok q.2) : Gi (s.flatMap (·.2)) (Z s) := .flatMap fun q m => Gives.mono ((a q m).2 ▸ off _ (a q m).1 :) fun _ _ h => h q m
  refine Gives.after (G' := fun u => Z s u ∧ On u [own q.2] ∧ Z t u) f (fun u _ v n x => ?_) ?_
  · rw [k] at n; simp only [List.map_append, List.map_cons, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map] at v n
    refine ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => trivial, List.forall_mem_singleton.2 (.inl ⟨x, ?_⟩)⟩, fun q m => ⟨n.1 q m, v.1 q m⟩, List.forall_mem_singleton.2 v.2.1, fun q m => ⟨n.2.2 q m, v.2.2 q m⟩⟩
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, v.2.1]
    rw [List.sum_eq_zero (List.forall_mem_map.2 (List.forall_mem_map.2 v.1)), List.sum_eq_zero (List.forall_mem_map.2 (List.forall_mem_map.2 v.2.2))]; rfl
  rw [List.flatMap_append, List.flatMap_cons]
  exact ((rest a'.1).mono fun _ _ h => h.1).append ((Gives.mono (a'.2.1.2 ▸ on _ :) fun _ _ h => h.2.1).append ((rest a'.2.2).mono fun _ _ h => h.2.2))
end
/-- The words of lines, laid into tensors; a word without a value gets its least. -/
def patched (w : Tensors) (l : List Line) (A : List (String × ℕ)) : Tensors := fun i k x => if i = 0 ∧ k ∈ names l ∧ x = [0] then
  ((A.lookup k).getD ((l.findSome? fun | .word name low _ => if name = k then some low else none | _ => none).getD 0) : ℕ) else w i k x
theorem mem_names {n} : n ∈ names l ↔ ∃ a b, .word n a b ∈ l := by
  refine List.mem_filterMap.trans ⟨fun ⟨x, m, e⟩ => ?_, fun ⟨_, _, m⟩ => ⟨_, m, rfl⟩⟩; cases x <;> cases e; exact ⟨_, _, m⟩
/-- **All words together.** -/
theorem Gives.laid (h : Gi l fun _ => True) (c : wordy l) (one : (names l.eraseDups).Nodup) (small : ∀ i k x, 2 * |w i k x| < prime) :
    ∃ u, (Cousins u w ∧ (∀ i k x, 2 * |u i k x| < prime) ∧ ∀ i k x, u i k x ≠ w i k x → i = 0 ∧ k ∈ names l ∧ x = [0]) ∧ (∀ x ∈ l, x.Met levers u) ∧ Ranged u l := by
  obtain ⟨A, f, h⟩ := h; obtain ⟨apart, c⟩ := of_decide_eq_true c
  replace c {n a b} (m : Line.word n a b ∈ l) : n.startsWith top ∧ a ≤ b ∧ b < 2 ^ 48 := of_decide_eq_true (List.all_eq_true.1 c _ m)
  have same {n a b a' b'} (m : Line.word n a b ∈ l) (m' : Line.word n a' b' ∈ l) : a = a' ∧ b = b' := by
    by_contra k; exact @List.Pairwise.forall _ _ _ ⟨fun _ _ h _ x _ y => (h _ y _ x).symm⟩ (List.pairwise_filterMap.1 one) _ (List.mem_eraseDups.2 m) _ (List.mem_eraseDups.2 m') (by simpa using k) n rfl n rfl rfl
  have look {k n} (e : A.lookup k = some n) : (k, n) ∈ A := by obtain ⟨s, t, rfl, -⟩ := List.lookup_eq_some_iff.1 e; simp
  have fn {q q'} (m : q ∈ A) (m' : q' ∈ A) (e : q.1 = q'.1) : q.2 = q'.2 := by
    obtain x | x := (f.2 q m).2; swap; · rw [x.2, e, ((f.2 q' m').2.resolve_left (e ▸ x.1)).2]
    have := apart.sublist (f.1.filter _); rw [List.filter_map] at this
    rw [List.inj_on_of_nodup_map this (List.mem_filter.2 ⟨m, x⟩) (List.mem_filter.2 ⟨m', (e ▸ x : pathy q'.1)⟩) e]
  have ranged : Ranged (patched w l A) l := fun n a b m => by
    rw [patched, if_pos ⟨rfl, mem_names.2 ⟨_, _, m⟩, rfl⟩]; cases e : A.lookup n
    · obtain ⟨y, z⟩ := Option.isSome_iff_exists.1 (List.findSome?_isSome_iff (f := fun | .word name low _ => if name = n then some low else none | _ => none).2 ⟨_, m, by simp⟩)
      obtain ⟨x, k, v⟩ := List.exists_of_findSome?_eq_some z; cases x <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at v
      obtain ⟨rfl, rfl⟩ := v; have := same m k; have := c m; simp only [z, Option.getD]; omega
    · obtain ⟨_, _, k, r⟩ := (f.2 _ (look e)).1; have := same m k; simp only [Option.getD] at r ⊢; omega
  have marked n (m : n ∈ names l) : n.startsWith top := let ⟨_, _, m⟩ := mem_names.1 m; (c m).1
  have cousin : Cousins (patched w l A) w := fun i k o => funext fun x => if_neg fun z => (of_decide_eq_true o).2 (marked k z.2.1)
  refine ⟨_, ⟨cousin, fun i k x => ?_, fun i k x => Not.imp_symm fun z => if_neg z⟩, h _ cousin (fun q m => ?_) marked trivial, ranged⟩
  · by_cases z : i = 0 ∧ k ∈ names l ∧ x = [0]; swap; · rw [patched, if_neg z]; exact small ..
    obtain ⟨rfl, m, rfl⟩ := z; obtain ⟨_, _, m⟩ := mem_names.1 m; have := ranged _ _ _ m; have := c m; rw [prime_val, abs_of_nonneg (by omega)]; omega
  · obtain ⟨y, z⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨q, m, by simp⟩ : (A.lookup q.1).isSome)
    rw [patched, if_pos ⟨rfl, f.1.subset (List.mem_map_of_mem m), rfl⟩, z, fn m (look z) rfl]; rfl
end KL.Narrow
