-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for pairs, options, lists, arrays, maps, cases and monads. -/
import Direct.Expression
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
variable [Setting] {ω : World} {α β α' β' γ δ : Type} [Sem α β] [Sem α' β'] [Sem γ δ]
section
variable {a a₁ : α} {b b₁ : β} {a' : α'} {b' : β'} {l l₁ : List α} {m m₁ : List β} {l' : List α'} {m' : List β'} {f : α → α'} {g : β → β'}
  {p : α → Bool} {q : β → Bool} {n : ℕ} {o : Option α} {u : Option β} {x : Array α} {y : Array β}
@[den] theorem den_id : den ω (id : α → α) id := fun _ _ _ _ h => h
@[den] theorem den_ite' {c c'} [Decidable c] (h : den ω c c') [Decidable c'] :
    den ω a b → den ω a₁ b₁ → den ω (if c then a else a₁) (if c' then b else b₁) := by cases den_eq h; split <;> simp +contextual [*]
@[den] theorem den_decide {c c'} [Decidable c] (h : den ω c c') [Decidable c'] : den ω (decide c) (decide c') := by cases den_eq h; exact congrArg _ (Subsingleton.elim ..)
@[den] theorem den_eqNil : den ω l m → den ω (l = []) (m = []) := fun h => by cases h <;> exact propext (by simp)
@[den] theorem den_neNil : den ω l m → den ω (l ≠ []) (m ≠ []) := fun h => congrArg Not (den_eqNil h)
@[den] theorem den_ball {p q} : den ω l m → den ω p q → den ω (Ball l p) (∀ x ∈ m, q x) := fun h f => by
  induction h with
  | nil => exact propext (by simp [Ball])
  | cons e _ ih => exact propext (by rw [Ball, List.forall_mem_cons, List.forall_mem_cons, ← den_eq ih, den_eq (den_app f e)]; rfl)
@[den] theorem den_bex {p : α → Prop} {q} : den ω l m → den ω p q → den ω (∃ x ∈ l, p x) (∃ x ∈ m, q x) := fun h f => by
  induction h with
  | nil => exact propext (by simp)
  | cons e _ ih => exact propext (by rw [List.exists_mem_cons_iff, List.exists_mem_cons_iff, ← den_eq ih, den_eq (den_app f e)])
@[den] theorem den_forall {α} [Sem α α] [Same α] {p q : α → Prop} : den ω p q → den ω (Every p) (∀ x, q x) := fun h => congrArg Every (den_eq h)
@[den] theorem den_ite {c} [Decidable c] : den ω a b → den ω a₁ b₁ → den ω (if c then a else a₁) (if c then b else b₁) := by split <;> simp +contextual
@[den] theorem den_pair : den ω a b → den ω a' b' → den ω (a, a') (b, b') := And.intro
@[den] theorem den_fst {z : α × α'} {w} : den ω z w → den ω z.1 w.1 := And.left
@[den] theorem den_snd {z : α × α'} {w} : den ω z w → den ω z.2 w.2 := And.right
@[den] theorem den_uncurry {f : α → α' → γ} {g} : den ω f g → den ω f.uncurry g.uncurry := fun h _ l _ _ e => h _ l _ _ e.1 _ le_rfl _ _ e.2
@[den] theorem den_comp {f' : α' → γ} {g'} : den ω f' g' → den ω f g → den ω (f' ∘ f) (g' ∘ g) := fun h g _ l _ _ e => h _ l _ _ (g _ l _ _ e)
@[den] theorem den_prodMap {ε ζ} [Sem ε ζ] {f' : γ → ε} {g'} : den ω f g → den ω f' g' → den ω (Prod.map f f') (Prod.map g g') := fun h g _ l _ _ e => ⟨h _ l _ _ e.1, g _ l _ _ e.2⟩
@[den] theorem den_none : den ω (none : Option α) none := .none
@[den] theorem den_some : den ω a b → den ω (some a) (some b) := .some
@[den] theorem den_optionCases : den ω o u → den ω a' b' → den ω f g →
    den ω (Option.casesOn (motive := fun _ => α') o a' f) (u.elim b' g) := fun h a f => by cases h; exacts [f _ le_rfl _ _ ‹_›, a]
@[den] theorem den_elim : den ω o u → den ω a' b' → den ω f g → den ω (o.elim a' f) (u.elim b' g) := fun h a f => by cases h; exacts [f _ le_rfl _ _ ‹_›, a]
@[den] theorem den_isSome : den ω o u → den ω o.isSome u.isSome := fun h => by cases h <;> rfl
@[den] theorem den_isNone : den ω o u → den ω o.isNone u.isNone := fun h => by cases h <;> rfl
@[den] theorem den_toList : den ω o u → den ω o.toList u.toList := fun h => by cases h; exacts [.cons ‹_› .nil, .nil]
@[den] theorem den_optionMap : den ω f g → den ω o u → den ω (o.map f) (u.map g) := fun f h => by cases h; exacts [.some (den_app f ‹_›), .none]
@[den] theorem den_optionFilter : den ω p q → den ω o u → den ω (o.filter p) (u.filter q) := fun f h => by
  cases h; swap; exact .none
  simp only [Option.filter_some, den_eq (den_app f ‹_›)]; exact den_ite (.some ‹_›) .none
@[den] theorem den_optionGetD : den ω o u → den ω a b → den ω (o.getD a) (u.getD b) := fun h a => by cases h <;> assumption
@[den] theorem den_natCases {f : ℕ → α} {g} : den ω a b → den ω f g → den ω (Nat.casesOn (motive := fun _ => α) n a f) (Nat.casesOn n b g) := fun a f => by cases n; exacts [a, f _ le_rfl _ _ rfl]
@[den] theorem den_boolCases {c} : den ω a b → den ω a₁ b₁ → den ω (Bool.casesOn (motive := fun _ => α) c a a₁) (bif c then b₁ else b) := fun _ _ => by cases c <;> assumption
@[den] theorem den_nil : den ω ([] : List α) [] := .nil
@[den] theorem den_cons : den ω a b → den ω l m → den ω (a :: l) (b :: m) := .cons
@[den] theorem den_listCases {f : α → List α → α'} {g} : den ω l m → den ω a' b' → den ω f g →
    den ω (List.casesOn (motive := fun _ => α') l a' f) (List.casesOn m b' g) := fun h a f => by cases h; exacts [a, f _ le_rfl _ _ ‹_› _ le_rfl _ _ ‹_›]
@[den] theorem den_append : den ω l m → den ω l₁ m₁ → den ω (l ++ l₁) (m ++ m₁) := fun h g => List.rel_append h g
@[den] theorem den_concat : den ω l m → den ω a b → den ω (l.concat a) (m.concat b) := fun h a => by simpa using den_append h (.cons a .nil)
@[den] theorem den_length : den ω l m → den ω l.length m.length := List.Forall₂.length_eq
@[den] theorem den_isEmpty : den ω l m → den ω l.isEmpty m.isEmpty := fun h => by cases h <;> rfl
@[den] theorem den_map : den ω f g → den ω l m → den ω (l.map f) (m.map g) := fun f h => List.rel_map (f _ le_rfl) h
@[den] theorem den_mapIdx {f : ℕ → α → α'} {g} : den ω f g → den ω l m → den ω (l.mapIdx f) (m.mapIdx g) := fun f h => forall₂_mapIdx h fun _ _ _ => den_app (den_app f rfl)
@[den] theorem den_flatMap {f : α → List α'} {g} : den ω f g → den ω l m → den ω (l.flatMap f) (m.flatMap g) := fun f h => List.rel_flatMap h fun _ _ => den_app f
@[den] theorem den_filterMap {f : α → Option α'} {g} : den ω f g → den ω l m → den ω (l.filterMap f) (m.filterMap g) := fun f h => List.rel_filterMap (f _ le_rfl) h
@[den] theorem den_flatten {l : List (List α)} {m} : den ω l m → den ω l.flatten m.flatten := fun h => List.rel_flatten h
@[den] theorem den_filter : den ω p q → den ω l m → den ω (l.filter p) (m.filter q) := fun f h => List.rel_filter (fun _ _ e => by simp only [den_eq (den_app f e)]) h
@[den] theorem den_partition : den ω p q → den ω l m → den ω (l.partition p) (m.partition q) := fun f h => by
  rw [List.partition_eq_filter_filter, List.partition_eq_filter_filter]; exact ⟨den_filter f h, den_filter (den_comp (den_refl ω not) f) h⟩
@[den] theorem den_find : den ω p q → den ω l m → den ω (l.find? p) (m.find? q) := fun f h => by
  induction h with
  | nil => exact .none
  | cons e _ ih => simp only [List.find?_cons, den_eq (den_app f e)]; split; exacts [.some e, ih]
@[den] theorem den_any : den ω l m → den ω p q → den ω (l.any p) (m.any q) := fun h f => show _ = _ by simpa [List.any_map] using congrArg (·.any id) (den_eq (den_map f h))
@[den] theorem den_all : den ω l m → den ω p q → den ω (l.all p) (m.all q) := fun h f => show _ = _ by simpa [List.all_map] using congrArg (·.all id) (den_eq (den_map f h))
@[den] theorem den_countP : den ω p q → den ω l m → den ω (l.countP p) (m.countP q) := fun f h => by simpa [List.countP_eq_length_filter] using den_length (den_filter f h)
@[den] theorem den_zip : den ω l m → den ω l' m' → den ω (l.zip l') (m.zip m') := fun h g => by
  induction h generalizing l' m' with
  | nil => exact .nil
  | cons e _ ih => cases g; exacts [.nil, .cons ⟨e, ‹_›⟩ (ih ‹_›)]
@[den] theorem den_zipWith {f : α → α' → γ} {g} : den ω f g → den ω l m → den ω l' m' → den ω (l.zipWith f l') (m.zipWith g m') := fun f h g => by
  induction h generalizing l' m' with
  | nil => exact .nil
  | cons e _ ih => cases g; exacts [.nil, .cons (den_app (den_app f e) ‹_›) (ih ‹_›)]
@[den] theorem den_zipIdx : den ω l m → den ω (l.zipIdx n) (m.zipIdx n) := fun h => by
  induction h generalizing n with
  | nil => exact .nil
  | cons e _ ih => exact .cons ⟨e, rfl⟩ ih
@[den] theorem den_unzip {l : List (α × α')} {m} : den ω l m → den ω l.unzip m.unzip := fun h => by
  rw [List.unzip_eq_map, List.unzip_eq_map]; exact ⟨den_map (fun _ _ _ _ => den_fst) h, den_map (fun _ _ _ _ => den_snd) h⟩
@[den] theorem den_foldl {f : α' → α → α'} {g} : den ω f g → den ω a' b' → den ω l m → den ω (l.foldl f a') (m.foldl g b') := fun f a h => by
  induction h generalizing a' b' with
  | nil => exact a
  | cons e _ ih => exact ih (f _ le_rfl _ _ a _ le_rfl _ _ e)
@[den] theorem den_foldr {f : α → α' → α'} {g} : den ω f g → den ω a' b' → den ω l m → den ω (l.foldr f a') (m.foldr g b') := fun f a h => by
  induction h with
  | nil => exact a
  | cons e _ ih => exact f _ le_rfl _ _ e _ le_rfl _ _ ih
@[den] theorem den_take : den ω l m → den ω (l.take n) (m.take n) := List.forall₂_take n
@[den] theorem den_drop : den ω l m → den ω (l.drop n) (m.drop n) := List.forall₂_drop n
@[den] theorem den_splitAt : den ω l m → den ω (l.splitAt n) (m.splitAt n) := fun h => by rw [List.splitAt_eq, List.splitAt_eq]; exact ⟨den_take h, den_drop h⟩
@[den] theorem den_tail : den ω l m → den ω l.tail m.tail := fun h => by cases h; exacts [.nil, ‹_›]
@[den] theorem den_dropLast : den ω l m → den ω l.dropLast m.dropLast := fun h => by rw [List.dropLast_eq_take, List.dropLast_eq_take, h.length_eq]; exact den_take h
@[den] theorem den_reverse : den ω l m → den ω l.reverse m.reverse := fun h => List.rel_reverse h
@[den] theorem den_eraseIdx : den ω l m → den ω (l.eraseIdx n) (m.eraseIdx n) := fun h => by
  rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ]; exact den_append (den_take h) (den_drop h)
@[den] theorem den_listSet : den ω l m → den ω a b → den ω (l.set n a) (m.set n b) := fun h a => by
  induction h generalizing n with
  | nil => exact .nil
  | cons e t ih => cases n; exacts [.cons a t, .cons e ih]
@[den] theorem den_listModify {f : α → α} {g} : den ω l m → den ω f g → den ω (l.modify n f) (m.modify n g) := fun h f => by
  induction h generalizing n with
  | nil => simpa using .nil
  | cons e t ih => cases n; exacts [.cons (den_app f e) t, .cons e ih]
@[den] theorem den_replicate : den ω a b → den ω (List.replicate n a) (List.replicate n b) := fun a => by induction n; exacts [.nil, .cons a ‹_›]
@[den] theorem den_splitLengths {ns : List ℕ} : den ω l m → den ω (ns.splitLengths l) (ns.splitLengths m) := fun h => by
  induction ns generalizing l m with
  | nil => exact .nil
  | cons n _ ih => simpa using .cons (den_take h) (ih (den_drop h))
@[den] theorem den_head? : den ω l m → den ω l.head? m.head? := fun h => by cases h; exacts [.none, .some ‹_›]
@[den] theorem den_getLast? : den ω l m → den ω l.getLast? m.getLast? := fun h => by simpa using den_head? (den_reverse h)
@[den] theorem den_get? : den ω l m → den ω l[n]? m[n]? := fun h => by simpa using den_head? (den_drop (n := n) h)
@[den] theorem den_getD : den ω l m → den ω a b → den ω (l.getD n a) (m.getD n b) := fun h => den_optionGetD (den_get? h)
@[den] theorem den_toArray : den ω l m → den ω l.toArray m.toArray := id
@[den] theorem den_arrayToList : den ω x y → den ω x.toList y.toList := id
@[den] theorem den_size : den ω x y → den ω x.size y.size := den_length
@[den] theorem den_push : den ω x y → den ω a b → den ω (x.push a) (y.push b) := den_concat
@[den] theorem den_modify {f : α → α} {g} : den ω x y → den ω f g → den ω (x.modify n f) (y.modify n g) := fun h f => by
  show List.Forall₂ ..; rw [Array.toList_modify, Array.toList_modify]; exact den_listModify h f
@[den] theorem den_arrayAll : den ω x y → den ω p q → den ω (x.all p) (y.all q) := fun h f => by simpa using den_all h f
@[den] theorem den_arrayAny : den ω x y → den ω p q → den ω (x.any p) (y.any q) := fun h f => by simpa using den_any h f
@[den] theorem den_arrayIsEmpty : den ω x y → den ω x.isEmpty y.isEmpty := fun h => by simpa using den_isEmpty h
@[den] theorem den_arrayGet? : den ω x y → den ω x[n]? y[n]? := fun h => by simpa using den_get? (n := n) h
@[den] theorem den_arrayMap : den ω f g → den ω x y → den ω (x.map f) (y.map g) := fun f h => by
  show List.Forall₂ ..; rw [Array.toList_map, Array.toList_map]; exact den_map f h
@[den] theorem den_arrayFilter : den ω p q → den ω x y → den ω (x.filter p) (y.filter q) := fun f h => by
  show List.Forall₂ ..; rw [Array.toList_filter, Array.toList_filter]; exact den_filter f h
@[den] theorem den_arrayAppend {x' : Array α} {y'} : den ω x y → den ω x' y' → den ω (x ++ x') (y ++ y') := fun h g => by
  show List.Forall₂ ..; rw [Array.toList_append, Array.toList_append]; exact den_append h g
@[den] theorem den_arrayAppendList : den ω x y → den ω l m → den ω (x ++ l) (y ++ m) := fun h g => by
  show List.Forall₂ ..; rw [Array.toList_appendList, Array.toList_appendList]; exact den_append h g
@[den] theorem den_toChunks : den ω l m → den ω (l.toChunks n) (m.toChunks n) := fun h => by
  have go n {l m} (h : den ω l m) : ∀ {x : Array α} {y z w}, den ω x y → den ω z w → den ω (List.toChunks.go n l x z) (List.toChunks.go n m y w) := by
    induction h with
    | nil => exact fun a b => den_push b a
    | cons e _ ih => exact fun a b => den_ite' (by rw [den_eq (den_size a)]; rfl) (ih (.cons e .nil) (den_push b a)) (ih (den_push a e) b)
  cases h; exact .nil
  cases n; exacts [.cons (.cons ‹_› ‹_›) .nil, go _ ‹_› (.cons ‹_› .nil) .nil]
@[den] theorem den_optionBind {f : α → Option α'} {g} : den ω o u → den ω f g → den ω (o.bind f) (u.bind g) :=
  fun h f => by cases h; exacts [f _ le_rfl _ _ ‹_›, .none]
@[den] theorem den_optionAny : den ω p q → den ω o u → den ω (o.any p) (u.any q) := fun f h => by cases h; exacts [f _ le_rfl _ _ ‹_›, rfl]
@[den] theorem den_optionAll : den ω p q → den ω o u → den ω (o.all p) (u.all q) := fun f h => by cases h; exacts [f _ le_rfl _ _ ‹_›, rfl]
@[den] theorem den_optionOr {o' : Option α} {u'} : den ω o u → den ω o' u' → den ω (o.or o') (u.or u') := fun h g => by cases h; exacts [.some ‹_›, g]
@[den] theorem den_headD : den ω l m → den ω a b → den ω (l.headD a) (m.headD b) := fun h a => by cases h; exacts [a, ‹den ..›]
@[den] theorem den_takeWhile : den ω p q → den ω l m → den ω (l.takeWhile p) (m.takeWhile q) := fun f h => by
  induction h with
  | nil => exact .nil
  | cons e _ ih => simp only [List.takeWhile_cons, den_eq (den_app f e)]; exact den_ite (.cons e ih) .nil
@[den] theorem den_dropWhile : den ω p q → den ω l m → den ω (l.dropWhile p) (m.dropWhile q) := fun f h => by
  induction h with
  | nil => exact .nil
  | cons e t ih => simp only [List.dropWhile_cons, den_eq (den_app f e)]; exact den_ite ih (.cons e t)
@[den] theorem den_span : den ω p q → den ω l m → den ω (l.span p) (m.span q) := fun f h => by
  rw [List.span_eq_takeWhile_dropWhile, List.span_eq_takeWhile_dropWhile]; exact ⟨den_takeWhile f h, den_dropWhile f h⟩
@[den] theorem den_findIdx : den ω p q → den ω l m → den ω (l.findIdx p) (m.findIdx q) :=
  fun f h => show _ = _ by simpa [List.findIdx_map] using congrArg (·.findIdx id) (den_eq (den_map f h))
@[den] theorem den_findIdx? : den ω p q → den ω l m → den ω (l.findIdx? p) (m.findIdx? q) :=
  fun f h => Same.iff.2 (by simpa [List.findIdx?_map] using congrArg (·.findIdx? id) (den_eq (den_map f h)))
@[den] theorem den_findSome? {f : α → Option α'} {g} : den ω f g → den ω l m → den ω (l.findSome? f) (m.findSome? g) :=
  fun f h => by simpa using den_head? (den_filterMap f h)
@[den] theorem den_lookup {κ} [Sem κ κ] [Same κ] [BEq κ] {k : κ} {l : List (κ × α)} {m} : den ω l m → den ω (l.lookup k) (m.lookup k) := fun h => by
  induction h with
  | nil => exact .none
  | @cons a b _ _ e _ ih => cases a; cases b; cases den_eq e.1; simp only [List.lookup_cons]; split; exacts [.some e.2, ih]
@[den] theorem den_eraseDupsBy {r : α → α → Bool} {s} : den ω r s → den ω l m → den ω (l.eraseDupsBy r) (m.eraseDupsBy s) := fun f h => by
  suffices ∀ {l' m'}, den ω l' m' → den ω (List.eraseDupsBy.loop r l l') (List.eraseDupsBy.loop s m m') from this .nil
  induction h with
  | nil => exact den_reverse
  | cons e _ ih =>
    intro _ _ a; simp only [List.eraseDupsBy.loop, den_eq (den_any a (f _ le_rfl _ _ e))]; split; exacts [ih a, ih (.cons e a)]
@[den] theorem den_natRec {f : ℕ → α → α} {g} : den ω a b → den ω f g → den ω (Nat.rec (motive := fun _ => α) a f n) (Nat.rec b g n) :=
  fun a f => by induction n; exacts [a, f _ le_rfl _ _ rfl _ le_rfl _ _ ‹_›]
@[den] theorem den_iterate {f : α → α} {g} : den ω f g → den ω f^[n] g^[n] := fun f => by induction n; exacts [den_id, den_comp ‹_› f]
@[den] theorem den_scanl {f : α' → α → α'} {g} : den ω f g → den ω a' b' → den ω l m → den ω (l.scanl f a') (m.scanl g b') := fun f a h => by
  induction h generalizing a' b' with
  | nil => simpa using den_cons a .nil
  | cons e _ ih => simpa using den_cons a (ih (f _ le_rfl _ _ a _ le_rfl _ _ e))
omit [Setting] [Sem α β] in
theorem _root_.List.sortBy_perm (l : List α) (r) : (l.sortBy r).Perm l := List.perm_insertionSort ..
omit [Setting] [Sem α β] in
theorem _root_.List.mem_sortBy {r} : a ∈ l.sortBy r ↔ a ∈ l := (l.sortBy_perm r).mem_iff
@[den] theorem den_mergeSort {r : α → α → Bool} {s} : den ω l m → den ω r s → den ω (l.mergeSort r) (m.mergeSort s) := fun h f => by
  have a := @List.forall₂_zip _ _ _ _ _ h
  rw [← List.map_fst_zip (l₁ := l) h.length_eq.le, ← List.map_mergeSort (r := fun a b => r a.1 b.1) fun _ _ _ _ => rfl]
  conv => enter [3]; rw [← List.map_snd_zip (l₂ := m) h.length_eq.ge,
    ← List.map_mergeSort (r := fun a b => r a.1 b.1) fun _ u _ v => f _ le_rfl _ _ (a u) _ le_rfl _ _ (a v)]
  exact List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ u => a (List.mem_mergeSort.1 u)))
section
variable [Inhabited α] [Inhabited β] [Defaults α]
@[den] theorem den_get! : den ω l m → den ω l[n]! m[n]! := fun h => by simpa using den_getD h den_default
@[den] theorem den_arrayGet! : den ω x y → den ω x[n]! y[n]! := fun h => by simpa [getElem!_def, Array.getElem!_eq_getD] using den_get! (n := n) h
@[den] theorem den_head! : den ω l m → den ω l.head! m.head! := fun h => by cases h; exacts [den_default, ‹den ..›]
@[den] theorem den_getLast! : den ω l m → den ω l.getLast! m.getLast! := fun h => by
  simpa [List.getLast!_eq_getLast?_getD] using den_optionGetD (den_getLast? h) den_default
@[den] theorem den_optionGet! : den ω o u → den ω o.get! u.get! := fun h => by cases h; exacts [‹_›, den_default]
end
section
variable {κ : Type} [BEq κ] [Hashable κ] [LawfulBEq κ] {s : Std.HashMap κ α} {t : κ → Option β} {k : κ}
@[den] theorem den_mapEmpty : den ω (∅ : Std.HashMap κ α) fun _ => none := fun _ => by simpa using .none
@[den] theorem den_mapGet? : den ω s t → den ω s[k]? (t k) := (· k)
@[den] theorem den_mapGetD : den ω s t → den ω a b → den ω (s.getD k a) ((t k).getD b) := fun h a => by
  rw [Std.HashMap.getD_eq_getD_getElem?]; exact den_optionGetD (h k) a
@[den] theorem den_mapErase : den ω s t → den ω (s.erase k) (Function.update t k none) := fun h j => by
  rw [Std.HashMap.getElem?_erase, Function.update_apply]; exact den_ite' (propext (beq_iff_eq.trans eq_comm)) .none (h j)
@[den] theorem den_mapInsert : den ω s t → den ω a b → den ω (s.insert k a) (Function.update t k b) := fun h a j => by
  rw [Std.HashMap.getElem?_insert, Function.update_apply]; exact den_ite' (propext (beq_iff_eq.trans eq_comm)) (.some a) (h j)
@[den] theorem den_mapAlter {f g} : den ω s t → den ω f g → den ω (s.alter k f) (Function.update t k (g (t k))) := fun h f j => by
  rw [Std.HashMap.getElem?_alter, Function.update_apply]; exact den_ite' (propext (beq_iff_eq.trans eq_comm)) (den_app f (h k)) (h j)
@[den] theorem den_mapIsEmpty : den ω s t → den ω s.isEmpty (decide (∀ k, t k = none)) := fun h => Bool.eq_iff_iff.2 <| by
  simp only [Std.HashMap.isEmpty_iff_forall_contains, Std.HashMap.contains_eq_isSome_getElem?, fun k => den_eq (den_isSome (h k))]; simp
end
end

/-! ## Monads -/
instance : Sem (ForInStep α) (ForInStep β) := ⟨fun ω a b => (a matches .done _) = (b matches .done _) ∧ den ω a.value b.value, fun h g => ⟨g.1, Sem.mono h g.2⟩⟩
instance : Sem (MProd α α') (β × β') := ⟨fun ω a b => den ω (a.1, a.2) b, Sem.mono⟩
@[den] theorem den_mprod {a b a' b'} : den ω a b → den ω a' b' → den ω (⟨a, a'⟩ : MProd α α') (b, b') := And.intro
@[den] theorem den_mfst {z : MProd α α'} {w} : den ω z w → den ω z.1 w.1 := And.left
@[den] theorem den_msnd {z : MProd α α'} {w} : den ω z w → den ω z.2 w.2 := And.right
@[den] theorem den_yield {a : α} {b} : den ω a b → den ω (ForInStep.yield a) (.yield b) := And.intro rfl
@[den] theorem den_done {a : α} {b} : den ω a b → den ω (ForInStep.done a) (.done b) := And.intro rfl
instance : LawfulMonad W := LawfulMonad.mk' W (fun _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl
instance : LawfulMonad V := LawfulMonad.mk' V (fun _ => rfl) (fun _ _ => rfl) fun _ _ _ => rfl
variable {M N : Type → Type} [Monad M] [Monad N] [MonadSem M N] [LawfulMonad M] [LawfulMonad N] {l : List α} {m : List β} {x : M α} {y : N β}
@[den] theorem den_pure {a : α} {b} : den ω a b → den ω (pure a : M α) (pure b) := MonadSem.pure
@[den] theorem den_bind {f : α → M α'} {g} : den ω x y → den ω f g → den ω (x >>= f) (y >>= g) := MonadSem.bind
@[den] theorem den_listCoe {f : α → α'} {g} : den ω l m → den ω f g → den ω (l >>= fun a => pure (f a)) (m.map g) := fun h f => by simpa [← List.map_eq_flatMap] using den_map f h
@[den] theorem den_optionCoe {l : Option α} {m} {f : α → α'} {g} : den ω l m → den ω f g → den ω (l >>= fun a => pure (f a)) (m.map g) := fun h f => by cases h; exacts [.some (den_app f ‹_›), .none]
@[den] theorem den_fmap {f : α → α'} {g} : den ω f g → den ω x y → den ω (f <$> x) (g <$> y) := fun f h => by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact den_bind h fun _ l _ _ e => den_pure (f _ l _ _ e)
@[den] theorem den_discard : den ω x y → den ω (discard x) (y >>= fun _ => pure ()) := fun h => by
  rw [discard, map_const, Function.comp, map_eq_pure_bind]; exact den_bind h fun _ _ _ _ _ => den_pure rfl
@[den] theorem den_seqLeft {f : Unit → M α'} {g} : den ω x y → den ω f g → den ω (SeqLeft.seqLeft x f) (y >>= fun b => g () >>= fun _ => pure b) := fun h u => by
  rw [show SeqLeft.seqLeft x f = _ from seqLeft_eq_bind x (f ())]; exact den_bind h fun _ l _ _ e => den_bind (u _ l _ _ rfl) fun _ l _ _ _ => den_pure (Sem.mono l e)
theorem den_loop {s : List α → γ} {t : List β → δ} (h : den ω l m) (nil : den ω (s []) (t []))
    (cons : ∀ {a b l m}, ω ≤ ω → den ω a b → den ω (s l) (t m) → den ω (s (a :: l)) (t (b :: m))) : den ω (s l) (t m) := by
  induction h; exacts [nil, cons le_rfl ‹_› ‹_›]
@[den] theorem den_mapM {f : α → M α'} {g} : den ω f g → den ω l m → den ω (l.mapM f) (m.mapM g) := fun f h => den_loop h (by simpa using den_pure den_nil) fun l e ih => by
  rw [List.mapM_cons, List.mapM_cons]
  exact den_bind (f _ l _ _ e) fun _ l _ _ a => den_bind (Sem.mono l ih) fun _ l _ _ b => den_pure (.cons (Sem.mono l a) b)
@[den] theorem den_flatMapM {f : α → M (List α')} {g} : den ω f g → den ω l m → den ω (l.flatMapM f) (m.flatMapM g) := fun f h => den_loop h (by simpa using den_pure den_nil) fun l e ih => by
  rw [List.flatMapM_cons, List.flatMapM_cons]
  exact den_bind (f _ l _ _ e) fun _ l _ _ a => den_bind (Sem.mono l ih) fun _ l _ _ b => den_pure (den_append (Sem.mono l a) b)
@[den] theorem den_filterMapM {f : α → M (Option α')} {g} : den ω f g → den ω l m → den ω (l.filterMapM f) (m.filterMapM g) := fun f h => den_loop h (by simpa using den_pure den_nil) fun l e ih => by
  rw [List.filterMapM_cons, List.filterMapM_cons]
  refine den_bind (f _ l _ _ e) fun _ l _ _ a => ?_
  cases a; exacts [den_bind (Sem.mono l ih) fun _ l _ _ b => den_pure (.cons (Sem.mono l ‹_›) b), Sem.mono l ih]
@[den] theorem den_filterM {f : α → M Bool} {g} : den ω f g → den ω l m → den ω (l.filterM f) (m.filterM g) := fun u h =>
  den_bind (den_loop (s := List.filterAuxM f) (t := List.filterAuxM g) h (fun _ _ _ _ => den_pure) (fun _ e ih _ l _ _ a =>
    den_bind (u _ l _ _ (Sem.mono l e)) fun _ l' c _ d => ih _ (l.trans l') _ _ (Sem.mono l' (by
      cases den_eq d; cases c; exacts [a, .cons (Sem.mono l e) a]))) _ le_rfl _ _ .nil) fun _ _ _ _ a => den_pure (den_reverse a)
@[den] theorem den_arrayMapM {l : Array α} {m} {f : α → M α'} {g} : den ω f g → den ω l m → den ω (l.mapM f) (m.mapM g) := fun f h => by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList]; exact den_fmap (fun _ _ _ _ => id) (den_mapM f h)
@[den] theorem den_seqRight {f : Unit → M α'} {g} : den ω x y → den ω f g → den ω (SeqRight.seqRight x f) (y >>= fun _ => g ()) := fun h u => by
  rw [show SeqRight.seqRight x f = _ from seqRight_eq_bind x (f ())]; exact den_bind h fun _ l _ _ _ => u _ l _ _ rfl
@[den] theorem den_transpose {l : List (List α)} {m} : den ω l m → den ω l.transpose m.transpose :=
  den_foldr (α' := Array (List α)) (fun ω _ _ _ a _ l _ _ b =>
    have := den_arrayMapM (M := StateT (List α) Id) (N := StateT (List β) Id) (β := List β) (β' := List β) (f := List.transpose.pop) (g := List.transpose.pop)
      (fun _ _ _ _ c _ l _ _ d => by cases d; exacts [⟨Sem.mono l c, .nil⟩, ⟨.cons ‹_› (Sem.mono l c), ‹_›⟩]) b _ le_rfl _ _ (Sem.mono l a)
    den_foldl (fun _ _ _ _ c _ l _ _ d => den_push (Sem.mono l c) (.cons d .nil)) this.1 this.2) .nil
@[den] theorem den_foldlM {f : α' → α → M α'} {g a b} : den ω f g → den ω a b → den ω l m → den ω (l.foldlM f a) (m.foldlM g b) := fun u a h =>
  (den_loop (s := fun l a => l.foldlM f a) (t := fun m b => m.foldlM g b) h (fun _ _ _ _ a => den_pure a) fun _ e ih _ l _ _ a => by
    simp only [List.foldlM_cons]; exact den_bind (u _ l _ _ a _ le_rfl _ _ (Sem.mono l e)) (Sem.mono l ih)) _ le_rfl _ _ a
@[den] theorem den_forM {f : α → M PUnit} {g} : den ω l m → den ω f g → den ω (l.forM f) (m.forM g) := fun h f => den_loop (s := (·.forM _)) (t := (·.forM _)) h (den_pure rfl) fun l e ih =>
  den_bind (f _ l _ _ e) fun _ l _ _ _ => Sem.mono l ih
@[den] theorem den_forIn {a : α'} {b} {f : α → α' → M (ForInStep α')} {g} : den ω l m → den ω a b → den ω f g → den ω (forIn l a f) (forIn m b g) := fun h a u =>
  (den_loop (s := fun l a => forIn l a f) (t := fun m b => forIn m b g) h (fun _ _ _ _ a => den_pure a) fun _ e ih _ l _ _ a => by
    simp only [List.forIn_cons]
    refine den_bind (u _ l _ _ (Sem.mono l e) _ le_rfl _ _ a) fun _ l' x y d => ?_
    cases x <;> cases y; exacts [den_pure d.2, (nomatch d.1), (nomatch d.1), ih _ (l.trans l') _ _ d.2]) _ le_rfl _ _ a
@[den] theorem den_forInArray {l : Array α} {m} {a : α'} {b} {f : α → α' → M (ForInStep α')} {g} :
    den ω l m → den ω a b → den ω f g → den ω (forIn l a f) (forIn m.toList b g) := fun h a f => by rw [← Array.forIn_toList]; exact den_forIn h a f
@[den] theorem den_forInOption {l : Option α} {m} {a : α'} {b} {f : α → α' → M (ForInStep α')} {g} :
    den ω l m → den ω a b → den ω f g → den ω (forIn l a f) (forIn m.toList b g) := fun h a f => by rw [← Option.forIn_toList]; exact den_forIn (den_toList h) a f
@[den] theorem den_optionMapM {o : Option α} {u} {f : α → M α'} {g} : den ω f g → den ω o u → den ω (o.mapM f) (u.mapM g) := fun f h => by
  cases h; exacts [den_fmap (fun _ _ _ _ => .some) (den_app f ‹_›), den_pure .none]
@[den] theorem den_getDM {o : Option α} {u} : den ω o u → den ω x y → den ω (o.getDM x) (u.getDM y) := fun h x => by cases h; exacts [den_pure ‹_›, x]
@[den] theorem den_idRun {x : Id α} {y : Id β} : den ω x y → den ω x.run y.run := id
/-- Lifts, and reads and writes of a page's state. -/
class LiftSem (M M' : Type → Type) {N N' : outParam (Type → Type)} [Monad M] [Monad M'] [outParam (Monad N)] [outParam (Monad N')]
    [MonadSem M N] [MonadSem M' N'] [MonadLiftT M M'] where
  lift : ∀ {β}, N β → N' β
  den : ∀ {α β} [Sem α β] {ω} {x : M α} {y : N β}, den ω x y → den ω (monadLift x : M' α) (lift y)
instance : LiftSem M M := ⟨id, id⟩
instance : LiftSem W P := ⟨id, id⟩
instance {M' N'} [Monad M'] [Monad N'] [MonadSem M' N'] [MonadLiftT M M'] [LiftSem M M'] : LiftSem M (StateT γ M') :=
  ⟨fun y => StateT.lift (LiftSem.lift M M' y), fun h _ le _ _ d => MonadSem.bind (Sem.mono le (LiftSem.den h)) fun _ l _ _ e => MonadSem.pure ⟨e, Sem.mono l d⟩⟩
@[den] theorem den_monadLift {M' N'} [Monad M'] [Monad N'] [MonadSem M' N'] [MonadLiftT M M'] [LiftSem M M'] :
    den ω x y → den ω (monadLift x : M' α) (LiftSem.lift M M' y) := LiftSem.den
class ThrowSem (M : Type → Type) {N : outParam (Type → Type)} [Monad M] [outParam (Monad N)] [MonadSem M N] [MonadExceptOf String M] where
  fail : ∀ {β}, N β
  den : ∀ {α β} [Sem α β] {ω} {e : String}, den ω (MonadExceptOf.throw e : M α) (fail : N β)
instance : ThrowSem P := ⟨V.fail, fun _ _ _ _ _ _ _ _ _ _ => nofun⟩
instance [MonadExceptOf String M] [ThrowSem M] : ThrowSem (StateT γ M) := ⟨StateT.lift (ThrowSem.fail M),
  fun _ _ _ _ d => MonadSem.bind ThrowSem.den fun _ l _ _ e => MonadSem.pure ⟨e, Sem.mono l d⟩⟩
@[den] theorem den_fail [MonadExceptOf String M] [ThrowSem M] {e : String} : den ω (throw e : M α) (ThrowSem.fail M) := ThrowSem.den
@[den] theorem den_get : den ω (StateT.get : StateT α M α) StateT.get := fun _ _ _ _ h => den_pure ⟨h, h⟩
@[den] theorem den_set {a : α} {b} : den ω a b → den ω (StateT.set a : StateT α M PUnit) (StateT.set b) := fun a _ l _ _ _ => den_pure ⟨rfl, Sem.mono l a⟩
@[den] theorem den_modifyGet {f : α → α' × α} {g} : den ω f g → den ω (StateT.modifyGet f : StateT α M α') (StateT.modifyGet g) := fun f _ l _ _ h => den_pure (f _ l _ _ h)
@[den] theorem den_stateLift : den ω x y → den ω (StateT.lift x : StateT γ M α) (StateT.lift y) := LiftSem.den (M := M) (M' := StateT γ M)
@[den] theorem den_run {x : StateT γ M α} {y s t} : den ω x y → den ω s t → den ω (x.run s) (y.run t) := den_app
@[den] theorem den_run' {x : StateT γ M α} {y s t} : den ω x y → den ω s t → den ω (x.run' s) (y.run' t) := fun x s => den_fmap (fun _ _ _ _ => den_fst) (den_app x s)
end Readable.Direct
