-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for indices, expressions, arrays and coins. -/
import Gauge.Twin
namespace Readable.Gauge
open KL
variable [Setting] {ω : World}
/-- The grade of a product. -/
def times (a b : ℕ) : ℕ := max (max a b) (a + b - 1)
def largest (l : List ℕ) : ℕ := l.foldr max 0
def flat' (n : ℕ) : ℕ := if n ≤ 1 then n else top
section
variable {c : Bool} {a b : Ex} {x y n : ℕ}
theorem Graded.number {k} : Graded c ω (.number k) 0 := fun _ j t m => by
  have : t.fs = [] := by revert m; show t ∈ ite .. → _; split <;> simp +contextual
  cases c <;> simp [World.Within, this]
theorem Graded.bare {h is} (u : h.ids = []) (v : c → h.names = []) : Graded c ω (.factor h is) 0 := fun _ j t m => by
  cases List.mem_singleton.1 m; cases c <;> cases h <;> simp_all [World.Within, one, World.degree, Head.ids]
theorem Graded.add (h : Graded c ω a x) (g : Graded c ω b y) : Graded c ω (a + b) (max x y) := fun u j t m =>
  (List.mem_append.1 m).elim (h.mono le_rfl (le_max_left ..) u _ t) (g.mono le_rfl (le_max_right ..) u _ t)
theorem Graded.mul (h : Graded c ω a x) (g : Graded c ω b y) : Graded c ω (a * b) (times x y) := fun u j t m => by
  obtain ⟨p, hp, m⟩ := List.mem_flatMap.1 m; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 m
  have l : x ≤ times x y ∧ y ≤ times x y := by unfold times; omega
  have hp := h (l.1.trans_lt u) _ p hp; have hq := g (l.2.trans_lt u) _ q hq
  have a := hp.mono le_rfl l.1; have b := hq.mono le_rfl l.2
  cases c; swap; · exact List.forall_mem_append.2 ⟨a, b⟩
  exact ⟨List.forall_mem_append.2 ⟨a.1, b.1⟩, by have := hp.2; have := hq.2; simp only [Term.inside, List.map_append, List.sum_append, times]; omega⟩
theorem Graded.neg (h : Graded c ω a x) : Graded c ω (-a) x := fun u j _ m => let ⟨p, hp, e⟩ := List.mem_map.1 m; e ▸ (h u j p hp :)
theorem Graded.upTo {f} (h : ∀ i, Graded c ω (f i) x) : Graded c ω (.upTo n f) x := by
  unfold Ex.upTo; split; · exact number.mono le_rfl x.zero_le
  by_cases e : n = 1 <;> [erw [if_pos e]; erw [if_neg e]]; exacts [h _, fun u j _ m => let ⟨p, hp, e⟩ := List.mem_map.1 m; e ▸ (h _ u _ p hp :)]
theorem Graded.total {as xs} (h : List.Forall₂ (Graded c ω) as xs) : Graded c ω (total as) (largest xs) := by
  induction h with
  | nil => exact fun _ _ => nofun
  | @cons a _ l _ h _ ih =>
    rw [show Readable.total (a :: l) = a + Readable.total l from funext fun _ => by rw [Readable.total]; erw [List.mapM_cons (m := StateM ℕ)]; rfl]; exact h.add ih
theorem Graded.product {as xs} (h : List.Forall₂ (Graded c ω) as xs) : Graded c ω (product as) (xs.foldr times 0) := by
  induction h; exacts [number, mul ‹_› ‹_›]
theorem Graded.plain {as : List Ex} (h : ∀ a ∈ as, Graded c ω a x) (one : c ∨ x = 0) : Graded c ω (Readable.product as) x := by
  induction as with
  | nil => exact number.mono le_rfl x.zero_le
  | cons a l ih =>
    have p := h a (.head _); have q := ih fun a m => h a (.tail _ m)
    obtain rfl | rfl := one; swap; · exact p.mul q
    intro u j t m; obtain ⟨_, hp, m⟩ := List.mem_flatMap.1 m; obtain ⟨_, hq, rfl⟩ := List.mem_map.1 m
    exact List.forall_mem_append.2 ⟨p u _ _ hp, q u _ _ hq⟩
theorem Graded.leaf {i is} (h : x < top → ω.Reads x i) : Graded false ω (.factor (.leaf i) is) x := fun u j t m => by
  cases List.mem_singleton.1 m; have := (h u).2
  exact ⟨by simpa [one, Head.ids] using h u, by simp only [one, List.map, World.degree, List.sum_singleton]; omega⟩
theorem Graded.power {i is} (h : x < top → ω.Reads x i) : Graded false ω (.factor (.power i) is) (flat' x) := fun u j t m => by
  unfold flat' at *; split at u; swap; · omega
  cases List.mem_singleton.1 m; have : ω.grade i - 1 = 0 := by have := (h u).2; omega
  rw [if_pos ‹_›]; exact ⟨by simpa [one, Head.ids] using h u, by cases is <;> simp [one, World.degree, this]⟩
theorem has_fixed {i} (h : ¬Computed i ∧ (i < 2 ^ 38 ∨ 2 ^ 44 ≤ i ∧ i % 8 = 0)) : ω.Has (fixedGrade i) i := ⟨⟨h.2, (absurd · h.1)⟩, (if_neg h.1).le⟩
end
section
variable {i j : Ix} {n x y : ℕ} {a b : Ex} {is js : List Ix} {ns : List ℕ}
omit [Setting] in
theorem forall₂_mapIdx {α β γ δ} {R : α → β → Prop} {S : γ → δ → Prop} {l m f g} (h : List.Forall₂ R l m)
    (u : ∀ i a b, R a b → S (f i a) (g i b)) : List.Forall₂ S (l.mapIdx f) (m.mapIdx g) := by
  induction h generalizing f g with
  | nil => exact .nil
  | cons h _ ih => simpa using ⟨u _ _ _ h, ih fun _ => u _⟩
@[denG] theorem den_num : den ω (num n) () := trivial
@[denG] theorem den_ixNat : den ω (OfNat.ofNat n : Ix) () := trivial
@[denG] theorem den_ixAdd : den ω (i + j) () := trivial
@[denG] theorem den_ixMul : den ω (n * j) () := trivial
@[denG] theorem den_digits {l} : den ω (digits l) () := trivial
@[denG] theorem den_number {c : ℤ} : den ω (Ex.number c) 0 := Graded.number
@[denG] theorem den_exNat : den ω (OfNat.ofNat n : Ex) 0 := Graded.number
theorem den_zero : den ω (0 : Ex) 0 := Graded.number
@[denG] theorem den_add : den ω a x → den ω b y → den ω (a + b) (max x y) := Graded.add
@[denG] theorem den_mul : den ω a x → den ω b y → den ω (a * b) (times x y) := Graded.mul
@[denG] theorem den_neg : den ω a x → den ω (-a) x := Graded.neg
@[denG] theorem den_sub : den ω a x → den ω b y → den ω (a - b) (max x y) := fun h g => Graded.add h g.neg
@[denG] theorem den_upTo {f g} : den ω f g → den ω (Ex.upTo n f) (g ()) := fun h => Graded.upTo fun _ => den_app h trivial
theorem den_units {α} {l : List α} {f : ℕ → α → Ix} : den ω (l.mapIdx f) (l.map fun _ => ()) := List.forall₂_of_length_eq_of_get (by simp) fun _ _ _ => trivial
@[denG] theorem den_overAll {f g} : den ω f g → den ω (Ex.overAll ns f) (g (ns.map fun _ => ())) := fun h => by
  induction ns generalizing f g with
  | nil => exact (den_app h .nil :)
  | cons _ _ ih => exact Graded.upTo fun _ => ih (g := fun l => g (() :: l)) fun _ l _ _ e => h _ l _ _ (.cons trivial e)
@[denG] theorem den_total {as xs} : den ω as xs → den ω (total as) (largest xs) := Graded.total
@[denG] theorem den_product {as xs} : den ω as xs → den ω (product as) (xs.foldr times 0) := Graded.product
@[denG] theorem den_same : den ω (Readable.same i j) 0 := Graded.bare rfl nofun
@[denG] theorem den_sameAll : den ω (sameAll is) fun _ => 0 := fun _ _ _ _ _ => by
  unfold sameAll; split; exacts [Graded.plain (fun _ m => let ⟨_, _, e⟩ := List.mem_iff_getElem.1 m; e ▸ List.getElem_zipWith ▸ den_same) (.inr rfl), den_zero]
@[denG] theorem den_onFirst {f : Ix → List Ix → Ex} {g} : den ω f g → den ω (onFirst f) (onFirst g) := fun h _ a _ _ b => by
  cases b; exacts [den_zero, h _ a _ _ ‹_› _ le_rfl _ _ ‹_›]
@[denG] theorem den_onNone : den ω a x → den ω (onNone a : List Ix → Ex) (onNone x) := fun h _ a _ _ b => by
  cases b; exacts [Sem.mono a h, den_zero]
@[denG] theorem den_funAdd {α β} [Sem α β] {f f' : α → Ex} {g g'} : den ω f g → den ω f' g' → den ω (f + f') fun b => max (g b) (g' b) :=
  fun h g _ a _ _ b => den_add (h _ a _ _ b) (g _ a _ _ b)
@[denG] theorem den_funZero {α β} [Sem α β] : den ω (0 : α → Ex) fun _ => 0 := fun _ _ _ _ _ => den_zero
@[denG] theorem den_funOne {α β} [Sem α β] : den ω (1 : α → Ex) fun _ => 0 := fun _ _ _ _ _ => den_exNat
theorem den_arr {f g} : den ω f g → den ω (Arr.mk ns f) ⟨ns, g⟩ := fun h => ⟨rfl, h⟩
@[denG] theorem den_arrOnly {f g} : den ω f g → den ω (Arr.mk ns f) ⟨ns, only ns.length (g (blanks ns.length))⟩ := fun h => ⟨rfl, den_arity _ h⟩
@[denG] theorem den_arrShape {a : Arr} {b} : den ω a b → den ω a.shape b.shape := fun h => Same.iff.2 h.1
@[denG] theorem den_arrEntry {a : Arr} {b} : den ω a b → den ω a.entry b.entry := (·.2)
@[denG] theorem den_leafShape {a : Leaf} {b} : den ω a b → den ω a.shape b.shape := fun h => Same.iff.2 h.1
@[denG] theorem den_leaf {a : Leaf} {b} : den ω a b → den ω (Ex.factor (.leaf a.id)) fun _ => b.grade := fun h _ l _ _ _ => Graded.leaf ((Sem.mono l h).2 · |>.reads)
@[denG] theorem den_power {a : Leaf} {b} : den ω a b → den ω (a.power i js) (flat' b.grade) := fun h => Graded.power (h.2 · |>.reads)
@[denG] theorem den_reshaped {a : Leaf} {b} : den ω a b → den ω (Leaf.mk a.id ns) { b with shape := ns } := fun h => ⟨rfl, h.2⟩
@[denG] theorem den_start : den ω (Leaf.mk n ns) ⟨ns, if n < 2 ^ 38 then fixedGrade n else top⟩ :=
  ⟨rfl, by dsimp only; split; exacts [fun _ => has_fixed ⟨by unfold Computed; omega, .inl ‹_›⟩, (absurd · (lt_irrefl _))]⟩
@[denG] theorem den_word {id rows c} : den ω (Codeword.mk id n rows c) ⟨n, rows⟩ := ⟨rfl, rfl⟩
@[denG] theorem den_wordN {a : Codeword} {b} : den ω a b → den ω a.n b.n := And.left
@[denG] theorem den_wordRows {a : Codeword} {b} : den ω a b → den ω a.rows b.rows := And.right
@[denG] theorem den_domain : den ω domain ⟨[2 ^ 32], 0⟩ := den_start
@[denG] theorem den_coinSize {k : Coin} {c} : den ω k c → den ω k.size c := id
@[denG] theorem den_pow {k : Coin} : den ω (k.pow n) 0 := Graded.bare rfl nofun
@[denG] theorem den_coin {k : Coin} : den ω k.entry fun _ => 0 := fun _ _ _ _ _ => by unfold Coin.entry; split <;> exact Graded.bare rfl nofun
@[denG] theorem den_rational {c : ℚ} : den ω (Ex.rational c) 0 := by
  unfold Ex.rational; split_ifs; exacts [den_number, den_mul den_number (Graded.power (x := 0) fun _ => ⟨.inl (.inl rfl), ω.half.le⟩), den_number]
@[denG] theorem den_eqAt {r} : den ω (eqAt r) fun _ => 0 := fun _ _ _ _ _ =>
  Graded.plain (fun _ m => let ⟨_, _, e⟩ := List.mem_mapIdx.1 m; e ▸ .bare rfl nofun) (.inr rfl)
@[denG] theorem den_productOf {r} : den ω (productOf r) 0 := Graded.plain (List.forall_mem_map.2 fun _ _ => den_pow) (.inr rfl)
@[denG] theorem den_secret {k f g} : den ω f g → den ω (Secret.mk k ns f n) ⟨k, ns, g, n⟩ := fun h => ⟨rfl, rfl, h, rfl⟩
@[denG] theorem den_secretStop {a : Secret} {b} : den ω a b → den ω a.stop b.stop := (·.2.2.2)
@[denG] theorem den_secretKey {a : Secret} {b} : den ω a b → den ω a.key b.key := (·.1)
@[denG] theorem den_secretShape {a : Secret} {b} : den ω a b → den ω a.shape b.shape := fun h => Same.iff.2 h.2.1
@[denG] theorem den_secretEntry {a : Secret} {b} : den ω a b → den ω a.entry b.entry := (·.2.2.1)
end

/-- Defaults mean defaults. -/
class Defaults (α : Type) {β : outParam Type} [Sem α β] [Inhabited α] [outParam (Inhabited β)] : Prop where
  den : ∀ ω, den ω (default : α) default
@[denG] theorem den_default {α β} [Sem α β] [Inhabited α] [Inhabited β] [Defaults α] : den ω (default : α) default := Defaults.den ω
instance {α} [Sem α α] [Same α] [Inhabited α] : Defaults α := ⟨fun ω => den_refl ω _⟩
instance : Inhabited ArrV := ⟨[], values zeros⟩
instance : Inhabited LeafV := ⟨[], 0⟩
instance : Inhabited WordV := ⟨0, 0⟩
instance : Inhabited SecretV := ⟨0, [], onZeros zeros, 0⟩
instance : Defaults Ix := ⟨fun _ => trivial⟩
instance : Defaults Ex := ⟨fun _ => den_zero⟩
instance {α β α' β'} [Sem α β] [Sem α' β'] [Inhabited α'] [Inhabited β'] [Defaults α'] : Defaults (α → α') := ⟨fun _ _ _ _ _ _ => den_default⟩
instance {α β α' β'} [Sem α β] [Sem α' β'] [Inhabited α] [Inhabited β] [Defaults α] [Inhabited α'] [Inhabited β'] [Defaults α'] :
    Defaults (α × α') := ⟨fun _ => ⟨den_default, den_default⟩⟩
instance {α β} [Sem α β] : Defaults (List α) := ⟨fun _ => .nil⟩
instance {α β} [Sem α β] : Defaults (Array α) := ⟨fun _ => .nil⟩
instance {α β} [Sem α β] : Defaults (Option α) := ⟨fun _ => .none⟩
instance : Defaults Arr := ⟨fun _ => ⟨rfl, Freezes.ok (b := fun _ => 0) fun _ _ _ _ _ => den_zero⟩⟩
instance : Defaults Leaf := ⟨fun _ => den_reshaped den_domain⟩
instance : Defaults Codeword := ⟨fun _ => ⟨rfl, rfl⟩⟩
instance : Defaults Coin := ⟨fun _ => rfl⟩
instance : Defaults Secret := ⟨fun _ => ⟨rfl, rfl, Freezes.ok (b := id) fun _ _ _ _ h => h, rfl⟩⟩
end Readable.Gauge
