-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for indices, expressions, arrays and coins. -/
import Gauge.Advice.Twin
namespace Readable.Advised
open KL
variable [Setting] {ω : World}
/-- The grade of a product. -/
def times (a b : ℕ) : ℕ := if a < 4 ∨ b < 4 then a ||| b else top
def largest (l : List ℕ) : ℕ := l.foldr (· ||| ·) 0
def flat' (n : ℕ) : ℕ := if n < 4 then n else top
section
variable {c : Bool} {a b : Ex} {x y n : ℕ}
theorem Graded.number {k} : Graded c ω (.number k) 0 := fun _ j t m => by
  have : t.fs = [] := by revert m; show t ∈ ite .. → _; split <;> simp +contextual
  cases c <;> simp [World.Within, this]
theorem Graded.bare {h is} (u : h.ids = []) (v : ∀ k ∈ h.names, Viewed k.2) : Graded c ω (.factor h is) 0 := fun _ j t m => by
  cases List.mem_singleton.1 m; cases c <;> simp [World.Within, World.Fit, one, advising, u] <;> exact fun _ _ => v _
theorem Graded.add (h : Graded c ω a x) (g : Graded c ω b y) : Graded c ω (a + b) (x ||| y) := fun u j t m =>
  (List.mem_append.1 m).elim (h.mono le_rfl .left u _ t) (g.mono le_rfl .right u _ t)
omit [Setting] in
theorem Plainly.not {i} (h : Plainly n i) : ¬isAdvised i := by simp only [Plainly, isHeld, isAdvised, decide_eq_true_eq] at *; omega
theorem World.Fit.rests {f : Factor} {i} (h : ω.Fit n f) (m : i ∈ f.1.ids) (u : isAdvised i) : f.1 = .leaf i ∧ ω.Rests n i := by
  obtain a | a | a := h.2 i m; exacts [absurd u a.not, by rw [a.1] at m; cases List.mem_singleton.1 m; exact absurd u (by decide), a]
theorem World.Within.none {t} (h : ω.Within false n t) (lt : n < 4) : t.fs.countP advising = 0 := List.countP_eq_zero.2 fun f m u =>
  let ⟨_, a, b⟩ := List.any_eq_true.1 u; lt.not_ge ((h.1 f m).rests a b).2.1
theorem Graded.mul (h : Graded c ω a x) (g : Graded c ω b y) : Graded c ω (a * b) (times x y) := fun u j t m => by
  obtain ⟨p, hp, m⟩ := List.mem_flatMap.1 m; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 m
  unfold times at u ⊢; split at u; swap; · cases u
  have hp := h (Among.left.even u) _ p hp; have hq := g (Among.right.even u) _ q hq
  rw [if_pos ‹_›]; cases c; swap; · exact List.forall_mem_append.2 ⟨hp, hq⟩
  refine ⟨List.forall_mem_append.2 ⟨(hp.mono le_rfl .left).1, (hq.mono le_rfl .right).1⟩, ?_⟩
  have := hp.2; have := hq.2; have := hp.none; have := hq.none; simp only [Term.inside, List.countP_append]; omega
theorem Graded.neg (h : Graded c ω a x) : Graded c ω (-a) x := fun u j _ m => let ⟨p, hp, e⟩ := List.mem_map.1 m; e ▸ (h u j p hp :)
theorem Graded.upTo {f} (h : ∀ i, Graded c ω (f i) x) : Graded c ω (.upTo n f) x := by
  unfold Ex.upTo; split; · exact number.mono le_rfl .zero
  by_cases e : n = 1 <;> [erw [if_pos e]; erw [if_neg e]]; exacts [h _, fun u j _ m => let ⟨p, hp, e⟩ := List.mem_map.1 m; e ▸ (h _ u _ p hp :)]
theorem Graded.total {as xs} (h : List.Forall₂ (Graded c ω) as xs) : Graded c ω (total as) (largest xs) := by
  induction h with
  | nil => exact fun _ _ => nofun
  | @cons a _ l _ h _ ih =>
    rw [show Readable.total (a :: l) = a + Readable.total l from funext fun _ => by rw [Readable.total]; erw [List.mapM_cons (m := StateM ℕ)]; rfl]; exact h.add ih
theorem Graded.product {as xs} (h : List.Forall₂ (Graded c ω) as xs) : Graded c ω (product as) (xs.foldr times 0) := by
  induction h; exacts [number, mul ‹_› ‹_›]
theorem Graded.plain {as : List Ex} (h : ∀ a ∈ as, Graded c ω a 0) : Graded c ω (Readable.product as) 0 := by
  induction as with | nil => exact number | cons a l ih => exact (h a (.head _)).mul (ih fun a m => h a (.tail _ m))
theorem Graded.single {h is} (u : x % 2 = 0 → ω.Fit x (h, is)) : Graded false ω (.factor h is) x := fun v j t m => by
  cases List.mem_singleton.1 m; exact ⟨List.forall_mem_singleton.2 (u v), List.countP_le_length⟩
theorem Graded.leaf {i is} (h : x % 2 = 0 → Plainly x i ∨ ω.Rests x i) : Graded false ω (.factor (.leaf i) is) x :=
  single fun u => ⟨nofun, List.forall_mem_singleton.2 ((h u).imp_right (.inr ⟨rfl, ·⟩))⟩
theorem Graded.power {i is} (h : x % 2 = 0 → Plainly x i ∨ ω.Rests x i) : Graded false ω (.factor (.power i) is) (flat' x) := by
  unfold flat'; split; exacts [single fun u => ⟨nofun, List.forall_mem_singleton.2 (.inl ((h u).resolve_right fun a => absurd a.1 (by omega)))⟩, nofun]
theorem den_held {i ns} (h : isHeld i) : den ω (Leaf.mk i ns) ⟨ns, 0, false⟩ := ⟨rfl, fun _ => .inl (.inl h), nofun⟩
theorem held_of {a : Leaf} {b} (h : den ω a b) (e : b.grade = 0) : isHeld a.id := by
  have := h.2.1 (by rw [e]); rw [e] at this; obtain (a | a) | a := this; exacts [a, absurd a.1 (by decide), absurd a.1 (by decide)]
end
section
variable {i j : Ix} {n x y : ℕ} {a b : Ex} {is js : List Ix} {ns : List ℕ}
omit [Setting] in
theorem forall₂_mapIdx {α β γ δ} {R : α → β → Prop} {S : γ → δ → Prop} {l m f g} (h : List.Forall₂ R l m)
    (u : ∀ i a b, R a b → S (f i a) (g i b)) : List.Forall₂ S (l.mapIdx f) (m.mapIdx g) := by
  induction h generalizing f g with
  | nil => exact .nil
  | cons h _ ih => simpa using ⟨u _ _ _ h, ih fun _ => u _⟩
@[denA] theorem den_num : den ω (num n) () := trivial
@[denA] theorem den_ixNat : den ω (OfNat.ofNat n : Ix) () := trivial
@[denA] theorem den_ixAdd : den ω (i + j) () := trivial
@[denA] theorem den_ixMul : den ω (n * j) () := trivial
@[denA] theorem den_digits {l} : den ω (digits l) () := trivial
@[denA] theorem den_number {c : ℤ} : den ω (Ex.number c) 0 := Graded.number
@[denA] theorem den_exNat : den ω (OfNat.ofNat n : Ex) 0 := Graded.number
theorem den_zero : den ω (0 : Ex) 0 := Graded.number
@[denA] theorem den_add : den ω a x → den ω b y → den ω (a + b) (x ||| y) := Graded.add
@[denA] theorem den_mul : den ω a x → den ω b y → den ω (a * b) (times x y) := Graded.mul
@[denA] theorem den_neg : den ω a x → den ω (-a) x := Graded.neg
@[denA] theorem den_sub : den ω a x → den ω b y → den ω (a - b) (x ||| y) := fun h g => Graded.add h g.neg
@[denA] theorem den_upTo {f g} : den ω f g → den ω (Ex.upTo n f) (g ()) := fun h => Graded.upTo fun _ => den_app h trivial
theorem den_units {α} {l : List α} {f : ℕ → α → Ix} : den ω (l.mapIdx f) (l.map fun _ => ()) := List.forall₂_of_length_eq_of_get (by simp) fun _ _ _ => trivial
@[denA] theorem den_overAll {f g} : den ω f g → den ω (Ex.overAll ns f) (g (ns.map fun _ => ())) := fun h => by
  induction ns generalizing f g with
  | nil => exact (den_app h .nil :)
  | cons _ _ ih => exact Graded.upTo fun _ => ih (g := fun l => g (() :: l)) fun _ l _ _ e => h _ l _ _ (.cons trivial e)
@[denA] theorem den_total {as xs} : den ω as xs → den ω (total as) (largest xs) := Graded.total
@[denA] theorem den_product {as xs} : den ω as xs → den ω (product as) (xs.foldr times 0) := Graded.product
@[denA] theorem den_same : den ω (Readable.same i j) 0 := Graded.bare rfl nofun
@[denA] theorem den_sameAll : den ω (sameAll is) fun _ => 0 := fun _ _ _ _ _ => by
  unfold sameAll; split; exacts [Graded.plain (fun _ m => let ⟨_, _, e⟩ := List.mem_iff_getElem.1 m; e ▸ List.getElem_zipWith ▸ den_same), den_zero]
@[denA] theorem den_onFirst {f : Ix → List Ix → Ex} {g} : den ω f g → den ω (onFirst f) (onFirst g) := fun h _ a _ _ b => by
  cases b; exacts [den_zero, h _ a _ _ ‹_› _ le_rfl _ _ ‹_›]
@[denA] theorem den_onNone : den ω a x → den ω (onNone a : List Ix → Ex) (onNone x) := fun h _ a _ _ b => by
  cases b; exacts [Sem.mono a h, den_zero]
@[denA] theorem den_funAdd {α β} [Sem α β] {f f' : α → Ex} {g g'} : den ω f g → den ω f' g' → den ω (f + f') fun b => g b ||| g' b :=
  fun h g _ a _ _ b => den_add (h _ a _ _ b) (g _ a _ _ b)
@[denA] theorem den_funZero {α β} [Sem α β] : den ω (0 : α → Ex) fun _ => 0 := fun _ _ _ _ _ => den_zero
@[denA] theorem den_funOne {α β} [Sem α β] : den ω (1 : α → Ex) fun _ => 0 := fun _ _ _ _ _ => den_exNat
theorem den_arr {f g} : den ω f g → den ω (Arr.mk ns f) ⟨ns, g⟩ := fun h => ⟨rfl, h⟩
@[denA] theorem den_arrOnly {f g} : den ω f g → den ω (Arr.mk ns f) ⟨ns, only ns.length (g (blanks ns.length))⟩ := fun h => ⟨rfl, den_arity _ h⟩
@[denA] theorem den_arrShape {a : Arr} {b} : den ω a b → den ω a.shape b.shape := fun h => Same.iff.2 h.1
@[denA] theorem den_arrEntry {a : Arr} {b} : den ω a b → den ω a.entry b.entry := (·.2)
@[denA] theorem den_leafShape {a : Leaf} {b} : den ω a b → den ω a.shape b.shape := fun h => Same.iff.2 h.1
@[denA] theorem den_leaf {a : Leaf} {b} : den ω a b → den ω (Ex.factor (.leaf a.id)) fun _ => b.grade := fun h _ l _ _ _ => Graded.leaf (Sem.mono l h).2.1
@[denA] theorem den_power {a : Leaf} {b} : den ω a b → den ω (a.power i js) (flat' b.grade) := fun h => Graded.power h.2.1
@[denA] theorem den_pow {k : Coin} {c} (h : den ω k c) : den ω (k.pow n) 0 := Graded.bare rfl (List.forall_mem_singleton.2 h.2)
@[denA] theorem den_reshaped {a : Leaf} {b} : den ω a b → den ω (Leaf.mk a.id ns) { b with shape := ns } := fun h => ⟨rfl, h.2⟩
@[denA] theorem den_start : den ω (Leaf.mk n ns) ⟨ns, if n < 2 ^ 34 then 0 else top, false⟩ := by
  split; exacts [den_held (decide_eq_true (.inl ‹_›)), ⟨rfl, nofun, nofun⟩]
@[denA] theorem den_reading {a : Leaf} {b} (h : den ω a b) : den ω (a.reading n) ⟨b.shape, if b.grade = 0 ∧ 0 < n ∧ n < 8 then 2 else top, false⟩ := by
  split; swap; · exact ⟨h.1, nofun, nofun⟩
  obtain ⟨u, _, _⟩ := ‹_ ∧ _›; refine ⟨h.1, fun _ => .inl (.inr ⟨show Nat.testBit 2 1 by decide, ?_⟩), nofun⟩
  dsimp only [Leaf.reading]; exact ⟨by omega, by omega, .inr (by convert held_of h u using 2; omega)⟩
@[denA] theorem den_twoPower : den ω (twoPower i) 2 := Graded.power (x := 2) fun _ => .inl (.inr ⟨rfl, by decide, by decide, .inl (by decide)⟩)
@[denA] theorem den_halfPower : den ω (halfPower i) 0 := Graded.single fun _ => ⟨nofun, fun _ _ => .inr (.inl ⟨rfl, nofun⟩)⟩
@[denA] theorem den_word {id rows c} : den ω (Codeword.mk id n rows c) ⟨n, rows⟩ := ⟨rfl, rfl⟩
@[denA] theorem den_wordN {a : Codeword} {b} : den ω a b → den ω a.n b.n := And.left
@[denA] theorem den_wordRows {a : Codeword} {b} : den ω a b → den ω a.rows b.rows := And.right
@[denA] theorem den_domain : den ω domain ⟨[2 ^ 32], 0, false⟩ := den_start
@[denA] theorem den_coinSize {k : Coin} {c} : den ω k c → den ω k.size c := And.left
@[denA] theorem den_coin {k : Coin} {c} (h : den ω k c) : den ω k.entry fun _ => 0 := fun _ _ _ _ _ => by
  unfold Coin.entry; split <;> exact Graded.bare rfl (List.forall_mem_singleton.2 h.2)
@[denA] theorem den_rational {c : ℚ} : den ω (Ex.rational c) 0 := by
  unfold Ex.rational; split_ifs; exacts [den_number, den_mul den_number den_halfPower, den_number]
theorem viewed {r : List Coin} {c} (h : den ω r c) : ∀ k ∈ r, Viewed k.name.2 := by
  induction h with | nil => nofun | cons a _ ih => exact List.forall_mem_cons.2 ⟨a.2, ih⟩
@[denA] theorem den_eqAt {r c} (h : den ω r c) : den ω (eqAt r) fun _ => 0 := fun _ _ _ _ _ =>
  Graded.plain fun _ m => let ⟨_, _, e⟩ := List.mem_mapIdx.1 m; e ▸ .bare rfl (List.forall_mem_singleton.2 (viewed h _ (List.getElem_mem _)))
@[denA] theorem den_productOf {r c} (h : den ω r c) : den ω (productOf r) 0 := Graded.plain (List.forall_mem_map.2 fun k m => den_pow ⟨rfl, viewed h k m⟩)
@[denA] theorem den_secret {k f g} : den ω f g → den ω (Secret.mk k ns f n) ⟨k, ns, g, n⟩ := fun h => ⟨rfl, rfl, h, rfl⟩
@[denA] theorem den_secretStop {a : Secret} {b} : den ω a b → den ω a.stop b.stop := (·.2.2.2)
@[denA] theorem den_secretKey {a : Secret} {b} : den ω a b → den ω a.key b.key := (·.1)
@[denA] theorem den_secretShape {a : Secret} {b} : den ω a b → den ω a.shape b.shape := fun h => Same.iff.2 h.2.1
@[denA] theorem den_secretEntry {a : Secret} {b} : den ω a b → den ω a.entry b.entry := (·.2.2.1)
end

/-- Defaults mean defaults. -/
class Defaults (α : Type) {β : outParam Type} [Sem α β] [Inhabited α] [outParam (Inhabited β)] : Prop where
  den : ∀ ω, den ω (default : α) default
@[denA] theorem den_default {α β} [Sem α β] [Inhabited α] [Inhabited β] [Defaults α] : den ω (default : α) default := Defaults.den ω
instance {α} [Sem α α] [Same α] [Inhabited α] : Defaults α := ⟨fun ω => den_refl ω _⟩
instance : Inhabited ArrV := ⟨[], values zeros⟩
instance : Inhabited LeafV := ⟨[], 0, false⟩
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
instance : Defaults Coin := ⟨fun _ => ⟨rfl, .inl (by decide)⟩⟩
instance : Defaults Secret := ⟨fun _ => ⟨rfl, rfl, Freezes.ok (b := id) fun _ _ _ _ h => h, rfl⟩⟩
end Readable.Advised
