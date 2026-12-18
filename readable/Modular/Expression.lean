-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for indices, expressions, arrays and coins. -/
import Modular.Twin
import Direct.Terms
noncomputable section
namespace Readable.Direct.Mod
open KL Finset
variable [Setting] {ω : World}
section
variable {i j : Ix} {m n : ℕ} {a b : Ex} {x y : F} {is js : List Ix} {ms ns : List ℕ}
theorem reads : den ω a x ↔ Reads (overZ F late) ω a x := Iff.rfl
end
inheritM KL.num
section
variable {i j : Ix} {m n : ℕ} {a b : Ex} {x y : F} {is js : List Ix} {ms ns : List ℕ}
@[denM] theorem den_ixNat : den ω (OfNat.ofNat n : Ix) n := den_num
@[denM] theorem den_ixAdd : den ω i m → den ω j n → den ω (i + j) (m + n) := Direct.den_ixAdd
@[denM] theorem den_ixMul {c : ℕ} : den ω j n → den ω (c * j) (c * n) := Direct.den_ixMul
@[denM] theorem den_number {c : ℤ} : den ω (Ex.number c) (c : F) := reads.2 (.number c)
@[denM] theorem den_exNat : den ω (OfNat.ofNat n : Ex) (n : F) := Int.cast_natCast (R := F) n ▸ den_number
@[denM] theorem den_zero : den ω (0 : Ex) (0 : F) := reads.2 .zero
@[denM] theorem den_one : den ω (1 : Ex) (1 : F) := reads.2 .one
@[denM] theorem den_add : den ω a x → den ω b y → den ω (a + b) (x + y) := Reads.add
@[denM] theorem den_mul : den ω a x → den ω b y → den ω (a * b) (x * y) := Reads.mul
@[denM] theorem den_neg : den ω a x → den ω (-a) (-x) := Reads.neg
@[denM] theorem den_sub : den ω a x → den ω b y → den ω (a - b) (x - y) := Reads.sub
@[denM] theorem den_upTo {f g} : den ω f g → den ω (Ex.upTo n f) ((range n).sum g) := fun h => reads.2 (.upTo fun _ a _ _ _ => h _ a _ _)
@[denM] theorem den_overAll {f g} : den ω f g → den ω (Ex.overAll ns f) (overAll ns g) := fun h => reads.2 (.overAll h)
@[denM] theorem den_total {as xs} : den ω as xs → den ω (total as) xs.sum := fun h => reads.2 (.total h)
@[denM] theorem den_product {as xs} : den ω as xs → den ω (product as) xs.prod := fun h => reads.2 (.product h)
@[denM] theorem den_same : den ω i m → den ω j n → den ω (Readable.same i j) (if m = n then 1 else 0) := fun h g => reads.2 (.same h g)
@[denM] theorem den_sameAll : den ω is ms → den ω js ns → den ω (sameAll is js) (V.sameAll ms ns) := fun h g => by
  convert reads.2 (.sameAll h g); simp [V.sameAll]
@[denM] theorem den_onFirst {f : Ix → List Ix → Ex} {g} : den ω f g → den ω (onFirst f) (onFirst g) := fun h _ a _ _ b => by
  cases b; exacts [den_zero, h _ a _ _ ‹_› _ le_rfl _ _ ‹_›]
@[denM] theorem den_onNone : den ω a x → den ω (onNone a : List Ix → Ex) (onNone x) := fun h _ a _ _ b => by
  cases b; exacts [Sem.mono a h, den_zero]
@[denM] theorem den_funAdd {α β} [Sem α β] {f f' : α → Ex} {g g'} : den ω f g → den ω f' g' → den ω (f + f') (g + g') := fun h g _ a _ _ b => den_add (h _ a _ _ b) (g _ a _ _ b)
@[denM] theorem den_funZero {α β} [Sem α β] : den ω (0 : α → Ex) (0 : β → F) := fun _ _ _ _ _ => den_zero
@[denM] theorem den_funOne {α β} [Sem α β] : den ω (1 : α → Ex) (1 : β → F) := fun _ _ _ _ _ => den_one
@[denM] theorem den_arr {f g} : den ω f g → den ω (Arr.mk ns f) ⟨ns, g⟩ := fun h => ⟨rfl, h⟩
@[denM] theorem den_arrShape {a : Arr} {b} : den ω a b → den ω a.shape b.shape := fun h => Same.iff.2 h.1
@[denM] theorem den_arrEntry {a : Arr} {b} : den ω a b → den ω a.entry b.entry := (·.2)
@[denM] theorem den_leafShape {a : Leaf} {b} : den ω a b → den ω a.shape b.shape := fun h => Same.iff.2 h.1.1
theorem leaf_reads {a : Leaf} {b : LeafV} (h : den ω a b) : (∀ f : KL.Factor, f.1.ids = [a.id] → f.1.names = [] → (overZ F late).H ω.seen f) ∧
    ∀ z, ω.has z → (overZ F late).T z.τ a.id = b.entry :=
  have small := whole_itself h.1.2.1.1
  ⟨fun _ u v => ⟨.inr ⟨(Direct.leaf_reads h.1).1 _ u v, v ▸ nofun⟩, .inr ⟨u ▸ List.forall_mem_singleton.2 small.2, by simpa [u, v, small, under] using h.1.2.1.2.1⟩⟩,
    fun z m => (if_neg small.2).trans (by rw [small.1, h.2, funext (RulesKit.ints_int _ _), h.1.2.2 z m]; rfl)⟩
@[denM] theorem den_leaf {a : Leaf} {b} : den ω a b → den ω (Ex.factor (.leaf a.id)) b.entry := fun h _ l _ _ g =>
  have h := leaf_reads (Sem.mono l h); reads.2 (.factor (h.1 _ rfl rfl) g fun z m => congrFun (h.2 z m) _)
@[denM] theorem den_power {a : Leaf} {b} : den ω a b → den ω i n → den ω js ns → den ω (a.power i js) (b ns ^ n) := fun h g u =>
  reads.2 (.factor ((leaf_reads h).1 _ rfl rfl) (.cons g u) fun z m => by simp [(leaf_reads h).2 z m])
@[denM] theorem den_reshaped {a : Leaf} {b} : den ω a b → den ω (Leaf.mk a.id ns) { b with shape := ns } := fun h => ⟨⟨rfl, h.1.2⟩, by rw [h.2]; rfl⟩
@[denM] theorem den_coinSize {k : Coin} {c} : den ω k c → den ω k.size c.size := (·.1)
theorem coin_reads {k : Coin} {c : CoinV} (h : den ω k c) : (∀ f : KL.Factor, f.1.ids = [] → f.1.names = [k.name] → (overZ F late).H ω.seen f) ∧
    ∀ z, ω.has z → (overZ F late).C z.τ z.ρ k.name = c.val :=
  ⟨fun _ u v => h.2.elim (fun g => ⟨.inr ⟨.inr (.inr ⟨u ▸ nofun, v ▸ List.forall_mem_singleton.2 (.inl g.2.1)⟩), by simp [v, g]⟩,
      .inr (by simp [u, v, g, under, noCoin])⟩) fun g => ⟨.inl g.1, .inr (by simp +contextual [u, v, under, g.2.1])⟩,
    fun z m => h.2.elim (fun g => by rw [g.2.1, g.2.2]; rfl) (·.2.2 z m)⟩
@[denM] theorem den_pow {k : Coin} {c} : den ω k c → den ω (k.pow n) (c.val 0 ^ n) := fun h =>
  reads.2 (.factor ((coin_reads h).1 _ rfl rfl) .nil fun z m => by simp [(coin_reads h).2 z m])
@[denM] theorem den_pow' {k : Coin} {c} : den ω k c → den ω (k.pow 1) (c.val 0) := fun h => pow_one (c.val 0) ▸ den_pow h
@[denM] theorem den_coin {k : Coin} {c} : den ω k c → den ω k.entry c.entry := fun h _ l i n g => by
  have h := Sem.mono l h
  have v := Reads.factor (h := .vec k.name) ((coin_reads h).1 _ rfl rfl) (.cons g .nil) fun z m => congrFun ((coin_reads h).2 z m) n
  refine fun j m => ⟨?_, fun z u => ?_⟩ <;> unfold Coin.entry <;> split
  · exact (den_pow' h j m).1
  · exact (v j m).1
  · rw [(den_pow' h j m).2 z u, CoinV.entry, ← h.1, ← g.2 z u]
    rcases ‹_ ∨ _› with e | rfl; exacts [by rw [if_pos e], by split <;> rfl]
  · rw [CoinV.entry, ← h.1, if_neg (by tauto)]
    exact (v j m).2 z u
theorem den_half : den ω (halfPower (num n)) (oneHalf ^ n) :=
  reads.2 (.factor ⟨.inr ⟨.inl ⟨_, rfl⟩, nofun⟩, .inr (by simp [Head.ids, Head.names, under, whole])⟩ (.cons den_num .nil) fun z m => by simp [overZ, whole, isMask]; rfl)
@[denM] theorem den_rational {c : ℚ} : den ω (Ex.rational c) (c : F) := by
  unfold Ex.rational; rw [Halved.cast_eq]
  split_ifs with h g g
  · simpa [h, show Nat.log2 1 = 0 from rfl] using den_number
  exacts [(g ⟨0, h⟩).elim, den_mul den_number den_half, den_number]
def eqAtV (r : List CoinV) (i : ℕ) : F := (r.mapIdx fun b k => if i / 2 ^ b % 2 = 1 then k.val 0 else 1 - k.val 0).prod
@[denM] theorem den_eqAt {r c} : den ω r c → den ω i n → den ω (eqAt r i) (eqAtV c n) := fun h g => den_product <|
  forall₂_mapIdx h fun _ _ _ u => reads.2 (.factor ((coin_reads u).1 _ rfl rfl) (.cons g .nil) fun z m => by simp [(coin_reads u).2 z m])
@[denM] theorem den_secret {k f g} : den ω f g → den ω (Secret.mk k ns f n) ⟨k, ns, g, n⟩ := fun h => ⟨rfl, rfl, h, rfl⟩
@[denM] theorem den_secretStop {a : Secret} {b} : den ω a b → den ω a.stop b.stop := (·.2.2.2)
@[denM] theorem den_secretKey {a : Secret} {b} : den ω a b → den ω a.key b.key := (·.1)
@[denM] theorem den_secretShape {a : Secret} {b} : den ω a b → den ω a.shape b.shape := fun h => Same.iff.2 h.2.1
@[denM] theorem den_secretEntry {a : Secret} {b} : den ω a b → den ω a.entry b.entry := (·.2.2.1)
end

/-- Defaults mean defaults. -/
class Defaults (α : Type) {β : outParam Type} [Sem α β] [Inhabited α] [outParam (Inhabited β)] : Prop where
  den : ∀ ω, den ω (default : α) default
@[denM] theorem den_default {α β} [Sem α β] [Inhabited α] [Inhabited β] [Defaults α] : den ω (default : α) default := Defaults.den ω
instance {α} [Sem α α] [Same α] [Inhabited α] : Defaults α := ⟨fun ω => den_refl ω _⟩
instance : Inhabited ArrV := ⟨[], fun _ => 0⟩
instance : Inhabited LeafV := ⟨.of default⟩
instance : Inhabited TagV := ⟨none, 0⟩
instance : Inhabited CoinV := ⟨0, 0, fun _ => oneHalf⟩
instance : Inhabited SecretV := ⟨0, [], id, 0⟩
instance : Defaults Ix := ⟨fun _ => den_num⟩
instance : Defaults Ex := ⟨fun _ => den_zero⟩
instance {α β α' β'} [Sem α β] [Sem α' β'] [Inhabited α'] [Inhabited β'] [Defaults α'] : Defaults (α → α') := ⟨fun _ _ _ _ _ _ => den_default⟩
instance {α β α' β'} [Sem α β] [Sem α' β'] [Inhabited α] [Inhabited β] [Defaults α] [Inhabited α'] [Inhabited β'] [Defaults α'] :
    Defaults (α × α') := ⟨fun _ => ⟨den_default, den_default⟩⟩
instance {α β} [Sem α β] : Defaults (List α) := ⟨fun _ => .nil⟩
instance {α β} [Sem α β] : Defaults (Array α) := ⟨fun _ => .nil⟩
instance {α β} [Sem α β] : Defaults (Option α) := ⟨fun _ => .none⟩
instance : Defaults Arr := ⟨fun _ => ⟨rfl, fun _ _ _ _ _ => den_zero⟩⟩
instance : Defaults Leaf := ⟨fun _ => den_of Direct.den_default⟩
instance : Defaults Tag := ⟨fun _ => ⟨rfl, nofun⟩⟩
instance : Defaults Coin := ⟨fun _ => ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩⟩
instance : Defaults Secret := ⟨fun _ => ⟨rfl, rfl, fun _ _ _ _ h => h, rfl⟩⟩
end Readable.Direct.Mod
