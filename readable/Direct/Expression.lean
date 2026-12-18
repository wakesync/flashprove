-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for indices, expressions, arrays and coins. -/
import Direct.Twin
import Direct.Terms
noncomputable section
namespace Readable.Direct
open KL Finset
variable [Setting] {ω : World}
section
variable {i j : Ix} {m n : ℕ} {a b : Ex} {x y : F} {is js : List Ix} {ms ns : List ℕ}
theorem reads : den ω a x ↔ Reads overP ω a x := Iff.rfl
omit [Setting] in
theorem forall₂_mapIdx {α β γ δ} {R : α → β → Prop} {S : γ → δ → Prop} {l m f g} (h : List.Forall₂ R l m)
    (u : ∀ i a b, R a b → S (f i a) (g i b)) : List.Forall₂ S (l.mapIdx f) (m.mapIdx g) := by
  induction h generalizing f g with
  | nil => exact .nil
  | cons h _ ih => simpa using ⟨u _ _ _ h, ih fun _ => u _⟩
attribute [den] den_num
@[den] theorem den_ixNat : den ω (OfNat.ofNat n : Ix) n := den_num
@[den] theorem den_ixAdd : den ω i m → den ω j n → den ω (i + j) (m + n) := fun h g =>
  ⟨fun v a => (List.mem_append.1 (List.map_append ▸ (a : v ∈ (i.ms ++ j.ms).map _))).elim (h.1 v) (g.1 v), fun x a => (Aff.val_add ..).trans (by rw [h.2 x a, g.2 x a])⟩
@[den] theorem den_ixMul {c : ℕ} : den ω j n → den ω (c * j) (c * n) := fun g =>
  ⟨fun v a => g.1 v (by simpa [HMul.hMul, Aff.scale, Aff.vars] using a), fun x a => (Aff.val_scale ..).trans (by rw [g.2 x a])⟩
@[den] theorem den_number {c : ℤ} : den ω (Ex.number c) (c : F) := reads.2 (.number c)
@[den] theorem den_exNat : den ω (OfNat.ofNat n : Ex) (n : F) := Int.cast_natCast (R := F) n ▸ den_number
@[den] theorem den_zero : den ω (0 : Ex) (0 : F) := reads.2 .zero
@[den] theorem den_one : den ω (1 : Ex) (1 : F) := reads.2 .one
@[den] theorem den_add : den ω a x → den ω b y → den ω (a + b) (x + y) := Reads.add
@[den] theorem den_mul : den ω a x → den ω b y → den ω (a * b) (x * y) := Reads.mul
@[den] theorem den_neg : den ω a x → den ω (-a) (-x) := Reads.neg
@[den] theorem den_sub : den ω a x → den ω b y → den ω (a - b) (x - y) := Reads.sub
@[den] theorem den_upTo {f g} : den ω f g → den ω (Ex.upTo n f) ((range n).sum g) := fun h => reads.2 (.upTo fun _ a _ _ _ => h _ a _ _)
@[den] theorem den_overAll {f g} : den ω f g → den ω (Ex.overAll ns f) (overAll ns g) := fun h => reads.2 (.overAll h)
@[den] theorem den_total {as xs} : den ω as xs → den ω (total as) xs.sum := fun h => reads.2 (.total h)
@[den] theorem den_product {as xs} : den ω as xs → den ω (product as) xs.prod := fun h => reads.2 (.product h)
@[den] theorem den_same : den ω i m → den ω j n → den ω (Readable.same i j) (if m = n then 1 else 0) := fun h g => reads.2 (.same h g)
@[den] theorem den_sameAll : den ω is ms → den ω js ns → den ω (sameAll is js) (V.sameAll ms ns) := fun h g => by
  convert reads.2 (.sameAll h g); simp [V.sameAll]
@[den] theorem den_onFirst {f : Ix → List Ix → Ex} {g} : den ω f g → den ω (onFirst f) (onFirst g) := fun h _ a _ _ b => by
  cases b; exacts [den_zero, h _ a _ _ ‹_› _ le_rfl _ _ ‹_›]
@[den] theorem den_onNone : den ω a x → den ω (onNone a : List Ix → Ex) (onNone x) := fun h _ a _ _ b => by
  cases b; exacts [Sem.mono a h, den_zero]
@[den] theorem den_funAdd {α β} [Sem α β] {f f' : α → Ex} {g g'} : den ω f g → den ω f' g' → den ω (f + f') (g + g') := fun h g _ a _ _ b => den_add (h _ a _ _ b) (g _ a _ _ b)
@[den] theorem den_funZero {α β} [Sem α β] : den ω (0 : α → Ex) (0 : β → F) := fun _ _ _ _ _ => den_zero
@[den] theorem den_funOne {α β} [Sem α β] : den ω (1 : α → Ex) (1 : β → F) := fun _ _ _ _ _ => den_one
@[den] theorem den_arr {f g} : den ω f g → den ω (Arr.mk ns f) ⟨ns, g⟩ := fun h => ⟨rfl, h⟩
@[den] theorem den_arrShape {a : Arr} {b} : den ω a b → den ω a.shape b.shape := fun h => Same.iff.2 h.1
@[den] theorem den_arrEntry {a : Arr} {b} : den ω a b → den ω a.entry b.entry := (·.2)
@[den] theorem den_leafShape {a : Leaf} {b} : den ω a b → den ω a.shape b.shape := fun h => Same.iff.2 h.1
theorem leaf_reads {a : Leaf} {b : LeafV} (h : den ω a b) : (∀ f : Factor, f.1.ids = [a.id] → f.1.names = [] → overP.H ω.seen f) ∧
    ∀ z, ω.has z → overP.T z.τ a.id = b.entry :=
  have small := h.2.1.1
  ⟨fun _ u v => .inr (.inr ⟨u ▸ List.forall_mem_singleton.2 (.inl ⟨small, h.2.1.2.1⟩), v ▸ nofun⟩), fun z m => (if_pos small).trans (h.2.2 z m)⟩
@[den] theorem den_leaf {a : Leaf} {b} : den ω a b → den ω (Ex.factor (.leaf a.id)) b.entry := fun h _ l _ _ g =>
  have h := leaf_reads (Sem.mono l h); reads.2 (.factor (h.1 _ rfl rfl) g fun z m => congrFun (h.2 z m) _)
@[den] theorem den_power {a : Leaf} {b} : den ω a b → den ω i n → den ω js ns → den ω (a.power i js) (b ns ^ n) := fun h g u =>
  reads.2 (.factor ((leaf_reads h).1 _ rfl rfl) (.cons g u) fun z m => by simp [(leaf_reads h).2 z m])
/-- An array that is shown from the start. -/
theorem den_start {id} (h : id ∈ Setting.shown) (small : id < 2 ^ 34) : den ω (Leaf.mk id ns) ⟨⟨ns, Setting.start id⟩, none⟩ :=
  ⟨rfl, ⟨.inl small, ω.first (.leaf id) h, nofun⟩, fun x a => (ω.base x a).1 id h⟩
theorem den_startWord {id rows} (h : (id, n, rows) ∈ Setting.words) :
    den ω (Codeword.mk id n rows (id = indexWord)) ⟨⟨id, n, rows, id = indexWord⟩, Setting.start id⟩ :=
  ⟨⟨rfl, decide_eq_true⟩, fun _ => ⟨ω.first (.word id n rows) h, fun x a => (ω.base x a).2 _ h⟩⟩
@[den] theorem den_reshaped {a : Leaf} {b} : den ω a b → den ω (Leaf.mk a.id ns) { b with shape := ns } := fun h => ⟨rfl, h.2⟩
@[den] theorem den_wordN {a : Codeword} {b} : den ω a b → den ω a.n b.n := fun h => congrArg _ h.1.1
@[den] theorem den_wordRows {a : Codeword} {b} : den ω a b → den ω a.rows b.rows := fun h => congrArg _ h.1.1
def domainV : LeafV := ⟨⟨[2 ^ 32], domLeaf Setting.ground⟩, none⟩
@[den] theorem den_domain : den ω domain domainV := by have := den_start (ω := ω) (ns := [2 ^ 32]) Setting.dom.1 (by decide); rwa [Setting.dom.2] at this
@[den] theorem den_coinSize {k : Coin} {c} : den ω k c → den ω k.size c.size := (·.1)
theorem coin_reads {k : Coin} {c : CoinV} (h : den ω k c) : (∀ f : Factor, f.1.ids = [] → f.1.names = [k.name] → overP.H ω.seen f) ∧
    ∀ z, ω.has z → overP.C z.τ z.ρ k.name = c.val :=
  ⟨fun _ u v => .inr (.inr ⟨u ▸ nofun, v ▸ List.forall_mem_singleton.2 (h.2.imp (·.2.1) fun g => ⟨_, g.2.1⟩)⟩),
    fun z m => h.2.elim (fun g => (if_pos g.2.1).trans g.2.2.symm) fun g => (if_neg g.1).trans (g.2.2 z m).2⟩
@[den] theorem den_pow {k : Coin} {c} : den ω k c → den ω (k.pow n) (c.val 0 ^ n) := fun h =>
  reads.2 (.factor ((coin_reads h).1 _ rfl rfl) .nil fun z m => by simp [(coin_reads h).2 z m])
@[den] theorem den_pow' {k : Coin} {c} : den ω k c → den ω (k.pow 1) (c.val 0) := fun h => pow_one (c.val 0) ▸ den_pow h
@[den] theorem den_coin {k : Coin} {c} : den ω k c → den ω k.entry c.entry := fun h _ l i n g => by
  have h := Sem.mono l h
  have v := Reads.factor (h := .vec k.name) ((coin_reads h).1 _ rfl rfl) (.cons g .nil) fun z m => congrFun ((coin_reads h).2 z m) n
  refine fun j m => ⟨?_, fun z u => ?_⟩ <;> unfold Coin.entry <;> split
  · exact (den_pow' h j m).1
  · exact (v j m).1
  · rw [(den_pow' h j m).2 z u, CoinV.entry, ← h.1, ← g.2 z u]
    rcases ‹_ ∨ _› with e | rfl; exacts [by rw [if_pos e], by split <;> rfl]
  · rw [CoinV.entry, ← h.1, if_neg (by tauto)]
    exact (v j m).2 z u
/-- The words, as masks read them. -/
def wordsV : Values := if classed then Setting.start wordsNumber else 0
theorem den_mask {is l} : den ω is l → den ω (Ex.factor (.leaf (2 ^ 40 + 7)) is) (wordsV l) := fun g =>
  reads.2 (.factor (.inr (.inl ⟨_, by omega, by omega, rfl⟩)) g fun z m => by
    simp only [Head.val, overP, wordsV]; rw [if_neg (fun h => by have := h.range; omega), if_pos (by decide)]
    split; exacts [by rw [(ω.base z m).1 _ (Setting.worded (by simpa [classed] using ‹classed = true›))], rfl])
theorem den_half : den ω (halfPower (num n)) (2⁻¹ ^ n) := reads.2 (.factor (.inl ⟨_, rfl⟩) (.cons den_num .nil) fun z m => by simp [overP, Itself, Advised, isAdvised, ints])
def eqAtV (r : List CoinV) (i : ℕ) : F := (r.mapIdx fun b k => if i / 2 ^ b % 2 = 1 then k.val 0 else 1 - k.val 0).prod
@[den] theorem den_eqAt {r c} : den ω r c → den ω i n → den ω (eqAt r i) (eqAtV c n) := fun h g => den_product <|
  forall₂_mapIdx h fun _ _ _ u => reads.2 (.factor ((coin_reads u).1 _ rfl rfl) (.cons g .nil) fun z m => by simp [(coin_reads u).2 z m])
@[den] theorem den_secret {k f g} : den ω f g → den ω (Secret.mk k ns f n) ⟨k, ns, g, n⟩ := fun h => ⟨rfl, rfl, h, rfl⟩
@[den] theorem den_secretStop {a : Secret} {b} : den ω a b → den ω a.stop b.stop := (·.2.2.2)
@[den] theorem den_secretKey {a : Secret} {b} : den ω a b → den ω a.key b.key := (·.1)
@[den] theorem den_secretShape {a : Secret} {b} : den ω a b → den ω a.shape b.shape := fun h => Same.iff.2 h.2.1
@[den] theorem den_secretEntry {a : Secret} {b} : den ω a b → den ω a.entry b.entry := (·.2.2.1)
end

/-- Defaults mean defaults. -/
class Defaults (α : Type) {β : outParam Type} [Sem α β] [Inhabited α] [outParam (Inhabited β)] : Prop where
  den : ∀ ω, den ω (default : α) default
@[den] theorem den_default {α β} [Sem α β] [Inhabited α] [Inhabited β] [Defaults α] : den ω (default : α) default := Defaults.den ω
instance {α} [Sem α α] [Same α] [Inhabited α] : Defaults α := ⟨fun ω => den_refl ω _⟩
instance : Inhabited F := ⟨0⟩
instance : Inhabited ArrV := ⟨[], fun _ => 0⟩
instance : Inhabited LeafV := ⟨⟨[], domLeaf Setting.ground⟩, none⟩
instance : Inhabited WordV := ⟨default, 0⟩
instance : Inhabited TagV := ⟨none, 0⟩
instance : Inhabited CoinV := ⟨0, 0, fun _ => 2⁻¹⟩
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
instance : Defaults Leaf := ⟨fun _ => den_reshaped den_domain⟩
instance : Defaults Codeword := ⟨fun _ => ⟨⟨rfl, nofun⟩, nofun⟩⟩
instance : Defaults Tag := ⟨fun _ => ⟨rfl, nofun⟩⟩
instance : Defaults Coin := ⟨fun _ => ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩⟩
instance : Defaults Secret := ⟨fun _ => ⟨rfl, rfl, fun _ _ _ _ h => h, rfl⟩⟩
end Readable.Direct
