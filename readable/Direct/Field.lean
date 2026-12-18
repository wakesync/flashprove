-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules for expressions, arrays and coins in E. -/
import Direct.Transcript
import Protocol.BinaryField
import KL.BinOpen
noncomputable section
namespace Readable.Direct
open KL Finset
abbrev ValuesE := List ℕ → E
section
variable [Setting]
/-- Neither a mask nor advised. -/
def Viewed (i : ℕ) : Prop := i < 2 ^ 39 ∨ 2 ^ 44 ≤ i ∧ i % 8 ≠ 7
def overE : Reading E where
  T := Bin.view
  C τ _ := coinsAt (Bin.view τ)
  H seen f := (∀ i ∈ f.1.ids, Viewed i ∧ seen (.leaf (i / 8))) ∧ ∀ k ∈ f.1.names, seen (.leaf (k.2 / 8))
  mono h := .imp (fun g i m => (g i m).imp_right (h _ nofun)) fun g k m => h _ nofun (g k m)
  tie := ⟨nofun, nofun⟩
instance : Sem ExE E := ⟨Reads overE, Reads.mono⟩
instance : Sem LeafE ValuesE := ⟨fun ω a b => (Viewed a.id ∧ ω.seen (.leaf (a.id / 8))) ∧ ∀ x, ω.has x → Bin.view x.τ a.id = b,
  fun h g => ⟨g.1.imp_right (h.2.2.1 _), fun x m => g.2 x (h.2.1 x m)⟩⟩
instance : Sem CoinE E := ⟨fun ω a b => ω.seen (.leaf (a.name.2 / 8)) ∧ ∀ x, ω.has x → Bin.view x.τ a.name.2 [0] = b,
  fun h g => ⟨h.2.2.1 _ g.1, fun x m => g.2 x (h.2.1 x m)⟩⟩
end
twin_structure ArrE
variable [Setting] {ω : World}
def parities (a : Values) : ValuesE := fun l => (a l).valMinAbs
def wordsOf (a : Values) : ValuesE := fun l => Bin.word (a l).val
def columnsOf (a : Values) : ValuesE := fun l => ∑ k ∈ range 128, (a (k :: l)).valMinAbs * (Bin.y ^ (k / 64) * Bin.x ^ (k % 64))
section
variable {i j : Ix} {m n : ℕ} {a b : ExE} {x y : E} {name : String}
@[den] theorem denE_zero : den ω (0 : ExE) (0 : E) := Reads.zero
@[den] theorem denE_add : den ω a x → den ω b y → den ω (a + b) (x + y) := Reads.add
@[den] theorem denE_mul : den ω a x → den ω b y → den ω (a * b) (x * y) := Reads.mul
@[den] theorem denE_neg : den ω a x → den ω (-a) (-x) := Reads.neg
@[den] theorem denE_sub : den ω a x → den ω b y → den ω (a - b) (x - y) := Reads.sub
@[den] theorem denE_upTo {f g} : den ω f g → den ω (ExE.upTo n f) ((range n).sum g) := fun h => Reads.upTo fun _ a _ _ _ => h _ a _ _
@[den] theorem denE_total {as xs} : den ω as xs → den ω (totalE as) xs.sum := Reads.total
@[den] theorem denE_product {as xs} : den ω as xs → den ω (productE as) xs.prod := Reads.product
@[den] theorem denE_same : den ω i m → den ω j n → den ω (sameE i j) (if m = n then 1 else 0) := Reads.same
@[den] theorem denE_onFirst {f : Ix → List Ix → ExE} {g} : den ω f g → den ω (onFirst f) (onFirst g) := fun h _ a _ _ b => by
  cases b; exacts [denE_zero, h _ a _ _ ‹_› _ le_rfl _ _ ‹_›]
@[den] theorem denE_onNone : den ω a x → den ω (onNone a : List Ix → ExE) (onNone x) := fun h _ a _ _ b => by
  cases b; exacts [Sem.mono a h, denE_zero]
@[den] theorem denE_leaf {a : LeafE} {b} : den ω a b → den ω a.entry b := fun h _ l _ _ g =>
  Reads.factor ⟨List.forall_mem_singleton.2 (Sem.mono l h).1, nofun⟩ g fun z m => congrFun (h.2 z (l.2.1 z m)) _
@[den] theorem denE_power {a : LeafE} {b} : den ω a b → den ω i n → den ω (a.power i) (b [] ^ n) := fun h g =>
  Reads.factor ⟨List.forall_mem_singleton.2 h.1, nofun⟩ (.cons g .nil) fun z m => by simp [overE, h.2 z m]
theorem den_view {a : Leaf} {b} (k : Fin 7) (h : den ω a b) : den ω (⟨8 * a.id + k⟩ : LeafE) (Bin.view (fun _ => b.entry) k) :=
  ⟨by have := h.2.1.1.range; have := k.2; exact ⟨by simp only [Viewed] at *; omega, (show (8 * a.id + k) / 8 = a.id by omega).symm ▸ h.2.1.2.1⟩, fun z m => by
    have := k.2; unfold Bin.view; rw [show (8 * a.id + k) / 8 = a.id by omega, Nat.mul_add_mod, h.2.2 z m]⟩
@[den] theorem den_asParities {a : Leaf} {b} : den ω a b → den ω a.asParities (parities b) := den_view 0
@[den] theorem den_asWords {a : Leaf} {b} : den ω a b → den ω a.asWords (wordsOf b) := den_view 1
@[den] theorem den_asElements {a : Leaf} {b} : den ω a b → den ω a.asElements (Bin.ext b.entry) := den_view 2
@[den] theorem den_asColumns {a : Leaf} {b} : den ω a b → den ω a.asColumns (columnsOf b) := den_view 3
@[den] theorem den_leafBasis {a : Leaf} {b} : den ω a b → den ω i m → den ω j n → den ω (a.basisAt i j) (Bin.basis m (Bin.ext b.entry [n])) := fun h g u =>
  denE_leaf (den_view 4 h) _ le_rfl _ [m, n] (.cons g (.cons u .nil))
@[den] theorem den_basisAt : den ω i m → den ω j n → den ω (basisAt i j) (Bin.basis m (Bin.point n)) := fun g u =>
  denE_leaf (a := ⟨7⟩) (b := fun l => Bin.basis (l.headD 0) (Bin.point (l.getD 1 0))) ⟨⟨.inl (by decide), ω.first (.leaf 0) Setting.dom.1⟩, fun _ _ => funext fun _ => by simp only [Bin.view]⟩
    _ le_rfl _ [m, n] (.cons g (.cons u .nil))
@[den] theorem den_yPower : den ω i n → den ω (yPower i) (Bin.y ^ n) := denE_power (a := ⟨6⟩) (b := fun _ => Bin.y) ⟨⟨.inl (by decide), ω.first (.leaf 0) Setting.dom.1⟩, fun _ _ => rfl⟩
@[den] theorem denE_pow {k : CoinE} : den ω k x → den ω (k.pow n) (x ^ n) := fun h => Reads.factor ⟨nofun, List.forall_mem_singleton.2 h.1⟩ .nil fun z m => congrArg (· ^ n) (h.2 z m)
@[den] theorem denE_pow' {k : CoinE} : den ω k x → den ω (k.pow 1) x := fun h => pow_one x ▸ denE_pow h
omit [Setting] in
theorem weight_eq : ∀ (c : List E) (s : ℕ), (c.mapIdx fun b k => if n / 2 ^ (b + s) % 2 = 1 then k else 1 - k).prod = RulesKit.weight c (n / 2 ^ s)
  | [], _ => rfl
  | k :: c, s => by
    rw [RulesKit.weight, Nat.div_div_eq_div_mul, ← pow_succ, ← weight_eq c (s + 1)]; simp [add_assoc, add_comm 1]
@[den] theorem den_eqAtE {r c} : den ω r c → den ω i n → den ω (eqAtE r i) (RulesKit.weight c n) := fun h g => by
  rw [← n.div_one, ← pow_zero 2, ← weight_eq]
  exact Reads.product (forall₂_mapIdx (R := fun (k : Coin) c => den ω (CoinE.mk k.name) c) (List.forall₂_map_left_iff.2 h) fun _ _ _ u => .factor ⟨nofun, List.forall_mem_singleton.2 u.1⟩ (.cons g .nil) fun z m => by simp [overE, coinsAt, u.2 z m])
@[den] theorem den_productOfE {r c} : den ω r c → den ω (productOfE r) c.prod := fun h => 
  denE_product (List.forall₂_map_left_iff.2 (h.imp fun _ _ => denE_pow'))
@[den] theorem den_firstE {k : Coin} {a b} : den ω a b → den ω (k.firstE a) (Bin.ext b.entry [0]) := fun h =>
  ⟨(den_asElements h).1.2, fun z m => congrFun ((den_asElements h).2 z m) _⟩
@[den] theorem den_entryE {k : Coin} {a b} : den ω a b → den ω (k.entryE a) (Bin.ext b.entry [·]) := fun h _ l i n g => by
  have h := Sem.mono l h
  have v := Reads.factor (I := overE) (h := .vec (k.firstE a).name) ⟨nofun, List.forall_mem_singleton.2 (den_firstE h).1⟩ (.cons g .nil)
    fun z m => congrFun ((den_asElements h).2 z m) [n]
  unfold Coin.entryE Coin.entry; split; swap; exact v
  obtain rfl : i = 0 := ‹_ ∨ _›.resolve_left zero_ne_one
  exact fun j m => (denE_pow' (den_firstE h) j m).imp_right fun e z u => g.2 z u ▸ e z u
/-- The words of an array of elements. -/
def stored (a : ArrE.V) : LeafV := ⟨⟨a.shape ++ [2], Bin.store (tops a.shape ++ [extTop]) (clip (tops a.shape) a.entry)⟩, none⟩
omit [Setting] in
theorem ext_stored (a : ArrE.V) (l) : Bin.ext (stored a).entry l = clip (tops a.shape) a.entry l := by
  by_cases h : In l (tops a.shape)
  · exact ext_store h _
  · rw [clip, if_neg h]
    refine sum_eq_zero fun k _ => ?_
    simp only [stored, Bin.store]; rw [clip, if_neg fun g => h (by
      have := List.forall₂_take_append _ _ _ g; rwa [List.take_left' (by simpa using g.length_eq)] at this)]
    exact mul_zero _
@[den] theorem den_defineWords {a b} : den ω a b → den ω (defineWords name a) (pure (stored b)) := fun h => by
  intro ω le s st _ s' k last result m run go
  have h := Sem.mono le h; have shape : a.shape = b.shape := den_eq h.1
  obtain ⟨p, apart, q, r⟩ := body_reads (a := ⟨a.shape, a.entry⟩) m.level h.2.1
  rw [show (Arr.mk a.shape a.entry).shape = b.shape from shape] at p r
  generalize hx : Arr.mk a.shape a.entry = x at p apart q r
  have each i (e : i ∈ ids x.body.2) : Viewed i ∧ ω.seen (.leaf (i / 8)) := let ⟨t, u, f, v, w⟩ := mem_ids.1 e; ((q t u).1 f v).1 i w
  have same : unmasked classed x.body.2 = x.body.2 := unmasked_same fun i e => by have := (each i e).1; unfold Viewed at this; omega
  have val z (u : ω.has z) : (Ghost.sum x.body.1 x.body.2).val z.τ = (stored b).entry :=
    congrArg₂ Bin.store (by rw [Ghost.shape, p]) (r z u)
  ran [defineWords, hx] at run; obtain ⟨rfl, rfl⟩ := run
  obtain ⟨id, e, u⟩ | u := remembered (a := x) (field := 1) (name := name) (step := fun id vs ts => .ghost id (.sum vs ts)) m.plain.2.2.2.2 (by simp) <;> rw [u] at go <;> simp only [same] at *
  · have := m.binary _ _ _ e
    exact go _ le_rfl _ _ ⟨congrArg (· ++ [2]) shape, ⟨this.1, this.2.1, nofun⟩, fun z t => (this.2.2 z t).trans (val z t)⟩ m
  · have n := (m.quiet (.ghost s.script.computed (.sum x.body.1 x.body.2)) (names := s.names.push (s.script.computed, name)) rfl).shows
      (id := s.script.computed) (v := (stored b).entry) (sealed := false) (by simp)
    refine .ghost (fun _ i e => ?_) (by simp [Fact.told, Ghost.plain, apart]) (fun _ => val)
      (Plays.of (go _ (ω.le_and ..) _ _ (shape ▸ den_shown (computed_itself _)) { n with defined vs ts id e := ?_, binary vs ts id e := ?_, late q vs ts id l e := ?_ }))
    · obtain ⟨j, d, rfl⟩ := List.mem_map.1 e
      refine (List.mem_append.1 (List.mem_of_mem_filter d)).elim (each j · |>.2) fun e => ?_
      obtain ⟨c, y, rfl⟩ := List.mem_map.1 e; obtain ⟨t, u, e⟩ := List.mem_flatMap.1 y; obtain ⟨f, v, w⟩ := List.mem_flatMap.1 e
      exact ((q t u).1 f v).2 c w
    all_goals rw [Std.HashMap.getElem?_insert] at e; split at e
    pick_goal 3; · cases e; cases beq_iff_eq.1 ‹_›; exact ⟨computed_itself s.script, .inr (.head _), fun z t => t.2.trans (val z t.1).symm⟩
    exacts [by simp at *, n.defined _ _ _ e, n.binary _ _ _ e, by simp at *; omega, n.late _ _ _ _ l e]
@[den] theorem den_defineE {a b} : den ω a b → den ω (defineE name a) (pure (clip (tops b.shape) b.entry)) := fun h => by
  have : Bin.ext (stored b).entry = clip (tops b.shape) b.entry := funext fun l => ext_stored b l
  exact this ▸ den_bind (den_defineWords h) fun _ _ _ _ d => den_pure (den_asElements d)
@[den] theorem den_bitsOf {a b} : den ω a b → den ω (bitsOf name a) (pure ⟨⟨64 :: b.shape, binaryF b.entry (tops b.shape) 64⟩, none⟩) := fun h => by
  intro ω le s st _ s' k last result m run go
  have h := Sem.mono le h
  ran [bitsOf, h.1] at run; obtain ⟨rfl, rfl⟩ := run
  exact .ghost (g := .bits a.id (tops b.shape)) (fun _ => List.forall_mem_singleton.2 h.2.1.2.1) rfl (fun _ z u => congrArg (binaryF · _ 64) (h.2.2 z u))
    (Plays.of (go _ (ω.le_and ..) _ _ (den_shown (computed_itself _)) ((m.quiet _ rfl).shows (by simp))))
end
twin sendE bitsE eqE drawE coinE coinsE
end Readable.Direct
