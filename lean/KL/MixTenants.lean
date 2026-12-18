-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixTenants.lean: a body whose kinds share places. A bit says which kind has weights; the other's tables are idle. -/
import KL.MixIdle
import KL.MixFill
import KL.SpecParts
import KL.EvenTerm
namespace KL.Bf16.Mix
open Finset Spec Ends Nemotron Dy
deriving instance DecidableEq for Dy, Entry
def ixVars (ixs : List Ix) : List Var := ixs.flatMap fun | .on vs => vs | .num _ => []
theorem exists_vals : ∀ {ixs : List Ix} {l}, (ixVars ixs).Nodup → (∀ x ∈ ixs, x matches .on _) → List.Forall₂ (· ≤ ·) l (ixs.map Ix.top) → ∃ e, Ok e ∧ vals e ixs = l
  | [], _, _, _, .nil => ⟨_, ok_zero, rfl⟩
  | .on vs :: ixs, x :: _, n, free, .cons a b => by
    obtain ⟨e, he, q⟩ := exists_vals n.of_append_right (fun x m => free x (.tail _ m)) b
    obtain ⟨e', he', p, o⟩ := Even.exists_radix n.of_append_left x (Nat.lt_of_le_sub_one (Nat.zero_lt_of_lt (radix_lt he vs)) a) e he
    refine ⟨e', he', congrArg₂ _ p (q ▸ List.map_congr_left fun y m => ?_)⟩
    cases y; swap; · rfl
    exact Aff.congr _ fun v k => o v fun z => List.disjoint_of_nodup_append n z (List.mem_flatMap.2 ⟨_, m, by simpa using k⟩)
  | .num _ :: _, _, _, free, _ => by cases free _ (.head _)
/-- Tensors that are 0 within these sizes. -/
abbrev Nil := List (Nm × List ℕ)
namespace Nil
variable (z : Nil)
def Holds (L : World) : Prop := ∀ q ∈ z, ∀ l, List.Forall₂ (· ≤ ·) l q.2 → L q.1 l = 0
def has : Ex → Bool
  | .num c => c = 0 | .leaf n ixs => z.any fun q => q.1 = n ∧ List.Forall₂ (· ≤ ·) (ixs.map Ix.top) q.2 | .tie .. => false
  | .add a b => has a && has b | .mul a b => has a || has b | .sum _ a => has a
def prune : Ex → Ex
  | .add a b => if z.has a then prune b else if z.has b then prune a else .add (prune a) (prune b) | .mul (.num c) b => .mul (.num c) (prune b) | a => a
def entry (n : Nm) (ixs : List Ix) : Nil := if (ixVars ixs).Nodup ∧ ∀ x ∈ ixs, x matches .on _ then [(n, ixs.map Ix.top)] else []
def lone : Ex → Nil | .leaf n ixs => entry n ixs | .mul (.num c) (.leaf n ixs) => if c = 0 then [] else entry n ixs | _ => []
/-- What these rules then make 0. -/
def closed (R : Both) : Nil := let y := z ++ R.exact.limbs.flatMap fun q => if z.has (.leaf ⟨.weight, q.1, q.2.1⟩ (q.2.2 ++ [.num 3])) then entry ⟨.long, q.1, q.2.1⟩ q.2.2 else []
  let more (y : Nil) := y ++ R.exact.zero.flatMap fun a => lone (y.prune a.ex); more (more y)
def gives (R R' : Both) : Bool := let known := R.exact.zero.map (z.prune ·.ex)
  (R'.plain.zero ⊆ R.plain.zero ∧ R'.plain.bits ⊆ R.plain.bits ∧ R'.plain.within = []) ∧ (∀ a ∈ R'.exact.zero, z.prune a.ex ∈ known) ∧ R'.exact.sized ⊆ R.exact.sized ∧ R'.exact.limbs = []
variable {z} {L : World} {e : Env} {R R' : Both}
theorem entry_holds {n ixs} (k : ∀ e, Ok e → L n (vals e ixs) = 0) : (entry n ixs).Holds L := by
  unfold entry; split; swap; · nofun
  next c => exact List.forall_mem_singleton.2 fun l m => let ⟨e, o, v⟩ := exists_vals c.1 c.2 m; v ▸ k e o
variable (h : z.Holds L)
include h
theorem has_val : ∀ {a e}, Ok e → z.has a → a.val L e = 0
  | .num _, _, _, k => of_decide_eq_true k
  | .leaf .., _, o, k => let ⟨q, m, k⟩ := List.any_eq_true.1 k; have k := of_decide_eq_true k; k.1 ▸ h q m _ (vals_le o k.2)
  | .add .., _, o, k => have k := Bool.and_eq_true_iff.1 k; by rw [Ex.val, has_val o k.1, has_val o k.2]; rfl
  | .mul .., _, o, k => mul_eq_zero.2 ((Bool.or_eq_true_iff.1 k).imp (has_val o) (has_val o))
  | .sum .., _, o, k => sum_eq_zero fun _ m => has_val (o.update (Nat.le_of_lt_succ (mem_range.1 m))) k
theorem prune_val (o : Ok e) (a) : (z.prune a).val L e = a.val L e := by
  fun_induction prune z a <;> simp only [Ex.val, *]
  next k _ => rw [has_val h o k, zero_add]
  next k _ => rw [has_val h o k, add_zero]
variable (r : R.Hold L)
include r
theorem known (o : Ok e) {a} (m : a ∈ R.exact.zero) : (z.prune a.ex).val L e = 0 := by simpa [prune_val h o, Dy.val] using (r e o).exact.zero a m
theorem closed_holds : (z.closed R).Holds L := by
  have more {y : Nil} (h : y.Holds L) : Holds (y ++ R.exact.zero.flatMap fun a => lone (y.prune a.ex)) L := List.forall_mem_append.2 ⟨h, List.forall_mem_flatMap.2 fun a m => by
    have k e o := known (e := e) h r o m; unfold lone; split; rotate_right; · nofun
    next c => exact entry_holds fun e o => by simpa only [c, Ex.val] using k e o
    next c => split; exacts [nofun, entry_holds fun e o => by simpa only [c, Ex.val, mul_eq_zero, false_or, *] using k e o]⟩
  refine more (more (List.forall_mem_append.2 ⟨h, List.forall_mem_flatMap.2 fun q m => ?_⟩)); split; swap; · nofun
  next c =>
  obtain ⟨y, u, c⟩ := List.any_eq_true.1 c; obtain ⟨c, t⟩ := of_decide_eq_true c
  refine entry_holds fun e o => ((r e o).exact.limbs q m).trans (sum_eq_zero fun j k => mul_eq_zero_of_right _ (c ▸ h y u _ ?_))
  rw [List.map_append] at t; obtain ⟨a, b, s, t, p⟩ : ∃ a b, List.Forall₂ (· ≤ ·) (q.2.2.map Ix.top) a ∧ 3 ≤ b ∧ y.2 = a ++ [b] := by
    have := List.forall₂_take_append _ _ _ t.flip; have d := List.forall₂_drop_append _ _ _ t.flip
    obtain ⟨b, l, x, w, e⟩ := List.forall₂_cons_right_iff.1 d; cases w; exact ⟨_, b, this.flip, x, e ▸ (List.take_append_drop ..).symm⟩
  exact p ▸ List.rel_append (vals_le o s) (.cons (by have := mem_range.1 k; omega) .nil)
theorem gives_hold (c : z.gives R R') : R'.Hold L := fun e o => have c := of_decide_eq_true c
  ⟨⟨fun a m => (r e o).plain.zero a (c.1.1 m), fun a m => (r e o).plain.bits a (c.1.2.1 m), c.1.2.2 ▸ nofun⟩, fun a m => let ⟨_, u, v⟩ := List.mem_map.1 (c.2.1 a m); by rw [Dy.val, ← prune_val h o, ← v, known h r o u]; simp,
    fun a m => (r e o).exact.sized a (c.2.2.1 m), c.2.2.2 ▸ nofun⟩
end Nil

/-- A site, with the place of its second entry unless it is hashed. -/
abbrev Tenant := Site × Option (ℕ × ℕ)
/-- The planes of a table from some first one on. -/
abbrev Idle := Cell × ℕ × List ℤ
def Idle.Holds (x : Idle) (L : World) : Prop := ∀ e, Ok e → ∀ k < x.2.2.length, x.1.bits L e (x.2.1 + k) = x.2.2.getD k 0
namespace Tenant
variable (t : Tenant) (R : Both) (z : Nil)
def idles : List Idle := (t.1.table, t.1.first, t.1.entry.idle) :: t.2.toList.map fun q => ((t.1.second q.1 q.2).table, q.1, t.1.entry.idleSecond)
/-- Untrusted: the unit of its sum. -/
def point : ℕ := let known := (R.exact.zero.map (z.prune ·.ex)).filter (·.names.head? = some (t.1.name "distance")); (List.range 900).findIdx fun p => z.prune ((t.1.rules ⟨0, p⟩).exact.zero.getD 4 0).ex ∈ known
def rests : Bool := let E := t.1.entry; (E ∈ entries ∧ t.1.first + E.width ≤ t.1.width) ∧ z.gives R (t.1.rules ⟨0, t.point R z⟩) ∧ (E.shape = .decay → z.gives R (exactly [t.1.part "masked" - 1])) ∧
  t.2.elim (E.shape = .store ∨ E.shape = .floor : Bool) fun q => E.shape ≠ .logistic ∧ q.1 + E.second.width ≤ q.2 ∧ z.gives R (t.1.strict q.1 q.2)
def after : Nil := z ++ if t.1.entry.shape ∈ [.store, .gate, .decay] then Nil.entry (t.1.name "value") t.1.table.ixs else []
def allRest : List Tenant → Nil → Bool | [], _ => true | t :: l, z => t.rests R z && allRest l (t.after z)
variable {t R z} {L : World} (r : R.Hold L)
include r
theorem rested (h : z.Holds L) (c : t.rests R z) : (∀ x ∈ t.idles, x.Holds L) ∧ (t.after z).Holds L := by
  obtain ⟨s, q⟩ := t; obtain ⟨⟨m, w⟩, a, mask, c⟩ := of_decide_eq_true c; replace a := Nil.gives_hold h r a
  have y (e p) : Dy.val L e ⟨0, p⟩ = 0 := by simp [Dy.val]
  replace mask e (o : Ok e) (k : s.entry.shape = .decay) : (s.part "masked").val L e = 1 := by simpa [sub_eq_zero] using zeros (Nil.gives_hold h r (mask k) e o) _ (.head _)
  have n {E : Entry} : E.idle.length = E.width := by simp [Entry.idle]
  refine ⟨?_, List.forall_mem_append.2 ⟨h, ?_⟩⟩
  · rcases q with _ | q; · exact List.forall_mem_singleton.2 fun e o k l => Site.idle_store (a e o) m w (y ..) (of_decide_eq_true c) k (n ▸ l)
    have c := of_decide_eq_true c; have p e o := Site.idle (a e o) m w (y ..) c.1 (mask e o) c.2.1 (Nil.gives_hold h r c.2.2 e o)
    exact List.forall_mem_cons.2 ⟨fun e o k l => (p e o).1 k (n ▸ l), List.forall_mem_singleton.2 fun e o k l => (p e o).2 k (n ▸ l)⟩
  split; swap; · nofun
  next k =>
  refine Nil.entry_holds fun e o => (?_ : s.value.val L e = 0 → _) ?_; · simp [Site.value, Site.part, Dy.val_leaf]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at k; rcases k with k | k | k
  · rw [stored (a e o) m ⟨k, w⟩, y]; decide +kernel
  · rw [gated (a e o) m ⟨k, w⟩, y]; decide +kernel
  have l := Site.loose (entries_ok _ m).1 w (a e o); have u := (l.2.2.2 k).2.symm.trans (mask e o k)
  rw [l.2.2.1 (by simp [Site.outs, k])]; exact ((l.1.decay k (entries_ok _ m).1).resolve_right fun v => by simp [v.1] at u).2.1
theorem all_rested : ∀ {l : List Tenant} {z : Nil}, z.Holds L → allRest R l z → ∀ x ∈ l.flatMap idles, x.Holds L
  | [], _, _, _ => nofun
  | _ :: _, _, h, c => have c := Bool.and_eq_true_iff.1 c; have k := rested r h c.1; List.forall_mem_append.2 ⟨k.1, all_rested k.2 c.2⟩
end Tenant

/-- A kind of a layer: its bit and side, the weights that its sums read, and its tables. -/
structure Home where
  (layer bit : ℕ) (other : Bool)
  reads : List (String × List Ix)
  tenants : Batch → List Tenant
def bitsOf (n : ℕ) : Among := ⟨0, "all/tenants", each [⟨n - 1, 150⟩], 0, 1, 0⟩
namespace Home
variable (H : Home) (B : Batch)
def vacant (s : Ex) : Ex := if H.other then s else 1 - s
def read (q : String × List Ix) : Ex := .leaf ⟨.weight, H.layer, q.1⟩ (q.2 ++ [.on [Axis.limb 4]])
def once : List Ex := H.reads.map fun q => H.vacant (Bf16.Whole.counted 0 "all/tenants" [.num H.bit] 0) * H.read q
def idles : List Idle := (H.tenants B).flatMap (·.idles)
/-- The tables with their widths, and the planes that are set. -/
def tables : List (Cell × ℕ × List ℕ) := ((H.idles B).map (·.1)).dedup.map fun c => let own := (H.idles B).filter (·.1 = c)
  (c, (own.map (·.2.2.length)).sum, own.flatMap fun x => ((List.range x.2.2.length).filter (x.2.2.getD · 0 = 1)).map (x.2.1 + ·))
def plane (width : ℕ) : Var := ⟨width - 1, 152⟩
def promised : List Ex := (H.tables B).map fun q => H.vacant (.num (((prime + 1) / 2) ^ 69 % prime) * .leaf ⟨.weight, 0, "all/tenants"⟩ [.num H.bit, .num 1]) *
  (.leaf q.1.table (.on [plane q.2.1] :: q.1.ixs) - .total (q.2.2.map (Model.is (plane q.2.1))))
def fine (n : ℕ) (R : Both) : Bool := H.bit < n ∧ Tenant.allRest R (H.tenants B) (Nil.closed (H.reads.flatMap (Nil.lone <| H.read ·)) R) ∧
  ∀ q ∈ H.tables B, ∀ k ≤ q.2.1 - 1, ∃ x ∈ H.idles B, x.1 = q.1 ∧ x.2.1 ≤ k ∧ k - x.2.1 < x.2.2.length ∧ x.2.2.getD (k - x.2.1) 0 = q.2.2.count k
variable {H B}
theorem kept {n R W L D} (c : H.fine B n R) (small : ∀ n l, 2 * |W n l| < prime) (b : Beside D W L) (bit : (bitsOf n).Holds W.weights) (once : ∀ e, Ok e → ∀ a ∈ H.once, prime ∣ a.val W e) (r : R.Hold L) {e} (o : Ok e) :
    ∀ a ∈ H.promised B, prime ∣ a.val L e := List.forall_mem_map.2 fun q m => by
  obtain ⟨lt, c, cover⟩ := of_decide_eq_true c
  have l := bit.bit_limbs (ok_zero.update (v := ⟨n - 1, 150⟩) (Nat.le_sub_one_of_lt lt)) ⟨rfl, rfl, rfl⟩
  simp [bitsOf, World.weights] at l
  have unit : ((prime + 1) / 2) ^ 69 % prime * 2 ^ 69 ≡ 1 [ZMOD prime] ∧ 2 ^ (64 * 1 + 0) * ((prime + 1) / 2) ^ 133 % prime = ((prime + 1) / 2) ^ 69 % prime := by decide +kernel
  generalize ha : H.vacant _ = a
  have same (e) : (H.vacant (Bf16.Whole.counted 0 "all/tenants" [.num H.bit] 0)).val W e = a.val L e := by
    rw [← ha]; unfold vacant; split <;> simp [Bf16.Whole.counted, sum_range_succ, l, b.same, ← unit.2]
  have either : (∀ e, a.val L e ≡ 0 [ZMOD prime]) ∨ ∀ e, a.val L e ≡ 1 [ZMOD prime] := by
    rw [← ha]; unfold vacant; rcases l.2.2.2 with y | y <;> split <;> simp only [Ex.val_mul, Ex.val_sub, Ex.val_num, Ex.val_leaf, Ex.val_one, vals, List.map, Ix.val, b.same ⟨.weight, 0, "all/tenants"⟩ (by simp), y, mul_zero, sub_zero]
    exacts [.inl fun _ => rfl, .inr fun _ => rfl, .inr fun _ => unit.1, .inl fun _ => ((Int.ModEq.refl 1).sub unit.1 :)]
  rw [Ex.val_mul]; rcases either with y | y; · exact (Int.modEq_zero_iff_dvd.1 (y e)).mul_right _
  have z : Nil.Holds (H.reads.flatMap (Nil.lone <| H.read ·)) L := List.forall_mem_flatMap.2 fun x k => Nil.entry_holds fun e o => by
    have := once e o _ (List.mem_map_of_mem k); rw [Ex.val_mul, same] at this
    rw [b.same _ (by simp)]; exact eq_of_small (by simpa [read] using (Int.modEq_zero_iff_dvd.1 (((y e).mul_right _).symm.trans (Int.modEq_zero_iff_dvd.2 this)))) (small ..) (by simp)
  obtain ⟨x, u, v, le, lt, is⟩ := cover q m _ (o (plane q.2.1))
  have := Tenant.all_rested r (Nil.closed_holds z r) c x u e o _ lt
  rw [Nat.add_sub_cancel' le, is, v] at this
  have t (l : List ℕ) : (Ex.total (l.map (Model.is (plane q.2.1)))).val L e = l.count (e (plane q.2.1)) := by
    induction l with
    | nil => rfl
    | cons j l ih => rw [List.count_cons, Nat.cast_add, ← ih, add_comm]; refine congrArg₂ (· + ·) (?_ : (Model.is _ j).val L e = _) rfl; by_cases c : j = e (plane q.2.1) <;> simp [Model.is, c, Ne.symm]
  rw [Ex.val_sub, t, ← this]; simp [Cell.bits, vals]
end Home
namespace Core
variable (C : Core) (n : ℕ) (homes : List Home)
def housed : Core := { C with
  sets := bitsOf n :: C.sets
  once := .all [C.once, { zero := homes.flatMap (·.once) }]
  more B := .all [C.more B, { plain := { zero := homes.flatMap (·.promised B) } }]
  blank := (⟨.weight, 0, "all/tenants"⟩, [⟨n - 1, 150⟩, Axis.limb 4], 0) :: C.blank
  naming B := let N := C.naming B; { name x := if x.key = "all/tenants" then some (x.key, 0) else N.name x, axes := (⟨n - 1, 150⟩, "tenant one") :: N.axes } }
variable {C n homes} {X : Bf16.Whole}
theorem unhoused {w} (F : (C.housed n homes).Format X w) : C.Format X w := ⟨fun q m => F.1 q ((List.mem_append.1 m).elim (List.mem_append_left _) fun m => List.mem_append_right _ (.tail _ m)),
  F.2.imp fun _ k => ⟨k.1, k.2.1, .all (List.forall_mem_cons.2 ⟨k.2.2.of_all (.head _), List.forall_mem_singleton.2 ((k.2.2.of_all (.tail _ (.head _))).of_all (.head _))⟩)⟩⟩
theorem Forced.housed (h : C.Forced X) : (C.housed n homes).Forced X :=
  ⟨fun D t m W W' e o a b F => h.tabs D t m W W' e o a b (unhoused F), h.plates, h.powers, fun S W L u e k a b c F => h.forces S W L u e k a b c (unhoused F), fun w u i t y A F => h.short w u i t y A (unhoused F)⟩
/-- With further one-time rules on weights. -/
def pinned (C : Core) (R : Rules) : Core := { C with once := .all [C.once, R] }
theorem unpinned {w R} (F : (C.pinned R).Format X w) : C.Format X w := ⟨F.1, F.2.imp fun _ k => ⟨k.1, k.2.1, .all (List.forall_mem_cons.2 ⟨k.2.2.of_all (.head _), List.forall_mem_singleton.2 ((k.2.2.of_all (.tail _ (.head _))).of_all (.head _))⟩)⟩⟩
theorem Forced.pinned {R} (h : C.Forced X) : (C.pinned R).Forced X :=
  ⟨fun D t m W W' e o a b F => h.tabs D t m W W' e o a b (unpinned F), h.plates, h.powers, fun S W L u e k a b c F => h.forces S W L u e k a b c (unpinned F), fun w u i t y A F => h.short w u i t y A (unpinned F)⟩
theorem Total.pinned {R} (h : C.Total X) (reads : (C.pinned R).once.reads (frameKeys ++ C.onceKeys) []) 
    (keeps : ∀ W, Lies C.blank W → (∀ q ∈ C.sets, q.Holds W.weights) → ∀ V : World, V.weights = W.weights → R.Hold V) : (C.pinned R).Total X :=
  { h with reads := ⟨reads, h.reads.2⟩, fill S w u a F := h.fill S w u a (unpinned F)
           blank W l y := (h.blank W l y).imp_right (·.imp fun V v e => .all (List.forall_mem_cons.2 ⟨v e, List.forall_mem_singleton.2 (keeps W l (h.blank W l y).1 V e)⟩)) }
theorem vacancies {V W : World} (same : W.weights = V.weights) (h : Rules.Hold { zero := homes.flatMap (·.once) } V) : Rules.Hold { zero := homes.flatMap (·.once) } W := h.congr rfl fun x m => by
  have : x.kind = .weight := by
    simp only [Rules.names, List.map_nil, List.append_nil, List.mem_flatMap, Home.once, List.mem_map] at m; obtain ⟨_, ⟨H, -, q, -, rfl⟩, m⟩ := m
    unfold Home.vacant at m; split at m <;> simp [Home.read, Bf16.Whole.counted, Ex.upTo, Ex.total, List.range_succ, Ex.names] at m <;> rcases m with rfl | rfl <;> rfl
  obtain ⟨_, i, k⟩ := x; cases this; exact congrFun₂ same i k
theorem Total.housed (h : C.Total X) {R : ℕ → Both} (part : ∀ L, (C.rules X.B).Hold L ∧ (C.more X.B).Hold L → ∀ H ∈ homes, (R H.layer).Hold L) (fine : ∀ H ∈ homes, H.fine X.B n (R H.layer))
    (reads : (C.housed n homes).once.reads (frameKeys ++ C.onceKeys) []) (own : C.lacks ⟨.weight, 0, "all/tenants"⟩ = false)
    (zero : ∀ H ∈ homes, ∀ q ∈ H.reads, H.layer < X.Z.layers ∧ q.1 ∈ idleKeys ∨ ∃ x ∈ C.blank, x.1 = ⟨.weight, H.layer, q.1⟩ ∧ x.2.2 = 0 ∧ x.2.1.Nodup) : (C.housed n homes).Total X where
  reads := ⟨reads, h.reads.2⟩
  whole := h.whole
  spare := ⟨h.spare.1, List.forall_mem_cons.2 ⟨own, h.spare.2⟩⟩
  plain := List.forall_mem_cons.2 ⟨⟨by simp [movedKeys], rfl⟩, h.plain⟩
  grid := h.grid
  point := h.point
  apart := h.apart
  keys := h.keys
  fill S w u a F s := (h.fill S w u a (unhoused F) s).mono (fun _ => id) fun L k W D b e y => have k := k W D b e y; let ⟨_, _, e', v⟩ := F.2
    have v := vacancies (e.trans e'.symm) ((v.of_all (.tail _ (.head _))).of_all (.tail _ (.head _)))
    ⟨k.1, .all (List.forall_mem_cons.2 ⟨k.2, List.forall_mem_singleton.2 fun _ o => ⟨⟨List.forall_mem_flatMap.2 fun H m =>
      Home.kept (fine H m) D.small b (e ▸ F.1 _ (List.mem_append_right _ (.head _))) (fun x o => List.forall_mem_flatMap.1 (v x o).zero H m) (part L k H m) o, nofun, nofun⟩, nofun, nofun, nofun⟩⟩)⟩
  blank W l y := by
    have l' := l.mono (List.subset_cons_self ..); obtain ⟨s, f⟩ := h.blank W l' y
    have : W.weights 0 "all/tenants" = 0 := l.zero (.head _) (by simp [Axis.limb])
    refine ⟨List.forall_mem_cons.2 ⟨fun _ _ => ⟨0, by norm_num, by simp [bitsOf, Among.has, Spec.limbed, limbOf, this]⟩, s⟩, f.imp fun V v e => .all (List.forall_mem_cons.2 ⟨v e, List.forall_mem_singleton.2 (vacancies e fun x _ => ⟨?_, nofun, nofun⟩)⟩)⟩
    refine List.forall_mem_flatMap.2 fun H m => List.forall_mem_map.2 fun q k => ?_
    obtain ⟨a, b⟩ | ⟨⟨_, _, _⟩, u, rfl, rfl, d⟩ := zero H m q k; exacts [by simp [Home.read, show W ⟨.weight, H.layer, q.1⟩ = 0 from y _ a _ b], by simp [Home.read, l'.zero u d]]
end Core
end KL.Bf16.Mix
