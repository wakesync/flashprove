-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One-time rules under masks and in parts, without their limbs. -/
import Direct.FormatRules
import Direct.World
import KL.MenuParts
namespace Readable.Direct.Once
open Finset Function KL KL.Spec
open KL.Nemotron (each Axis.limb)
variable {D : Data} {U V W : Spec.World} {e : Env} {i : ℕ}

/-- All these factors are not 0. -/
def Ajar (gates : List Spec.Ex) (W : Spec.World) (e : Env) : Prop := ∀ g ∈ gates, (g.val W e : F) ≠ 0
/-- Where the gates are open, a has so many limbs. -/
structure Ask where
  (gates : List Spec.Ex) (key : String) (ixs : List Spec.Ix) (limbs : ℕ) (a : Spec.Ex)
namespace Ask
variable (q : Ask)
def Met (W : Spec.World) : Prop := ∀ e, Ok e → Ajar q.gates W e → Spelled q.limbs (q.a.val W e)
def Hold (i : ℕ) (W : Spec.World) : Prop := ∀ e, Ok e → let x k := W ⟨.cell, i, q.key⟩ (k :: vals e q.ixs)
  (∀ k < q.limbs, 0 ≤ x k ∧ x k ≤ 127) ∧ (Ajar q.gates W e → (q.a.val W e : F) = (∑ k ∈ range q.limbs, 128 ^ k * x k : ℤ))
def vars : List Var := (Spec.Ex.leaf ⟨.cell, 0, ""⟩ q.ixs).free
def ok (keys : List String) (D : Data) : Bool := (q.a :: q.gates).all (·.reads keys D) ∧ q.a.free ⊆ q.vars
end Ask
theorem radix_inj {e'} (he : Ok e) (he' : Ok e') : ∀ {vs}, (radix vs).val e = (radix vs).val e' → ∀ v ∈ vs, e v = e' v
  | [], _ => nofun
  | v :: vs, h => by
    have a := radix_lt he vs; have b := radix_lt he' vs
    simp only [val_radix_cons] at h
    have p : 0 < KL.volume (KL.tops vs) := by omega
    have u := congrArg (· % KL.volume (KL.tops vs)) h; have w := congrArg (· / KL.volume (KL.tops vs)) h
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt, a, b, Nat.mul_add_div p, Nat.div_eq_of_lt, add_zero] at u w
    exact List.forall_mem_cons.2 ⟨w, radix_inj he he' u⟩
theorem Ask.fill {q : Ask} (free : q.a.free ⊆ q.vars) (h : q.Met U) : Fills (KeyedAt i [q.key]) fun W =>
    (∀ a ∈ q.a :: q.gates, ∀ e, Ok e → a.val W e = a.val U e) → q.Hold i W := by
  classical
  have (l : List ℕ) : ∃ n : ℤ, (0 ≤ n ∧ n ≤ 128 ^ q.limbs - 1) ∧ ∀ e, Ok e → Ajar q.gates U e → vals e q.ixs = l → (q.a.val U e : F) = n := by
    by_cases c : ∃ e, Ok e ∧ Ajar q.gates U e ∧ vals e q.ixs = l
    · obtain ⟨e, he, o, rfl⟩ := c; obtain ⟨n, a, b, k⟩ := h e he o
      refine ⟨n, ⟨a, b⟩, fun e' he' _ s => k ▸ congrArg _ (q.a.val_free fun v m => ?_)⟩
      obtain ⟨_ | _, x, y⟩ := List.mem_flatMap.1 (free m); swap; · cases y
      exact radix_inj he' he (List.map_inj_left.1 s _ x) v y
    · exact ⟨0, ⟨le_rfl, by have : (0 : ℤ) < 128 ^ q.limbs := by positivity
                            omega⟩, fun e a b d => (c ⟨e, a, b, d⟩).elim⟩
  choose g g1 g2 using this
  refine (Fills.tensor q.key fun l => g l.tail / 128 ^ l.headD 0 % 128).imp fun W a s e he => ?_
  have a (l) := a l (abs_le.2 (by omega))
  refine ⟨fun k _ => by dsimp only; rw [a]; omega, fun o => ?_⟩
  rw [s _ (.head _) e he, g2 _ e he (fun x m => s x (.tail _ m) e he ▸ o x m) rfl, ← Int.emod_eq_of_lt (g1 _).1 (Int.lt_of_le_sub_one (g1 _).2), ← sum_limbs]
  simp [a]
theorem Ask.Hold.met {q : Ask} (h : q.Hold i W) : q.Met W := fun e he o => have := spelled_sum (h e he).1; ⟨_, this.1, this.2, (h e he).2 o⟩

/-- Rules on some stored tensors of their own, and bounds that may read these. -/
structure Group where
  (keys : List String := []) (core : Rules := {}) (asks : List Ask := [])
/-- The same weights and data. -/
def Twin (D : Data) (V U : Spec.World) : Prop := Based D U ∧ U.weights = V.weights
namespace Group
variable (g : Group)
def Hold (i : ℕ) (W : Spec.World) : Prop := g.core.Hold W ∧ ∀ q ∈ g.asks, q.Hold i W
def Met (W : Spec.World) : Prop := g.core.Hold W ∧ ∀ q ∈ g.asks, q.Met W
def Some (D : Data) (V : Spec.World) : Prop := ∃ U, Twin D V U ∧ g.Met U
def all : List String := g.keys ++ g.asks.map (·.key)
def ok (D : Data) : Bool := g.core.reads g.keys D ∧ g.asks.all (·.ok g.keys D)
def cells : List Nm := (g.core.names ++ g.asks.flatMap fun q => (q.a :: q.gates).flatMap (·.names)).filter (·.kind = .cell)
variable {g}
theorem move (ok : g.ok D) (b : Based D U) (t : Twin D U W) (c : ∀ n ∈ g.cells, n.key ∈ g.keys → W n = U n) (hD : ∀ q ∈ D, q.1.kind = .data) :
    (g.core.Hold U → g.core.Hold W) ∧ ∀ q ∈ g.asks, ∀ a ∈ q.a :: q.gates, ∀ e, Ok e → a.val W e = a.val U e := by
  classical
  obtain ⟨r, k⟩ := of_decide_eq_true ok
  let X : Spec.World := fun n => if Keyed g.keys n then U n else W n
  have x : Twin D U X := ⟨⟨fun n l => by unfold X; split; exacts [b.small .., t.1.small ..], fun q m l h => by
    rw [show X q.1 = W q.1 from if_neg fun y => by have := hD q m; simp_all [Keyed], t.1.data q m l h]⟩,
    t.2 ▸ funext₂ fun _ _ => if_neg fun y => nomatch y.1⟩
  have y n (m : n ∈ g.core.names ++ g.asks.flatMap fun q => (q.a :: q.gates).flatMap (·.names)) : W n = X n := by
    unfold X; split; swap; · rfl
    rename_i z; exact c n (List.mem_filter.2 ⟨m, decide_eq_true z.1⟩) z.2
  have z n (m : Keyed g.keys n) : X n = U n := if_pos m
  refine ⟨fun H => ?_, fun q m a u e he => (a.val_congr e fun n v => y n (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, m, List.mem_flatMap.2 ⟨a, u, v⟩⟩))).trans
    (Ex.reads_eq b x.1 x.2 z a (List.all_eq_true.1 (of_decide_eq_true (List.all_eq_true.1 k q m)).1 a u) he)⟩
  simp only [Rules.reads, decide_eq_true_eq, List.all_eq_true] at r
  exact Rules.Hold.congr (W := X) (fun e he => ⟨fun a m => Ex.reads_eq b x.1 x.2 z a (r.1 a m) he ▸ (H e he).zero a m, by simp [r.2.1],
    fun q m => seen_eq b x.1 x.2 z (r.2.2 q m) he ▸ (H e he).within q m⟩) r.2.1 fun n m => y n (List.mem_append_left _ m)
/-- Without tensors of its own. -/
theorem some_iff (ok : g.ok D) (none : g.keys = []) (b : Based D V) (hD : ∀ q ∈ D, q.1.kind = .data) : g.Some D V ↔ g.Met V :=
  ⟨fun ⟨U, t, h⟩ => have k := move ok t.1 ⟨b, t.2.symm⟩ (by simp [none]) hD
    ⟨k.1 h.1, fun q m e he o => k.2 q m _ (.head _) e he ▸ h.2 q m e he fun x u => k.2 q m x (.tail _ u) e he ▸ o x u⟩, fun h => ⟨V, ⟨b, rfl⟩, h⟩⟩
theorem fill (ok : g.ok D) (n : g.all.Nodup) (here : ∀ x ∈ g.cells, x.layer = i) (hD : ∀ q ∈ D, q.1.kind = .data) (h : g.Some D V) :
    Fills (KeyedAt i g.all) fun W => Twin D V W → g.Hold i W := by
  obtain ⟨U, t, h⟩ := h
  have a : Fills (KeyedAt i g.keys) fun W => ∀ x, KeyedAt i g.keys x → W x = U x := ⟨U, t.1.small, fun _ => id⟩
  have k q m := (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true ok).2 q m)).2
  have b := Fills.list (k := fun q : Ask => [q.key]) (fun q m => Ask.fill (i := i) (k q m) (h.2 q m)) (by simpa only [← List.map_eq_flatMap] using n.of_append_right)
  rw [← List.map_eq_flatMap] at b
  refine (a.appendAt b fun _ x y => List.disjoint_of_nodup_append n x y).imp fun W ⟨p, q⟩ s => ?_
  have := move ok t.1 ⟨s.1, s.2.trans t.2.symm⟩ (fun x m u => p x ⟨here x m, of_decide_eq_true (List.mem_filter.1 m).2, u⟩) hD
  exact ⟨this.1 h.1, fun y m => q y m (this.2 y m)⟩
end Group
/-- The groups of layer i keep apart. Both parts are closed by same_terms. -/
structure Apart (D : Data) (i : ℕ) (gs : List Group) : Prop where
  ok : (gs.all (·.ok D) && decide (gs.flatMap (·.all)).Nodup) = true
  here : (gs.flatMap (·.cells)).map (·.layer) = (gs.flatMap (·.cells)).map fun _ => i
theorem Apart.nil : Apart D i [] := ⟨rfl, rfl⟩
theorem Apart.each {gs} (h : Apart D i gs) : ∀ g ∈ gs, g.ok D := List.all_eq_true.1 (Bool.and_eq_true_iff.1 h.ok).1
/-- **Rules that fall into groups by layer have advice just if each group is met.** -/
theorem passes_iff {R : Rules} {gs : ℕ → List Group} (split : ∀ W, R.Hold W ↔ ∀ i, ∀ g ∈ gs i, g.Hold i W) (apart : ∀ i, Apart D i (gs i))
    (hD : ∀ q ∈ D, q.1.kind = .data) (b : Based D V) : R.Passes D V.weights ↔ ∀ i, ∀ g ∈ gs i, g.Some D V := by
  refine ⟨fun ⟨W, a, w, h⟩ i g m => have := (split W).1 h i g m; ⟨W, ⟨a, w⟩, this.1, fun q u => (this.2 q u).met⟩, fun h => ?_⟩
  have n i := of_decide_eq_true (Bool.and_eq_true_iff.1 (apart i).ok).2
  obtain ⟨f, k⟩ := (Fills.all (fun i => Fills.list (fun g m => Group.fill ((apart i).each g m) ((List.nodup_flatMap.1 (n i)).1 g m)
    (fun x u => List.map_inj_left.1 (apart i).here x (List.mem_flatMap.2 ⟨g, m, u⟩)) hD (h i g m)) (n i)) fun _ _ _ a b => a.1.symm.trans b.1).world (D := D)
      fun q m ⟨_, a⟩ => nomatch (hD q m).symm.trans a.2.1
  obtain ⟨a, c, same, -⟩ := k V b
  have u : (f V).weights = V.weights := funext₂ fun i key => same _ (by simp [KeyedAt, Keyed])
  exact ⟨_, a, u, (split _).2 fun i g m => c i g m ⟨a, u⟩⟩

/-! ## Masks and parts -/
abbrev Cutting := List Menu.Parts
namespace Cutting
variable (P : Cutting) (K : Masks)
def ex (a : Spec.Ex) : Spec.Ex := P.foldl (fun a p => p.ex a) a
def ix (a : Spec.Ix) : Spec.Ix := P.foldl (fun a p => p.ix a) a
def key (k : String) : String := P.foldl (fun a p => p.key .cell a) k
def rules (R : Rules) : Rules := P.foldl (fun a p => p.rules a) R
/-- A number of the family, as the class reads it. -/
def read (a : Spec.Ex) : Spec.Ex := P.ex (K.sums a)
/-- The switch and the masks of these axes. -/
def gates (vs : List Var) : List Spec.Ex := (K.switch :: vs.filterMap fun v => (K.find v).map fun m => .leaf m.2 [.on [v]]).map P.ex
def ask (q : Room) (more : List Spec.Ex := []) : Ask := ⟨more.map (P.read K) ++ P.gates K q.axes, P.key q.key, (each q.axes).map P.ix, q.limbs, P.read K q.a⟩
/-- It is 0 where its gates are open. -/
def Nil (a : Spec.Ex) (W : Spec.World) : Prop := ∀ e, Ok e → Ajar (P.gates K a.free) W e → ((P.read K a).val W e : F) = 0
def fits (q : Room) (g : Spec.Ex := 1) : Bool := (0 < q.limbs ∧ K.head q.a = none ∧ (g * q.a).free ⊆ q.axes) ∧
  P.ix (.on [Axis.limb q.limbs]) = .on [Axis.limb q.limbs] ∧ ∀ v ∈ (P.ask K q).vars, v.name ≠ 26
variable {P K} {a b : Spec.Ex}
@[simp] theorem ex_add : P.ex (a + b) = P.ex a + P.ex b := by induction P generalizing a b; exacts [rfl, by apply_assumption]
@[simp] theorem ex_mul : P.ex (a * b) = P.ex a * P.ex b := by induction P generalizing a b; exacts [rfl, by apply_assumption]
@[simp] theorem ex_num {c} : P.ex (.num c) = .num c := by induction P; exacts [rfl, by assumption]
@[simp] theorem ex_tie {x y} : P.ex (.tie x y) = .tie x y := by induction P; exacts [rfl, by assumption]
@[simp] theorem ix_num {c} : P.ix (.num c) = .num c := by induction P; exacts [rfl, by assumption]
theorem ex_cell {k ixs} : P.ex (.leaf ⟨.cell, i, k⟩ ixs) = .leaf ⟨.cell, i, P.key k⟩ (ixs.map P.ix) := by
  induction P generalizing k ixs with
  | nil => simp [ex, key, show ix [] = id from rfl]
  | cons p P ih => exact ih.trans (by rw [List.map_map]; rfl)
@[simp] theorem read_add : P.read K (a + b) = P.read K a + P.read K b := ex_add
@[simp] theorem read_mul : P.read K (a * b) = P.read K a * P.read K b := ex_mul
@[simp] theorem read_num {c} : P.read K (.num c) = .num c := ex_num
@[simp] theorem read_ofNat {n : ℕ} : P.read K (no_index (OfNat.ofNat n)) = .num n := ex_num
@[simp] theorem read_tie {x y} : P.read K (.tie x y) = .tie x y := ex_tie
@[simp] theorem read_neg : P.read K (-a) = -P.read K a := read_mul.trans (by rw [read_num]; rfl)
@[simp] theorem read_sub : P.read K (a - b) = P.read K a - P.read K b := read_add.trans (by rw [read_neg]; rfl)
@[simp] theorem read_total {l} : P.read K (.total l) = .total (l.map (P.read K)) := by
  induction l with
  | nil => exact read_num
  | cons a l ih => exact read_add.trans (by rw [show P.read K (List.foldr ..) = _ from ih]; rfl)
@[simp] theorem read_upTo {n f} : P.read K (.upTo n f) = .upTo n fun k => P.read K (f k) := by simp [Spec.Ex.upTo, comp_def]
theorem read_leaf {n ixs} : P.read K (.leaf n ixs) = P.ex (.leaf n ixs) := rfl
theorem rules_zero {R : Rules} : (P.rules R).zero = R.zero.map P.ex ∧ (R.bits = [] → (P.rules R).bits = []) := by
  induction P generalizing R with
  | nil => simp [rules, show ex [] = id from rfl]
  | cons p P ih => exact ⟨ih.1.trans (List.map_map ..), fun h => ih.2 (by simp [Menu.Parts.rules, h])⟩
theorem rules_within {R : Rules} : (P.rules R).within = R.within.map fun q => (P.foldl (fun a p => p.name a) q.1, q.2.1.map P.ix, q.2.2) := by
  induction P generalizing R with
  | nil => simp [rules, show ix [] = id from rfl]
  | cons p P ih => exact ih.trans (by simp [Menu.Parts.rules, ix])
theorem name_cell {k} : P.foldl (fun a p => p.name a) ⟨.cell, i, k⟩ = ⟨.cell, i, P.key k⟩ := by
  induction P generalizing k; exacts [rfl, by apply_assumption]
theorem rules_all {l} : P.rules (.all l) = .all (l.map P.rules) := by
  induction P generalizing l with
  | nil => simp [rules, show rules [] = id from rfl]
  | cons p P ih =>
    have : p.rules (.all l) = .all (l.map p.rules) := by simp [Menu.Parts.rules, Rules.all, List.map_flatMap, List.flatMap_map]
    exact (congrArg (rules P) this).trans (ih.trans (by rw [List.map_map]; rfl))
theorem masks_all {l} : K.rules (.all l) = .all (l.map K.rules) := by simp [Masks.rules, Rules.all, List.map_flatMap, List.flatMap_map]
theorem live_zero {vs} : ((P.ex (K.live vs a)).val W e : F) = 0 ↔ (Ajar (P.gates K vs) W e → ((P.ex a).val W e : F) = 0) := by
  have (l : List Var) : ((P.ex (l.foldr K.masked a)).val W e : F) = 0 ↔
      (∃ v ∈ l, ∃ m ∈ K.find v, ((P.ex (.leaf m.2 [.on [v]])).val W e : F) = 0) ∨ ((P.ex a).val W e : F) = 0 := by
    induction l with
    | nil => simp
    | cons v l ih => rw [List.foldr_cons, Masks.masked]; cases h : K.find v <;> simp [ih, h, or_assoc, -Prod.exists]
  simp only [Masks.live, ex_mul, Ex.val_mul, Int.cast_mul, mul_eq_zero, this, List.mem_dedup, Ajar, gates, List.map_cons, List.forall_mem_cons,
    List.forall_mem_map, List.forall_mem_filterMap, Option.map_eq_some_iff, Option.mem_def]
  grind
theorem cast_nil {z : ℤ} : Spec.prime ∣ z ↔ (z : F) = 0 := by simpa using (cast_eq (a := z) (b := 0)).symm
theorem gates_congr {us vs} (h : ∀ v, v ∈ us ↔ v ∈ vs) : Ajar (P.gates K us) W e ↔ Ajar (P.gates K vs) W e := by
  simp only [Ajar, gates, List.map_cons, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_filterMap, h]
/-- No stored tensor is defined. -/
def plain (K : Masks) : Spec.Ex → Bool | .add a _ => K.head a = none | _ => true
theorem rule_plain (h : plain K a) : K.rule a = K.live a.free (K.sums a) := by
  cases a <;> first | rfl | exact if_neg (by simp [of_decide_eq_true h])
theorem zeros_iff {l} (h : l.all (plain K)) : (P.rules (K.rules { zero := l })).Hold W ↔ ∀ a ∈ l, P.Nil K a W := by
  have k a (m : a ∈ l) e : Spec.prime ∣ (P.ex (K.rule a)).val W e ↔ (Ajar (P.gates K a.free) W e → ((P.read K a).val W e : F) = 0) := by
    rw [rule_plain (List.all_eq_true.1 h a m), cast_nil, live_zero]; rfl
  exact ⟨fun H a m e he => (k a m e).1 ((H e he).zero _ (rules_zero.1 ▸ List.mem_map_of_mem (List.mem_map_of_mem m))),
    fun H e he => ⟨rules_zero.1 ▸ List.forall_mem_map.2 (List.forall_mem_map.2 fun a m => (k a m e).2 (H a m e he)), by simp [rules_zero.2, Masks.rules],
      by simp [rules_within, Masks.rules]⟩⟩
theorem split_iff {R : Rules} (h : R.bits = []) : (P.rules (K.rules R)).Hold W ↔
    (P.rules (K.rules { zero := R.zero })).Hold W ∧ (P.rules { within := R.within }).Hold W :=
  ⟨fun H => ⟨fun e he => ⟨by simpa [rules_zero.1, Masks.rules] using (H e he).zero, by simp [rules_zero.2, Masks.rules], by simp [rules_within, Masks.rules]⟩,
    fun e he => ⟨by simp [rules_zero.1], by simp [rules_zero.2], by simpa [rules_within, Masks.rules] using (H e he).within⟩⟩,
   fun H e he => ⟨by simpa [rules_zero.1, Masks.rules] using (H.1 e he).zero, by simp [rules_zero.2, Masks.rules, h],
    by simpa [rules_within, Masks.rules] using (H.2 e he).within⟩⟩
theorem free_total {l : List Spec.Ex} : (Ex.total l).free = l.flatMap (·.free) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a.free ++ ·) ih
theorem room_of {q : Room} {g z more} (h : P.fits K q g) (pl : plain K z) (fr : ∀ y ∈ (q.rules i).zero, z.free = g.free ++ y.free ∧ ∀ e,
      ((P.read K z).val W e : F) = 0 ↔ (Ajar (more.map (P.read K)) W e → ((P.read K y).val W e : F) = 0)) :
    (P.rules (K.rules { q.rules i with zero := [z] })).Hold W ↔ (P.ask K q more).Hold i W := by
  obtain ⟨⟨pos, -, sub⟩, lim, off⟩ := of_decide_eq_true h
  obtain ⟨fr, val⟩ := fr _ (.head _)
  have vs v : v ∈ z.free ↔ v ∈ q.axes := by
    have s : (g * q.a).free = g.free ++ q.a.free := rfl
    have (k : ℕ) : (Spec.Ex.num (128 ^ k) * .leaf ⟨.cell, i, q.key⟩ (.num k :: each q.axes)).free = q.axes := by
      show [] ++ List.flatMap _ _ = _; simp [each, List.flatMap_map]
    rw [fr, Spec.Ex.upTo, show Ex.free (_ - _) = q.a.free ++ ([] ++ Ex.free (.total _)) from rfl, free_total, List.flatMap_map, ← List.append_assoc, ← s]
    simp only [this, List.mem_append, List.nil_append, List.mem_flatMap, List.mem_range]
    exact ⟨fun m => m.elim (sub ·) fun ⟨_, _, m⟩ => m, fun m => .inr ⟨0, pos, m⟩⟩
  have same e k : vals (update e (Axis.limb q.limbs) k) (P.ask K q).ixs = vals e (P.ask K q).ixs := List.map_congr_left fun
    | .num _, _ => rfl
    | .on us, m => Aff.congr _ fun v p => update_of_ne (fun c => off v (List.mem_flatMap.2 ⟨_, m, by simpa [radix_vars'] using p⟩) (by simp [c])) ..
  rw [split_iff rfl, zeros_iff (by simpa using pl), List.forall_mem_singleton, Nil, Ask.Hold, and_comm]
  simp only [gates_congr vs, val]; rw [forall₂_and]
  refine and_congr ⟨fun H e he k (hk : k < q.limbs) => ?_, fun H e he => ⟨by simp [rules_zero.1], by simp [rules_zero.2], ?_⟩⟩ (forall₂_congr fun e he => ?_)
  · have := (H _ (he.update (v := Axis.limb q.limbs) (i := k) (by simp; omega))).within _ (by rw [rules_within]; exact .head _)
    simp only [name_cell, each, List.map_cons, lim, vals_cons] at this
    rw [show vals _ (List.map P.ix (List.map _ _)) = _ from same e k] at this; simpa [ask] using this
  · have := H e he (e (Axis.limb q.limbs)) (by have := he (Axis.limb q.limbs); simp [ask] at this ⊢; omega)
    rw [rules_within]; refine List.forall_mem_singleton.2 ?_
    simp only [name_cell, each, List.map_cons, lim, vals_cons]; simpa [ask, each] using this
  · simp only [ask, Ajar, List.forall_mem_append, and_imp]; rw [forall_comm]
    simp [read_leaf, ex_cell, sub_eq_zero]
/-- **A bound under masks and in parts.** -/
theorem room_iff {q : Room} (h : P.fits K q) : (P.rules (K.rules (q.rules i))).Hold W ↔ (P.ask K q).Hold i W :=
  room_of h (by exact decide_eq_true (of_decide_eq_true h).1.2.1) (List.forall_mem_singleton.2 ⟨rfl, by simp [Ajar]⟩)
theorem gated_iff {q : Room} {g} (h : P.fits K q g) :
    (P.rules (K.rules { q.rules i with zero := (q.rules i).zero.map (g * ·) })).Hold W ↔ (P.ask K q [g]).Hold i W :=
  room_of h rfl (List.forall_mem_singleton.2 ⟨rfl, by simp [Ajar, -read_sub, or_iff_not_imp_left]⟩)
theorem rooms_iff {qs : List Room} (h : qs.all (P.fits K ·)) :
    (P.rules (K.rules (.all (qs.map (·.rules i))))).Hold W ↔ ∀ q ∈ qs.map (P.ask K ·), q.Hold i W := by
  have all {l} : (Rules.all l).Hold W ↔ ∀ R ∈ l, R.Hold W := ⟨fun h _ => h.of_all, .all⟩
  simp only [masks_all, rules_all, all, List.forall_mem_map]
  exact forall₂_congr fun q m => room_iff (List.all_eq_true.1 h q m)
end Cutting
/-- No masks. -/
def unmasked : Masks := ⟨[], 1, fun _ => false⟩
theorem sums_unmasked : ∀ a, unmasked.sums a = a
  | .num _ | .leaf .. | .tie .. => rfl
  | .add a b | .mul a b => by simp only [Masks.sums, sums_unmasked a, sums_unmasked b]
  | .sum v a => congrArg _ (sums_unmasked a)
theorem unmasked_iff {P : Cutting} {R : Rules} (h : R.bits = []) : (P.rules R).Hold W ↔ (P.rules (unmasked.rules R)).Hold W := by
  have p (a) : Cutting.plain unmasked a := by cases a <;> first | rfl | (refine decide_eq_true ?_; unfold Masks.head; split <;> rfl)
  have k a e : Spec.prime ∣ (P.ex (unmasked.rule a)).val W e ↔ Spec.prime ∣ (P.ex a).val W e := by
    rw [Cutting.rule_plain (p a), Cutting.cast_nil, Cutting.live_zero, sums_unmasked, Cutting.cast_nil]
    simp [Ajar, Cutting.gates, unmasked, Masks.find, show (1 : Spec.Ex) = .num 1 from rfl]
  refine forall₂_congr fun e he => ⟨fun H => ⟨?_, by simp [Cutting.rules_zero.2, Masks.rules, h], ?_⟩, fun H => ⟨?_, by simp [Cutting.rules_zero.2, h], ?_⟩⟩
  all_goals first | simpa [Cutting.rules_zero.1, Masks.rules, k] using H.zero | simpa [Cutting.rules_within, Masks.rules] using H.within
end Readable.Direct.Once
