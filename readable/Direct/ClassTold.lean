-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Rules that hold of all words in their ranges. -/
import Direct.ClassBlock
import KL.ModelBlankOk
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec
open KL (Var Env Ok)
open KL.Nemotron (each)
open KL.Ints (eight is pow2)
local notation "𝔽" => Direct.F
abbrev Item := Nm × List KL.Spec.Ix × ℤ × ℤ
abbrev Item.Holds (q : Item) : KL.Spec.World → Prop := Rules.Hold { within := [q] }
variable {W : KL.Spec.World} {x : Worded} {place : String} {j : ℕ}
theorem hold_all {l} : (Rules.all l).Hold W ↔ ∀ R ∈ l, R.Hold W := ⟨fun h _ => h.of_all, .all⟩
theorem hold_iff {R : Rules} (b : R.bits = []) : R.Hold W ↔ (∀ a ∈ R.zero, ∀ e, Ok e → (a.val W e : 𝔽) = 0) ∧ ∀ q ∈ R.within, Item.Holds q W :=
  ⟨fun h => ⟨fun a m e he => Cutting.cast_nil.1 ((h e he).zero a m), fun q m e he => ⟨nofun, nofun, List.forall_mem_singleton.2 ((h e he).within q m)⟩⟩,
    fun h e he => ⟨fun a m => Cutting.cast_nil.2 (h.1 a m e he), by simp [b], fun q m => (h.2 q m e he).within q (.head _)⟩⟩
/-- Tensors of words by key, with the ends of their names and their shapes. -/
def flats (x : Worded) : List (String × String × List ℕ) := x.arrays.flatMap (fun q => q.2.map fun key => (x.lead ++ "words/" ++ key, key, q.1)) ++
  x.short.map (fun key => (x.lead ++ "ints/" ++ key, key, [1])) ++ x.long.flatMap fun key => ["/low", "/high"].map fun part => (x.lead ++ "ints/" ++ key ++ part, key ++ part, [1])
theorem mem_flats {q} (m : q ∈ flats x) : (q.1, .flat s!"{place}/{x.family}/{q.2.1}" q.2.2) ∈ x.readings place := by
  simp only [flats, List.mem_append, List.mem_flatMap, List.mem_map] at m
  obtain (⟨_, a, _, b, rfl⟩ | ⟨_, a, rfl⟩) | ⟨_, a, _, b, rfl⟩ := m
  exacts [Worded.array a b, Worded.one a (.tail _ (.head _)), Worded.two a (by simp [toString, String.append_assoc] at b ⊢; rcases b with rfl | rfl <;> simp)]
theorem range_named {family key : String} (h : backwards family = [family]) : wordRange s!"{place}/{family}/{key}" = wordRange s!"{""}/{family}/{key}" ∨ backwards key = ["high"] := by
  have n s : backwards s ≠ [] := by simp [backwards, cutAt, List.splitOnP_ne_nil]
  simp only [wordRange, toString, backwards_append, h]
  obtain ⟨p, l, e⟩ := List.exists_cons_of_ne_nil (n place); obtain ⟨k, u, e'⟩ := List.exists_cons_of_ne_nil (n key)
  rw [e, e', show backwards "" = [""] from rfl]
  have three a b c l : bitsOf (a :: b :: c :: l) = bitsOf [a] := by unfold bitsOf; rw [if_neg (by simp), if_neg (by simp)]; rfl
  rcases u with _ | ⟨_, _ | ⟨_, _ | _⟩⟩
  · by_cases c : k = "high" <;> simp [three, c]
  all_goals simp [three]
def wordItem (x : Worded) (q : Item) : Bool := ∃ y ∈ flats x, y.1 = q.1.key ∧ (backwards x.family = [x.family] ∧ backwards y.2.1 ≠ ["high"]) ∧
  wordRange s!"{""}/{x.family}/{y.2.1}" = q.2.2 ∧ (-2 ^ 126 ≤ q.2.2.1 ∧ q.2.2.2 ≤ 2 ^ 126) ∧ y.2.2 = q.2.1.map (·.top + 1)
def toldAs (lead : String) (j : ℕ) (q : String × ℕ) : Rules :=
  let at' (key : String) (bits : ℕ) : Item := (⟨.weight, j, key⟩, [.on [⟨0, 90⟩]], 0, 2 ^ bits - 1); let name := lead ++ "ints/" ++ q.1
  let x := KL.Ints.weight j (lead ++ "words/" ++ q.1) (each [eight]); let raw := KL.Menu.word j
  if q.2 ≤ 48 then { zero := [x - is eight 0 * raw name], within := [at' name q.2] }
  else { zero := [x - is eight 0 * (raw (name ++ "/low") + pow2 48 * raw (name ++ "/high"))], within := [at' (name ++ "/low") 48, at' (name ++ "/high") (q.2 - 48)] }
/-- A bound that follows from a range. -/
def copyItem (q : Ask) (range : ℤ × ℤ) : Option Item := match q.a with
  | .add (.leaf n ixs) (.num m) => if 0 ≤ range.1 + m ∧ range.2 + m < 128 ^ q.limbs then some (n, ixs, range) else none | _ => none
theorem copy_met {q range y} (k : copyItem q range = some y) (h : y.Holds W) : q.Met W := fun e he _ => by
  unfold copyItem at *; split at * <;> simp_all only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq]
  obtain ⟨_, rfl⟩ := ‹_ ∧ _›; have := (h e he).within _ (.head _)
  exact ⟨_, by simp only [KL.Spec.Ex.val] at *; omega, by simp only [KL.Spec.Ex.val] at *; omega, rfl⟩
theorem copies_met {qs : List Ask} (ranges) {l : List Item} (e : qs.zipWith copyItem ranges = l.map some) (n : qs.length = ranges.length) (h : ∀ y ∈ l, y.Holds W) :
    ∀ q ∈ qs, q.Met W := by
  induction qs generalizing ranges l with
  | nil => nofun
  | cons q qs ih =>
    obtain _ | ⟨r, ranges⟩ := ranges; · cases n
    obtain _ | ⟨y, l⟩ := l; · cases e
    obtain ⟨a, b⟩ := List.cons.inj e
    exact List.forall_mem_cons.2 ⟨copy_met a (h _ (.head _)), ih _ b (Nat.succ.inj n) fun y m => h y (.tail _ m)⟩
/-- The two bounds of a range that is spelled in limbs. -/
def rangeRooms (j : ℕ) (r : Range) : List Room := let w := KL.Spec.Ex.leaf ⟨.weight, j, r.key⟩ (each r.axes)
  [⟨r.key ++ "/limbs0", r.axes, r.limbs, w - .num r.least⟩, ⟨r.key ++ "/limbs1", r.axes, r.limbs, .num r.most - w⟩]
theorem range_rules {r : Range} (p : r.limbs ≠ 0) : r.rules j = .all ((rangeRooms j r).map (·.rules j)) := if_neg p
theorem range_asks {P : Cutting} {K r n ixs} (e : P.ex (.leaf ⟨.weight, j, r.key⟩ (each r.axes)) = .leaf n ixs) (s : Small W)
    (t : (r.limbs ≤ 17 ∧ r.most - r.least < 128 ^ r.limbs ∧ r.least ≤ 0 ∧ 0 ≤ r.most : Bool)) (dead : ∀ e, Ok e → ¬Ajar (P.gates K r.axes) W e → W n (vals e ixs) = 0) :
    (∀ q ∈ (rangeRooms j r).map (P.ask K ·), q.Met W) ↔ Item.Holds (n, ixs, r.least, r.most) W := by
  obtain ⟨few, fit, a, b⟩ := of_decide_eq_true t
  have : (128 : ℤ) ^ r.limbs ≤ 128 ^ 17 := pow_le_pow_right₀ (by norm_num) few
  have w : Item.Holds (n, ixs, r.least, r.most) W ↔ ∀ e, Ok e → r.least ≤ W n (vals e ixs) ∧ W n (vals e ixs) ≤ r.most :=
    forall₂_congr fun e _ => ⟨fun h => h.within _ (.head _), fun h => ⟨nofun, nofun, List.forall_mem_singleton.2 h⟩⟩
  simp only [rangeRooms, List.map, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Ask.Met, Cutting.ask, List.nil_append,
    Cutting.read_sub, Cutting.read_leaf, Cutting.read_num, e, Ex.val_sub, Ex.val_leaf, Ex.val_num, Int.cast_sub, ← forall_and, w,
    between_iff fit (a.trans b) few, among_small (s ..) (show -2 ^ 126 ≤ r.least by omega) (show r.most ≤ 2 ^ 126 by omega)]
  exact forall₂_congr fun e he => ⟨fun h => by by_cases o : Ajar (P.gates K r.axes) W e; exacts [h o, dead e he o ▸ ⟨a, b⟩], fun h _ => h⟩
def gatedAsks (P : Cutting) (K : Masks) (g : KL.Spec.Ex) (qs : List Room) : List Ask := qs.map fun q => P.ask K { q with a := g * q.a }
theorem switched_iff {P : Cutting} {K g} {qs : List Room} (h : qs.all fun q => P.fits K { q with a := g * q.a }) :
    (P.rules (K.rules (KL.Sized.switched j g qs))).Hold W ↔ ∀ q ∈ gatedAsks P K g qs, q.Hold j W := by
  simpa only [List.map_map, comp_def, gatedAsks, KL.Sized.switched] using Cutting.rooms_iff (qs := qs.map fun q => { q with a := g * q.a }) (by rwa [List.all_map])
def noughts (P : Cutting) (K : Masks) (l : List (String × KL.Spec.Ex)) : List Ask := l.map fun q => P.nought K q.1 q.2
theorem noughts_iff {P : Cutting} {K} {l : List (String × KL.Spec.Ex)} (h : (l.map (·.2)).all (Cutting.plain K)) :
    (P.rules (K.rules { zero := l.map (·.2) })).Hold W ↔ ∀ q ∈ noughts P K l, q.Met W := by
  simp only [Cutting.zeros_iff h, noughts, List.forall_mem_map]; exact forall₂_congr fun q _ => nil_iff q.1
theorem layers_iff {n} {P : ℕ → Prop} : (∀ j < n + 1, P j) ↔ P 0 ∧ ∀ i < n, P (i + 1) := Nat.forall_lt_succ_left
theorem coherent_block (b) : Coherent (blockData b) := by
  have kinds : ∀ q ∈ blockData b, q.1.kind = .data := by simp [blockData, KL.Ints.boundData]
  have bits : ∀ s ≤ 1, ∀ n ≤ 18, ∀ u ≤ 1, ∀ k ≤ 42, |KL.Ints.cellEnd s n u (k - 1)| ≤ 1 := by decide +kernel
  refine ⟨kinds, (KL.Ends.based_of (W := 0) (by simp [KL.Spec.prime]) (by simp [blockData, KL.Ints.boundData]) (by simp [blockData, KL.Ints.boundData]) ?_).imp fun _ => And.left⟩
  simp only [blockData, KL.Ints.boundData, List.map, List.forall_mem_cons]
  refine ⟨?_, fun l _ => by split_ifs <;> simp, nofun⟩
  rintro _ (_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, ⟨⟩⟩⟩⟩⟩); split_ifs; exacts [by simp, bits _ a _ b _ c _ d]
theorem zeros_cons {P : Cutting} {K : Masks} {a l w} : (P.rules (K.rules { zero := a :: l, within := w })).Hold W ↔
    (P.rules (K.rules { zero := [a] })).Hold W ∧ (P.rules (K.rules { zero := l, within := w })).Hold W := by
  iterate 3 rw [hold_iff (Cutting.rules_zero.2 rfl)]
  simp [Cutting.rules_zero.1, Cutting.rules_within, Masks.rules, and_assoc]
section
variable [KL.Sized.Shape] (P : Cutting) (K : Masks) (i : ℕ) (g : KL.Spec.Ex) (cap : String) (G : List (List ℤ)) (lines : List Var) (key : String) (roots : List Item) (rooms : List Room)
def capRoom : Room := let vs := [KL.Ints.gaugeAxis G.length, KL.Sized.channel]; let y := KL.Ints.held i (key ++ "/ints_gauge") (each (lines ++ vs))
  ⟨key ++ "/limbs0", lines, 7, KL.Ints.wordOf i cap - (y * y).sums vs⟩
/-- Lines under their gauge, their cap, and bounds that read them and roots. -/
def gaugeGroup : Group := ⟨P.key (key ++ "/ints_gauge") :: roots.map (P.key ·.1.key),
  P.rules (K.rules { zero := (KL.Sized.capped i g cap G lines key).zero.take 1, within := roots }), P.ask K (capRoom i cap G lines key) [g] :: rooms.map (P.ask K ·)⟩
variable {P K i g cap G lines key roots rooms}
theorem gauge_iff (h : (P.fits K (capRoom i cap G lines key) g ∧ rooms.all (P.fits K ·) : Bool)) : (gaugeGroup P K i g cap G lines key roots rooms).Hold i W ↔
    (P.rules (K.rules (KL.Sized.capped i g cap G lines key))).Hold W ∧ (P.rules { within := roots }).Hold W ∧ (P.rules (K.rules (.all (rooms.map (·.rules i))))).Hold W := by
  obtain ⟨a, b⟩ := of_decide_eq_true h
  rw [Cutting.rooms_iff b, Group.Hold, gaugeGroup, List.forall_mem_cons, ← Cutting.gated_iff a, Cutting.split_iff rfl]
  refine Iff.trans (by tauto) (and_congr_left' zeros_cons.symm)
end
/-- Bounds in another order. -/
theorem met_perm {qs qs' : List Ask} (h : ((qs.map (·.key)).Nodup ∧ qs.map (·.key) ⊆ qs'.map (·.key) : Bool)) (e : qs'.map (pick qs ·.key) = qs') :
    (∀ q ∈ qs, q.Met W) ↔ ∀ q ∈ qs', q.Met W := by rw [met_keys _ h, List.forall_mem_map, ← List.forall_mem_map (P := (Ask.Met · W)), e]
/-- C reads weights and data. -/
def Steady (D : Data) (C : KL.Spec.World → Prop) : Prop := ∀ U V, Based D U → Twin D U V → C U → C V
section
variable {D : Data} {C C' : KL.Spec.World → Prop}
theorem Steady.iff (h : Steady D C) (b : Based D W) : Somewhere D C W.weights ↔ C W := ⟨fun ⟨U, a, e, c⟩ => h U W a ⟨b, e.symm⟩ c, fun c => ⟨W, b, rfl, c⟩⟩
theorem Steady.and (h : Steady D C) (h' : Steady D C') : Steady D fun W => C W ∧ C' W := fun U V a t => .imp (h U V a t) (h' U V a t)
theorem steady_asks {qs : List Ask} (h : qs.all fun q => (q.a :: q.gates).all (·.reads [] D)) : Steady D fun W => ∀ q ∈ qs, q.Met W := fun U V a t k q m e he o =>
  have z y i := Ex.reads_eq a t.1 t.2 (keys := []) (fun _ x => nomatch x.2) y (List.all_eq_true.1 (List.all_eq_true.1 h q m) y i) he
  z _ (.head _) ▸ k q m e he fun y i => z y (.tail _ i) ▸ o y i
theorem steady_items {l : List Item} (h : l.all (·.1.kind = .weight)) : Steady D fun W => ∀ q ∈ l, q.Holds W := fun U V _ t k ⟨⟨_, i, key⟩, _⟩ m => by
  cases of_decide_eq_true (List.all_eq_true.1 h _ m)
  exact (k _ m).congr rfl (List.forall_mem_singleton.2 (congrFun₂ t.2 i key))
theorem steady_groups {l : List Group} : Steady D fun W => ∀ g ∈ l, g.Some D W := fun _ _ _ t k g m => (k g m).imp fun _ => .imp_left (.imp_right (·.trans t.2.symm))
end
variable [Setting]
/-- W has the words x of this place in layer j. -/
structure Wording (W : KL.Spec.World) (x : Worded) (place : String) (j : ℕ) : Prop where
  (small : Small W) (reads : ∀ q ∈ x.readings place, Reads W ⟨.weight, j, q.1⟩ q.2 ∧ q.2.Kept)
  name : ∀ s, (place ++ s).toList.take 5 ≠ "mask/".toList
variable (h : Wording W x place j)
include h
theorem Wording.items {l : List Item} (t : l.all (wordItem x)) (e : l.map (·.1) = l.map (⟨.weight, j, ·.1.key⟩)) : ∀ q ∈ l, q.Holds W := fun ⟨n, ixs, a, b⟩ m => by
  obtain ⟨y, i, k, ⟨f, g⟩, r, t⟩ := of_decide_eq_true (List.all_eq_true.1 t _ m)
  obtain ⟨u, v⟩ := h.reads _ (mem_flats i)
  rw [k, ← show n = _ from List.map_inj_left.1 e _ m] at u
  exact u.within (v (by simpa only [toString, String.append_assoc] using h.name _)) h.small (((range_named f).resolve_right g).trans r) t
theorem Wording.told {l : List (String × ℕ)} (t : l.all fun q => (if q.2 ≤ 48 then q.1 ∈ x.short else q.1 ∈ x.long) ∧ (toldAs x.lead 0 q).within.all (wordItem x)) :
    ∀ R ∈ l.map (toldAs x.lead j), R.Hold W := List.forall_mem_map.2 fun q m => by
  obtain ⟨a, b⟩ := of_decide_eq_true (List.all_eq_true.1 t q m)
  have one {key name} (m : (key, Reading.flat name [1]) ∈ x.readings place) : (W ⟨.weight, j, key⟩ [0] : 𝔽) = wordOf name 0 :=
    (h.reads _ m).1 [0] (by simp)
  unfold toldAs at b ⊢; split_ifs at a b ⊢ <;> refine (hold_iff rfl).2 ⟨List.forall_mem_singleton.2 fun e he => ?_, h.items b rfl⟩
  · have := (h.reads _ (Worded.one a (.head _))).1 _ (Nat.lt_succ_of_le (he eight))
    simp [KL.Ints.weight, KL.Menu.word, is, this, one (Worded.one a (.tail _ (.head _)))]
  · have := (h.reads _ (Worded.two a (.head _))).1 _ (Nat.lt_succ_of_le (he eight))
    simp [KL.Ints.weight, KL.Menu.word, is, pow2, this, one (Worded.two a (.tail _ (.head _))), one (Worded.two a (.tail _ (.tail _ (.head _))))]; norm_num
omit h
variable [KL.Menu.Depth] {b : Bool} (t : Told W.weights) (s : Small W) (near : b → KL.Menu.Depth.far = false)
include t s near
theorem Told.wording {i} (lt : i < KL.Menu.layers) : Wording W (if b then wideLayer else intsLayer) s!"layer{i}" (i + 1) :=
  ⟨s, fun q m => t.layer lt (by cases b <;> simp_all [layerReadings]), fun s => by simp [toString]⟩
theorem Told.start : Wording W (if b then wideStart else intsStart) "start" 0 :=
  ⟨s, fun q m => t.model (by cases b <;> simp_all [modelReadings]), fun s => by simp⟩
end Readable.Menu.Said
