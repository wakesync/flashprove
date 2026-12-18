-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Scenes, words and tactics for the families ints and wide. -/
import Direct.ClassPieces
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec Scope
open KL (Var Env Ok radix radix_lt val_radix_cons)
open KL.Menu (Depth)
open KL.Nemotron (each)
local notation "𝔽" => Direct.F
open Lean Meta Elab Tactic in
/-- The kernel compares both sides at once. -/
elab "evident" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, a, b) := (← whnfD (← instantiateMVars (← g.getType))).eq? | throwError "no equation"
  if a.hasMVar || b.hasMVar then throwError "open terms in {a} = {b}"
  unless ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) a b) do throwError "not evident: {a} = {b}"
  g.assign (← mkExpectedTypeHint (← mkEqRefl a) (← g.getType))
open Lean Meta Elab Tactic in
/-- Closes a = ?x with the value of a. -/
elab "value" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, a, x) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  let v ← valueOf a
  unless ← isDefEq x v do throwError "another value: {v}"
  g.assign (← mkExpectedTypeHint (← mkEqRefl v) (← mkEq a v))
theorem bits_named {place family key : String} (h : (backwards family = [family] ∧ backwards key = [key] : Bool)) :
    backwards s!"{place}/{family}/{key}" = key :: family :: backwards place ∧ bitsOf (key :: family :: backwards place) = bitsOf [key, family, ""] := by
  obtain ⟨a, b⟩ := of_decide_eq_true h
  have n : backwards place ≠ [] := by simp [backwards, cutAt, List.splitOnP_ne_nil]
  exact ⟨by simp only [toString, backwards_append, a, b]; rfl, by simp [bitsOf, n]; rfl⟩
variable [Setting] {c : Scene} {a : Tensor.V} {us zs gs : List Label} {f : KL.Spec.World → Env → ℤ} {A : Axes}
def listed (Γ : Gating) (vs : List Var) : Dict := Γ.part (vs.map (·.name))
theorem _root_.Readable.Direct.Once.Sees.along (vs : List Var) (h : Sees c a us zs f) (x : c.among (listed c.toGating vs) us = gs)
    (k : ((listed c.toGating vs).map (·.1) = vs ∧ (bare A).Perm (listed c.toGating vs).axes ∧ (bare A).Nodup ∧ gs ⊆ zs : Bool)) :
    Sees c (Tensor.summed.V a A) (offOf (listed c.toGating vs) us) (offOf (listed c.toGating vs) zs) fun W => summed vs fun e => c.gate W gs e * f W e := by
  obtain ⟨e, p, n, d⟩ := of_decide_eq_true k
  have := h.sums _ part_sub n (fun _ => p.mem_iff) (p.nodup_iff.1 n) x d; rwa [show List.map _ (c.part _) = vs from e] at this
theorem _root_.Readable.Direct.Once.Sees.everything (vs : List Var) (h : Sees c a us zs f) (x : c.among (listed c.toGating vs) us = gs)
    (k : (let E := listed c.toGating vs; E.map (·.1) = vs ∧ (offOf E us = [] ∧ E.map (·.1.name, 0) ⊆ us) ∧ E.axes.Nodup ∧ gs ⊆ zs : Bool)) :
    Sees c (everything.V a) [] (offOf (listed c.toGating vs) zs) fun W => summed vs fun e => c.gate W gs e * f W e := by
  obtain ⟨e, p, n, d⟩ := of_decide_eq_true k
  have := h.whole _ part_sub p n x d; rwa [show List.map _ (c.part _) = vs from e] at this
/-- An entry of a variable without masks. -/
theorem _root_.Readable.Direct.Once.Sees.entry (v : Var) {k} (h : Sees c a us zs f)
    (x : ((v, A) ∈ c.D ∧ k ≤ v.top ∧ c.among [(v, [])] ((v.name, 0) :: us) = [] : Bool)) :
    Sees c (Tensor.fix.V a A k) (offOf [(v, [])] us) (offOf [(v, [])] zs) fun W e => f W (update e v k) := by
  obtain ⟨s, le, x⟩ := of_decide_eq_true x
  have u : Unmasked A := fun w m => (c.valid.dict.bare w (List.mem_flatMap.2 ⟨_, s, m⟩)).2
  simpa [Gating.gate] using h.fix v _ (u.bare.symm ▸ s) u.fitted (.inr ⟨u, rfl⟩) ⟨fun _ => id, fun _ => id⟩ le x nofun
/-- Public numbers on variables without masks. -/
theorem sees_numbers (vs : List Var) {values : List ℤ} (k : ((listed c.toGating vs).map (·.1) = vs ∧ A = (listed c.toGating vs).axes : Bool)) :
    Makes (numbers.V A values) (Sees c · (vs.map (·.name, 0)) [] fun _ e => values.getD ((radix vs).val e) 0) := by
  obtain ⟨e, rfl⟩ := of_decide_eq_true k
  refine (makes_numbers' fun v m => let ⟨q, i, j⟩ := List.mem_flatMap.1 m; c.valid.dict.bare v (List.mem_flatMap.2 ⟨q, part_sub i, j⟩)).mono fun y h => ?_
  have := Sees.shown (f := fun _ e => values.getD ((radix vs).val e) 0) _ h.1 part_sub .rfl fun _ _ _ _ _ m => by rw [← Dict.axes, ← (m.radix (E := listed _ vs) part_sub).1, e]
  rwa [← e, List.map_map, e]
theorem sees_marking (vs : List Var) {p} (k : ((listed c.toGating vs).map (·.1) = vs ∧ A = (listed c.toGating vs).axes : Bool)) :
    Makes (marking.V A p) (Sees c · (vs.map (·.name, 0)) [] fun _ e => if p ((radix vs).val e) then 1 else 0) := by
  obtain ⟨e, rfl⟩ := of_decide_eq_true k
  refine (makes_marks fun v m => let ⟨q, i, j⟩ := List.mem_flatMap.1 m; c.valid.dict.bare v (List.mem_flatMap.2 ⟨q, part_sub i, j⟩)).mono fun y h => ?_
  have := Sees.shown (f := fun _ e => if p ((radix vs).val e) then 1 else 0) _ h part_sub .rfl fun _ _ _ _ _ m => by rw [← Dict.axes, ← (m.radix (E := listed _ vs) part_sub).1, e]; simp
  rwa [← e, List.map_map, e]
def envAt : List Var → ℕ → Env
  | [], _ => 0 | v :: vs, n => let k := KL.volume (KL.tops vs); update (envAt vs (n % k)) v (n / k)
omit [Setting] in
theorem envAt_radix {e} (he : Ok e) : ∀ {vs : List Var}, ∀ v ∈ vs, envAt vs ((radix vs).val e) v = e v
  | u :: vs, v, m => by
    have a := radix_lt he vs
    simp only [envAt, val_radix_cons, Nat.mul_add_mod, Nat.mod_eq_of_lt a, Nat.mul_add_div (Nat.zero_lt_of_lt a), Nat.div_eq_of_lt a, add_zero]
    by_cases c : v = u; · simp [c]
    rw [update_of_ne c, envAt_radix he v ((List.mem_cons.1 m).resolve_left c)]
omit [Setting] in
theorem table_is {vs} {values : List ℤ} {φ : List ℕ → ℤ} (t : values = (List.range (KL.volume (KL.tops vs))).map fun n => φ (vs.map (envAt vs n))) {e} (he : Ok e) :
    values.getD ((radix vs).val e) 0 = φ (vs.map e) := by simp [t, radix_lt he vs, List.map_congr_left (envAt_radix he)]
/-- A table is a term that reads no tensor. -/
theorem _root_.Readable.Direct.Once.Sees.as {vs} {φ : ℕ → ℤ} (x : KL.Spec.Ex) (h : Sees c a us zs fun _ e => φ ((radix vs).val e))
    (t : (x.names = [] ∧ x.free ⊆ vs ∧ ∀ n < KL.volume (KL.tops vs), φ n = x.val 0 (envAt vs n) : Bool)) : Sees c a us zs fun W => x.val W :=
  let ⟨p, q, t⟩ := of_decide_eq_true t
  h.congr fun _ W _ e he _ => by rw [t _ (radix_lt he vs), x.val_free fun v m => envAt_radix he v (q m), x.val_congr (W := W) e (by simp [p])]
/-- The variables of these axes. -/
def varsOn (Γ : Gating) (A : Axes) : List Var := ((bare A).filterMap fun a => (Γ.D.find? (a ∈ ·.2)).map (·.1)).eraseDups
section
variable {vs : List Var} {v : Var}
theorem summed_seen (h : Sees c a us zs f) (_ : varsOn c.toGating A = vs) : type_of% (h.along (A := A) (gs := gs) vs) := h.along vs
theorem everything_seen (h : Sees c a us zs f) (_ : (c.part (us.map (·.1)).eraseDups).map (·.1) = vs) : type_of% (h.everything (gs := gs) vs) := h.everything vs
theorem fix_seen {k} (h : Sees c a us zs f) (_ : varsOn c.toGating A = [v]) : type_of% (h.entry (A := A) (k := k) v) := h.entry v
variable [Outline] [Stating] {β} {k : Atom.V → GV β} {R : β → Prop} {C} (e : varsOn c.toGating A = vs)
  (t : ((listed c.toGating vs).map (·.1) = vs ∧ A = (listed c.toGating vs).axes : Bool))
include e t
theorem Adds.numbers {values} (g : ∀ y : Atom.V, (Sees c y (vs.map (·.name, 0)) [] fun _ e => values.getD ((radix vs).val e) 0) → Adds c.N (k y) R C) :
    Adds c.N (StateT.lift (StateT.lift (numbers.V A values)) >>= k) R C := .made (sees_numbers vs t) g
theorem Adds.marking {p} (g : ∀ y : Atom.V, (Sees c y (vs.map (·.name, 0)) [] fun _ e => if p ((radix vs).val e) then 1 else 0) → Adds c.N (k y) R C) :
    Adds c.N (StateT.lift (StateT.lift (marking.V A p)) >>= k) R C := .made (sees_marking vs t) g
end

/-! ## Words of a family at a place -/
/-- They are those of layer j. ixs gives single entries besides and the indices by key. -/
structure Placed (c : Scene) (x : Worded) (place : String) (j : ℕ) (ixs : String → List ℕ × List KL.Spec.Ix) : Prop where
  reads : ∀ θ W, c.N θ W → ∀ q ∈ x.readings place, Reads W ⟨.weight, j, q.1⟩ q.2 ∧ q.2.Kept
  name : ∀ s, (place ++ s).toList.take 5 ≠ "mask/".toList
section
variable [Outline] [Stating] {x place j ixs} (p : Placed c x place j ixs) {m : Scope.V} {β} {k : Tensor.V → GV β} {R : β → Prop} {C : KL.Spec.World → Prop} {key : String} {N : Knows}
include p
theorem Placed.left {E} : Placed (c.and E) x place j ixs := ⟨fun θ W n => p.1 θ W n.1, p.2⟩
theorem Placed.single (t : (m.axesOf key = [] ∧ copied key = false ∧ (backwards x.family = [x.family] ∧ backwards key = [key] : Bool) ∧
      if bitsOf [key, x.family, ""] ≤ 48 then key ∈ x.short else key ∈ x.long : Bool)) (e : (m.place, m.family) = (place, x.family))
    (g : ∀ a, (Sees c a [] [] fun W => (KL.Ints.wordOf j (x.lead ++ "words/" ++ key)).val W) → Adds N (k a) R C) : Adds N (Scope.word.V m key >>= k) R C := by
  obtain ⟨a, b, n, t⟩ := of_decide_eq_true t; obtain ⟨e, e'⟩ := Prod.mk.inj e
  refine .assoc (.made (a ▸ makes_number) fun y h => ?_); rw [if_neg (of_decide_eq_false b)]
  refine g y (h.sees fun θ W o _ _ => Reads.eight ?_ _)
  rw [e, e', partsOf, (bits_named n).1, (bits_named n).2]
  split_ifs at t ⊢; exacts [(p.1 θ W o _ (Worded.one t (.head _))).1, (p.1 θ W o _ (Worded.two t (.head _))).1]
def arrayed (Γ : Gating) (x : Worded) (key : String) (q : List ℕ × List KL.Spec.Ix) (A : Axes) (us : List Label) : Bool := let shape := q.2.map (·.top + 1)
  ((backwards x.family = [x.family] ∧ backwards key = [key] : Bool) ∧ bitsOf [key, x.family, ""] ≤ 48 ∧ shape.prod = volume A ∧ ∃ y ∈ x.arrays, y.1 = shape ∧ key ∈ y.2) ∧
    (spelt Γ q.1 q.2 A (groupsIn Γ q.2) us ∧ (Reading.flat "" shape).counts (bare A) (groupsIn Γ q.2) : Bool)
variable (u : ((ixs key).1 ++ (ixs key).2.flatMap namesIn).map (·, 0) = us) (s : arrayed c.toGating x key (ixs key) (m.axesOf key) us)
  (z : c.Sizes (m.axesOf key) us) (e : (m.place, m.family) = (place, x.family))
include u s z e
theorem Placed.array (t : copied key = false) (g : ∀ a, a.axes = bare (m.axesOf key) →
    (Sees c a us us fun W => (KL.Spec.Ex.leaf ⟨.weight, j, x.lead ++ "words/" ++ key⟩ (ixs key).2).val W) → Adds N (k a) R C) : Adds N (Scope.word.V m key >>= k) R C := by
  obtain ⟨⟨n, le, -, ⟨_, _⟩, y, rfl, i⟩, s⟩ := of_decide_eq_true s; obtain ⟨e, e'⟩ := Prod.mk.inj e
  have := makes_fitted _ _ _ (fun θ W o => (p.1 θ W o _ (Worded.array y i)).1) (((congrArg bitsOf (bits_named n).1).trans (bits_named n).2).trans_le le) s z
  simp only [Reading.file, ← e, ← e'] at this g
  refine .assoc (.made this fun y h => ?_)
  rw [if_neg (of_decide_eq_false t)]; exact g y h.1 h.2
theorem Placed.copied (t : (copied key ∧ us.Nodup : Bool)) (g : ∀ a (E : Tabs 𝔽 → Prop), (Sees (c.and fun θ _ => E θ) a us us
    fun W => (KL.Spec.Ex.leaf ⟨.weight, j, x.lead ++ "words/" ++ key⟩ (ixs key).2).val W) → Adds (c.and fun θ _ => E θ).N (k a) R C) : Adds c.N (Scope.word.V m key >>= k) R C := by
  obtain ⟨⟨n, le, v, ⟨_, _⟩, y, rfl, i⟩, s⟩ := of_decide_eq_true s; obtain ⟨e, e'⟩ := Prod.mk.inj e; obtain ⟨t, d⟩ := of_decide_eq_true t
  exact .copied _ _ _ (fun θ W o => (p.1 θ W o _ (Worded.array y i)).1) (by rw [e, e']; rfl) (((congrArg bitsOf (bits_named n).1).trans (bits_named n).2).trans_le le) s z
    (decide_eq_true ⟨t, u ▸ List.forall_mem_map.2 fun _ _ => rfl⟩) d (fun θ W o => v ▸ (p.1 θ W o _ (Worded.array y i)).2 (by simpa only [toString, String.append_assoc] using p.name _)) g
end

/-! ## Scenes. b tells the family wide from ints. -/
variable (b : Bool)
def cut : Cutting := [if b then ⟨true, ["curve/ends", "head/eye"], 16, "mask/wide/dense", [], [], fun _ => none⟩
  else ⟨false, [], 16, "mask/dense", [(⟨127, 16⟩, ⟨63, 16⟩), (⟨127, 39⟩, ⟨63, 39⟩)], [], fun _ => none⟩]
def kin : String := if b then "wide" else "ints"
def lead : String := if b then "wide/" else ""
def blockData : Data := KL.Ints.boundData.map fun q => ({ q.1 with key := lead b ++ q.1.key }, q.2)
def plainRow (top name : ℕ) (s : String) : Row := { var := ⟨top, name⟩, lead := axis s (top + 1) }
def pairRows (p c : ℕ) (s : String) : List Row := [plainRow 1 p (s ++ "pair"), { var := ⟨63, c⟩, lead := axis (s ++ "c0") 2, post := [axis (s ++ "c1") 32] }]
def modelRow (v : Var) (name : String) (n : ℕ) (post : Axes := []) (mask := name) (key := mask) : Row :=
  { var := v, lead := axis name n, post, mask := some (mask, ⟨.weight, 0, "mask/" ++ key ++ "*"⟩) }
def layerRow (i : ℕ) (v : Var) (name key : String) : Row :=
  { var := v, lead := axis name (v.top + 1), mask := some (s!"layer{i}" ++ ("/" ++ key), ⟨.weight, i + 1, "mask/" ++ key ++ "*"⟩) }
/-- x is the axis of the cards that have the experts. -/
def blockRows (i : ℕ) (x : Axis) : List Row := modelRow ⟨8191, 6⟩ "d0" 16 channelTail :: (if b then
  [modelRow ⟨63, 170⟩ "wide_head0" 32 [axis "head1" 2], modelRow ⟨63, 171⟩ "other_wide_head0" 32 [axis "other_head1" 2] "wide_head0",
    modelRow ⟨63, 16⟩ "wide_group" 64, layerRow i ⟨3, 95⟩ "wide_dense" "wide/dense",
    layerRow i ⟨63, 96⟩ "wide_dense_groups" "wide/dense_groups", plainRow 0 97 "one_query", plainRow 1 20 "head2", plainRow 1 172 "other_head2",
    plainRow 1 21 "partner", plainRow 1 175 "angles", plainRow 7 9 "eight", plainRow 7 176 "wide_rank", plainRow 63 25 "keys_apart"] else
  [modelRow ⟨15, 11⟩ "query" 16, modelRow ⟨31, 12⟩ "head0" 8 [axis "head1" 2, axis "head2" 2],
    { modelRow ⟨63, 16⟩ "routed0_groups" 64 (key := "routed0") with pre := [axis "routed0" 1] },
    layerRow i ⟨3, 95⟩ "n0" "dense", layerRow i ⟨63, 96⟩ "n0_groups" "dense_groups"]) ++
  pairRows 13 14 "" ++ pairRows 63 64 "column_" ++ pairRows 65 66 "inner_" ++ [{ var := ⟨127, 17⟩, lead := axis "n2" 4, post := [axis "n3" 32] },
    plainRow 2 7 "three", plainRow 1 8 "two", plainRow 42 10 "plane42", plainRow 1 60 "side", plainRow 18 61 "cell", plainRow 1 62 "end", plainRow 1 999 "",
    if b then modelRow ⟨255, 173⟩ "wide_expert" 32 [x] else ⟨⟨511, 15⟩, axis "expert0" 16, [axis "expert1" 4], some ("expert0", ⟨.weight, 0, "live/experts"⟩), [x]⟩]
def blockKinds : List String := "block" :: "experts" :: if b then ["q", "k", "o", "down"] else []
def switchRow (place : String) (j : ℕ) (family kind : String) : String × Nm := (s!"{place}/{family}/{kind}", ⟨.weight, j, "mask/" ++ family ++ "/" ++ kind⟩)
/-- The indices of words by key. -/
def blockIxs (spans : ℕ) (key : String) : List ℕ × List KL.Spec.Ix :=
  let plain := without "routed_" key; let g : KL.Spec.Ix := if plain = key then .on [⟨3, 95⟩, ⟨63, 96⟩] else .on [⟨63, 16⟩]
  let H : List Var := if b then [⟨63, 170⟩, ⟨1, 20⟩] else [⟨31, 12⟩]; let Q : List Var := if b then H else ⟨15, 11⟩ :: H; let c : Var := ⟨63, 14⟩
  (if b ∧ key ∈ ["q", "q_reach", "q_length"] then [97] else [],
    if plain = "silu" then g :: each [⟨2, 7⟩, ⟨42, 10⟩] else (([(["q"], Q ++ [c]), (["k"], H ++ [c]), (["o", "q_reach", "q_length"], Q),
      (["k_reach", "k_length", "q_squared", "k_squared", "q_most", "k_most"], H), (["q_weights", "k_weights", "q_least", "k_least"], H ++ [⟨1, 13⟩, c]),
      (["q_together", "k_together"], H ++ [⟨63, 171⟩, ⟨1, 172⟩]), (["join"], H ++ [⟨1, 21⟩]), (["pick"], [⟨1, 175⟩]), (["rule"], [⟨7, 9⟩, ⟨7, 176⟩]),
      (["largest"], [⟨7, 176⟩]), (["far"], [⟨spans - 1, 24⟩, ⟨63, 25⟩])].find? (key ∈ ·.1)).map (each ·.2)).getD [g])
variable [Depth] {b} {i : ℕ} {x : Axis} {more : List Row} {N : Knows} {W : KL.Spec.World}
theorem Told.mask (h : Told W.weights) {key name n grain} (m : (key, name, n, grain) ∈ modelMasks) :
    Reads W ⟨.weight, 0, "mask/" ++ key ++ "*"⟩ (.cycle ("mask/" ++ name) 1 n grain) ∧ Reads W ⟨.weight, 0, "mask/" ++ key⟩ (.flat ("mask/" ++ name) [n]) :=
  have k {q} (i : q ∈ maskReadings modelMasks) : q ∈ modelReadings := by simp only [modelReadings, List.mem_append, i, true_or]
  ⟨(h.model (k (List.mem_flatMap.2 ⟨_, m, .tail _ (.head _)⟩))).1, (h.model (k (List.mem_flatMap.2 ⟨_, m, .head _⟩))).1⟩
theorem Told.mask' (h : Told W.weights) (lt : i < KL.Menu.layers) {key n} (m : (key, n) ∈ layerMasks) : let name := "mask/" ++ (s!"layer{i}" ++ ("/" ++ key))
    Reads W ⟨.weight, i + 1, "mask/" ++ key ++ "*"⟩ (.cycle name 1 n 1) ∧ Reads W ⟨.weight, i + 1, "mask/" ++ key⟩ (.flat name [n]) := by
  have k {q} (j : q ∈ maskReadings (layerMasks.map fun (key, bound) => (key, s!"{s!"layer{i}"}/{key}", bound, 1))) : q ∈ layerReadings s!"layer{i}" := by
    simp only [layerReadings, List.mem_append, j, true_or]
  rw [← String.append_assoc (s₂ := "/")]
  exact ⟨(h.layer lt (k (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, .tail _ (.head _)⟩))).1, (h.layer lt (k (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, .head _⟩))).1⟩
theorem Told.switch (h : Told W.weights) (lt : i < KL.Menu.layers) {family l kind} (m : (family, l) ∈ kinds) (k : kind ∈ l) :
    let s := switchRow s!"layer{i}" (i + 1) family kind; Reads W s.2 (.flat ("mask/" ++ s.1) [1]) :=
  (h.layer lt (by simp only [layerReadings, List.mem_append]; exact .inl (.inl (.inr (List.mem_flatMap.2 ⟨_, m, List.mem_map_of_mem k⟩))))).1
theorem Told.owner (h : Told W.weights) {family} (m : family ∈ ["ints", "super", "wide"]) :
    let s := switchRow "start" 0 family "family"; Reads W s.2 (.flat ("mask/" ++ s.1) [1]) := (h.model (by
  simp only [modelReadings, List.mem_append]; exact .inl (.inl (.inl (.inl (.inr (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem m, .head _⟩))))))).1
theorem Told.number (h : Told W.weights) {key} (m : key ∈ modelNumbers) : Reads W ⟨.weight, 0, "model/" ++ key⟩ (.flat ("model/" ++ key) [1]) :=
  (h.model (by simp only [modelReadings, List.mem_append]; exact .inl (.inl (.inr (List.mem_map_of_mem m))))).1
theorem kinds_kin : ∃ l, (kin b, l) ∈ kinds ∧ blockKinds b ⊆ l := by cases b <;> exact ⟨_, by repeat constructor, by simp [blockKinds]⟩
variable (F : Filing) (lt : i < KL.Menu.layers) (plain : (x.size = 8 ∧ (∀ r ∈ more, r.mask = none) ∧ rowsOk (blockRows b i x ++ more) : Bool))
  (h : ∀ θ W, N θ W → Based (blockData b) W ∧ Told W.weights)
def block : Scene := scene (rows := blockRows b i x ++ more) (sw := (blockKinds b).map (switchRow s!"layer{i}" (i + 1) (kin b))) (N := N)
  (of_decide_eq_true plain).2.2 ⟨List.forall_mem_append.2 ⟨by
      cases b <;> simp [blockRows, pairRows, plainRow, modelRow, layerRow, -String.reduceAppend] <;> repeat' constructorm _ ∧ _
      all_goals first | exact F.model (_, _, _, _) (by repeat constructor) | exact F.layer i lt (_, _) (by repeat constructor),
      by simp +contextual [(of_decide_eq_true plain).2.1]⟩,
    let ⟨_, m, s⟩ := kinds_kin; List.forall_mem_map.2 fun k j => F.switch i lt _ m k (s j)⟩
  fun θ W n => have t := (h θ W n).2; ⟨(h θ W n).1.small, List.forall_mem_append.2 ⟨by
      have e := (of_decide_eq_true plain).1
      cases b <;> simp [blockRows, pairRows, plainRow, modelRow, layerRow, e, -String.reduceAppend] <;> repeat' constructorm _ ∧ _
      all_goals first | exact (t.mask (by repeat constructor)).1 | exact (t.mask' lt (by repeat constructor)).1 | exact (t.model (by simp [modelReadings, axis])).1,
      by simp +contextual [(of_decide_eq_true plain).2.1]⟩,
    let ⟨_, m, s⟩ := kinds_kin; List.forall_mem_map.2 fun k j => t.switch lt m (s j)⟩
theorem block_placed (near : b → Depth.far = false) : Placed (block F lt plain h) (if b then wideLayer else intsLayer) s!"layer{i}" (i + 1) (blockIxs b longest) :=
  ⟨fun θ W n q m => (h θ W n).2.layer lt (by cases b <;> simp_all [layerReadings]), fun s => by simp [toString]⟩
def blockLabels (b : Bool) : List Label := (if b then [170, 170, 170, 170, 171, 173, 170, 170, 170, 170, 95, 96, 16] else [11, 12, 12, 11, 12, 12, 95, 96, 16]).map (·, 0)
section
variable [Outline] [Menu.Reach] (weight : String → Atom.V)
def blockScope (b : Bool) (i : ℕ) : Scope.V := if b then wideScope weight i else intsScope weight i
theorem block_sited {j kind name} (e : (blockKinds b)[j]? = some kind) (n : name = s!"{s!"layer{i}"}/{kin b}/{kind}") :
    Sited (block F lt plain h) name (j + 1) (blockScope weight b i).bounds (blockLabels b) :=
  ⟨by unfold block; exact n ▸ numbered _ _ _ (s := switchRow _ _ _ kind) (by rw [List.getElem?_map, e]; rfl), Gating.Sizes.within (by cases b <;> evident)⟩
theorem block_sites : let m := blockScope weight b i; let c := block F lt plain h
    Sited c m.switch 1 m.bounds (blockLabels b) ∧ Sited c (routed.V m).switch 2 m.bounds (blockLabels b) := by
  constructor <;> refine block_sited F lt plain h weight rfl ?_ <;> cases b <;>
    simp [blockScope, intsScope, wideScope, scope.V, routed.V, intsAxles, wideAxles, kin, toString, String.append_assoc]
end
/-- The masks of a half of layer j, under the switch g. -/
def under (b routed : Bool) (j : ℕ) (g : KL.Spec.Ex) : Masks := if b then KL.Broad.under (if routed then KL.Broad.part j else KL.Broad.whole j) g
  else KL.Sized.under (if routed then KL.Sized.part else KL.Sized.whole j) g
def switchEx (b : Bool) (j : ℕ) (kind : String) : KL.Spec.Ex := if b then KL.Broad.switch j kind else KL.Sized.switch j kind
def switchedAsks (b routed : Bool) (j : ℕ) (kind : String) (qs : List Room) : List Ask := qs.map fun q => (cut b).ask (under b routed j 1) { q with a := switchEx b j kind * q.a }
def halfName (r : Bool) : String := if r then "routed_" else ""
def halfVar (b r : Bool) : Var := ⟨if r then if b then 63 else 127 else 255, 16⟩
def halfLabels (r : Bool) : List Label := if r then [(16, 0)] else [(95, 0), (96, 0)]
def halfKind (r : Bool) : String := if r then "experts" else "block"
def half (r : Bool) (m : Scope.V) : Scope.V := if r then routed.V m else m
def nth (qs : List Ask) (n : ℕ) : Ask := qs.getD n ⟨[], "", [], 0, 0⟩
omit [Setting] [Depth] in
/-- Bounds by their numbers, in any order. -/
theorem met_order {qs : List Ask} (ns : List ℕ) (h : (List.range qs.length ⊆ ns : Bool)) : ns.foldr (fun n p => (nth qs n).Met W ∧ p) True ↔ ∀ q ∈ qs, q.Met W := by
  have : ns.foldr (fun n p => (nth qs n).Met W ∧ p) True ↔ ∀ n ∈ ns, (nth qs n).Met W := by clear h; induction ns <;> simp [*]
  refine this.trans ⟨fun H q m => ?_, fun H n _ => ?_⟩
  · obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem m; simpa [nth, lt] using H n (of_decide_eq_true h (List.mem_range.2 lt))
  unfold nth; rw [List.getD_eq_getElem?_getD]; cases e : qs[n]?; exacts [fun _ _ _ => by simpa using spelled_zero, H _ (List.mem_of_getElem? e)]
/-- The labels of its gates. -/
def gateLabels (Γ : Gating) (q : Ask) : List Label := (q.gates.flatMap factors).map fun
  | .leaf _ [.on [v]] => (v.name, 0) | x => (999, ((List.range 10).find? fun j => (Γ.ex (999, j)).names.map (·.key) = x.names.map (·.key)).getD 0)
theorem Answers.found {c : Scene} {us f q ls} (e : gateLabels c.toGating q = ls) (h : Answers c us f q ls) : Answers c us f q (gateLabels c.toGating q) := e ▸ h

/-! ## Tactics -/
macro "ordered" ns:term:max : tactic => `(tactic| (refine Adds.congr ?_ fun _ _ _ => met_order $ns (by evident); simp only [List.foldr]))
macro "known" : tactic => `(tactic| repeat first | with_reducible assumption | apply Placed.left)
/-- Reads a word, and names what is seen of it. -/
macro "word" h:ident : tactic => `(tactic| ((with_reducible show Adds _ (Scope.word.V _ _ >>= _) _ _); first
  | refine Placed.single (by known) (by evident) (by evident) fun _ $h => ?_
  | (apply Placed.array; known; labels; rotate_left 3; evident; rotate_right 3; evident; evident; evident; intro _ _ $h)
  | (apply Placed.copied; known; labels; evident; evident; evident; evident; intro _ _ $h)))
macro "table" h:ident : tactic => `(tactic| ((with_reducible first | apply Adds.numbers | apply Adds.marking); value; evident; intro _ $h))
/-- As sees, with sums and single entries. The first four lemmas stand in later files. -/
syntax "seen" : tactic
macro_rules | `(tactic| seen) => `(tactic| first
  | ((with_reducible apply $(Lean.mkIdent `Readable.Menu.Said.Wide.power_seen)); seen; evident)
  | ((with_reducible apply $(Lean.mkIdent `Readable.Menu.Said.tidy_seen)); apply Sees.tidy; seen; rfl; rfl)
  | ((with_reducible apply $(Lean.mkIdent `Readable.Menu.Said.rename_seen)); seen; value; evident)
  | ((with_reducible apply $(Lean.mkIdent `Readable.Menu.Said.ones_seen)); seen; evident; value; value; evident; evident)
  | with_reducible first
    | assumption | exact Sees.left (by assumption) | exact Sees.left (Sees.left (by assumption)) | exact Sees.left (Sees.left (Sees.left (by assumption)))
    | exact Sees.left (Sees.left (Sees.left (Sees.left (by assumption)))) | exact Sees.ofNat | exact Sees.natCast | exact Sees.intCast
  | ((with_reducible first | apply Sees.sub | apply Sees.add | apply Sees.mul); seen; seen)
  | ((with_reducible first | apply Sees.pow | apply Sees.neg); seen)
  | ((with_reducible first | apply summed_seen | apply everything_seen); seen; value; value; evident)
  | ((with_reducible apply fix_seen); seen; value; evident))
/-- Both sides are the same number. -/
macro "agree" : tactic => `(tactic| (
  intros; refine congrArg Int.cast ?_
  try simp only [Gating.gate, List.map, List.prod_cons, List.prod_nil, summed]
  spell_out
  simp [KL.Spec.Ex.val, -mul_ite, -ite_mul, update_apply, KL.Aff.val, KL.volume, KL.tops, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff, Readable.Menu.Scope.sums,
    Readable.Menu.Scope.scores, Readable.Menu.Scope.outerLength, Readable.Menu.Scope.innerLength, Readable.Menu.embedded]
  try ring_nf))
/-- The next step is the bound q with the gates ls. The goal on numbers comes first. -/
macro "bound" s:term:max q:term:max ls:term:max : tactic => `(tactic| (
  first | with_reducible apply Adds.next | skip
  first | ((with_reducible show Adds _ (Scope.holds.V _ _) _ _); apply Sited.holds (q := $q) (ls := $ls) (e := ⟨rfl, rfl⟩)) | apply Sited.atMost (q := $q) (ls := $ls)
  (repeat with_reducible apply Sited.left); exact $s; seen; evident
  first | refine Answers.of (by evident) (by evident) ?_ | refine Answers.gated (by evident) (by evident) ?_))
macro "line" s:term:max q:term:max ls:term:max : tactic => `(tactic| (bound $s $q $ls; focus (agree; done)))
macro "answer" : tactic => `(tactic| first | (apply $(Lean.mkIdent `Readable.Menu.Said.Wide.gated_found); value; apply Answers.gated; evident; evident) | (apply Answers.found; value; first | (apply Answers.of; evident; evident) | (apply Answers.gated; evident; evident)))
/-- As bound, which finds the gates. -/
macro "bound'" s:term:max : tactic => `(tactic| (
  first | with_reducible apply Adds.next | skip
  first | ((with_reducible show Adds _ (Scope.holds.V _ _) _ _); apply Sited.holds (e := ⟨rfl, rfl⟩)) | apply Sited.atMost
  (repeat with_reducible apply Sited.left); exact $s; seen; evident; answer))
macro "step" s:term:max : tactic => `(tactic| (bound' $s; focus (agree; done)))
macro "as" h:ident φ:term:max x:term:max : tactic => `(tactic| replace $h := Sees.as (φ := $φ) $x $h (by evident))
end Readable.Menu.Said
