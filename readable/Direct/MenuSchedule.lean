-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The schedule of a class declares the rules of its families with the ends. -/
import Direct.MenuStreams
import Direct.MenuBooks
import KL.MenuTotal
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model List Readable.Menu
open KL.Menu (Depth)
/-- Keys by the step that declares them. The families' follow. -/
def fixedKinds : List (List String) := [markKeys, embedKeys, streamKeys, probeKeys, ["head/input"], headingKeys, turnKeys]
def classTime (L i : ℕ) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 10 * i + 2 | 3 => 10 * i + 6 | 4 => 10 * L + 10 | 5 => 10 * L + 11 | 6 => 10 * L + 12 + i | k + 7 => 10 * (i % 128) + 3 + k
def classRank (L : ℕ) (fs : List KL.Menu.Family) (n : Nm) : ℕ := classTime L n.layer ((fixedKinds ++ fs.map (·.keys)).findIdx (n.key ∈ ·))
theorem rank_fixed {L fs i} (keys : List String) (c) (h : c < 7 ∧ ∀ k ∈ keys, fixedKinds.findIdx (k ∈ ·) = c := by decide +kernel) :
    ∀ k ∈ keys, classRank L fs ⟨.cell, i, k⟩ = classTime L i c := fun k m => by
  rw [classRank, findIdx_append, h.2 k m, if_pos (show c < fixedKinds.length from h.1)]
theorem findIdx_apart {l : List (List String)} (h : l.Pairwise List.Disjoint) {j a k} (e : l[j]? = some a) (m : k ∈ a) : l.findIdx (k ∈ ·) = j := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact (findIdx_eq lt).2 ⟨by simpa, fun i u => by simpa using fun v => pairwise_iff_getElem.1 h i j (u.trans lt) lt u v m⟩
theorem rank_family {L k G} {fs : List KL.Menu.Family} {n : Nm} (h : (fixedKinds.flatten :: fs.map (·.keys)).Pairwise List.Disjoint) (e : fs[k]? = some G) (m : n.key ∈ G.keys) :
    classRank L fs n = 10 * (n.layer % 128) + 3 + k := by
  have : fixedKinds.findIdx (n.key ∈ ·) = 7 := findIdx_eq_length.2 fun a u => decide_eq_false fun v =>
    (pairwise_cons.1 h).1 _ (mem_map_of_mem (mem_of_getElem? e)) (mem_flatten.2 ⟨a, u, v⟩) m
  rw [classRank, findIdx_append, this, if_neg (by decide), findIdx_apart h.of_cons (j := k) (by simp [e]) m]; rfl

variable [Setting] [Booked] [M : Outline] (B : Batch) [Classy B] [Depth] (families : List Family.V) (fs : List KL.Menu.Family) (S : ℕ → Shown')
  (H : Known) (tabs : List Tab)
/-- **The families of the text are these**, and read the embedded tokens under the name source. -/
structure Cast (source : Nm) : Prop where
  (forms : Forall₂ (fun F G => Forms B F G H headByte) families fs) (few : fs.length ≤ 3)
  blocks : ∀ k F, families[k]? = some F → Blocks B F (S k) k H source
  are : ∀ k G, fs[k]? = some G → (S k).Are B G H
  apart : (fixedKinds.flatten :: fs.map (·.keys)).Pairwise List.Disjoint
  (tabs : ∀ G ∈ fs, ∀ i ≤ layers, G.tabs B i ⊆ tabs) (words : ∀ x, H x → PlainWording x) (deep : layers = KL.Menu.layers)
def capSum (f : KL.Menu.Family → Spec.Ex) (W : Spec.World) (e : Env) : ℤ := (fs.map (f · |>.val W e)).sum
/-- What the first k families leave in stream i. -/
def Leaving (k i : ℕ) (s : Menu.Stream.V) (x : Both) : Prop := (∀ j < k, (S j).own i (s.part j) x) ∧
  Tallies B x s.caps (capSum (fs.take k) (·.nowEx B i) x.W) ∧ Tallies B x s.capsLater (capSum (fs.take k) (·.laterEx B i) x.W)
variable {B families fs S H tabs} {source : Nm} {r₀ r : Relation.V} {n₀ ρ i : ℕ} {l : Log} {R : Known} {ps : List Planned.V}
theorem tallies_zero {x} : Tallies B x 0 fun _ => 0 := ⟨(Is.ofNat (k := 0)).on.1, nil_subset _, fun _ m => by cases m; rfl⟩
theorem Going.cast (C : Cast B families fs S H tabs source) (le : i ≤ layers) (h : Going H tabs (classRank layers fs) l (10 * i + 3) R ps)
    {new : Menu.Stream.V} (c : Coded new.table tokens) (zero : new.step = 0 ∧ new.caps = 0 ∧ new.capsLater = 0) (core : Knows H l (new.Core B i))
    {K : ℕ → Known} (known : ∀ k < fs.length, Knows H l (K k)) {m : Menu.Stream.V → Family.V → RV Menu.Stream.V}
    (w : ∀ k F, families[k]? = some F → ∀ into, Coded into.table tokens → (k = 1 → into.step = 0) →
      Writes B (S k) k i (fun x => H x ∧ K k x) into (m into F)) : Since r₀ n₀ l r (families.foldlM m new) fun s l' _ =>
    Going H tabs (classRank layers fs) l' (10 * i + 6) (fun x => R x ∧ ∀ k < fs.length, (S k).rules i x) ps ∧ l ⊆ l' ∧
      (s.table = new.table ∧ s.x = new.x ∧ s.features = new.features) ∧ Knows H l' (Leaving B fs S fs.length i s) := by
  have len := C.forms.length_eq; have few := C.few
  refine (Since.foldlM (fun k s l' => Going H tabs (classRank layers fs) l' (10 * i + 3 + k) (fun x => R x ∧ ∀ j < k, (S j).rules i x) ps ∧ l ⊆ l' ∧
    ((s.table = new.table ∧ s.x = new.x ∧ s.features = new.features) ∧ ∀ j < 3, k ≤ j → s.part j = new.part j) ∧ Knows H l' (Leaving B fs S k i s))
    ⟨h.congr le_rfl fun _ => (and_iff_left nofun).symm, fun _ => id, ⟨⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩,
      fun x _ => ⟨nofun, zero.2.1 ▸ tallies_zero, zero.2.2 ▸ tallies_zero⟩⟩ ?_).mono fun _ _ _ ⟨a, b, c, d⟩ => ⟨len ▸ a.congr (by omega) fun _ => .rfl, b, c.1, len ▸ d⟩
  rintro k F e s l' r ⟨h, sub, ⟨same, old⟩, left⟩
  have lt : k < fs.length := len ▸ (List.getElem?_eq_some_iff.1 e).1
  have e' := getElem?_eq_getElem lt; have A := C.are k _ e'
  refine (show Since _ _ _ _ (m s F >>= pure) _ from .then'' (w k F e s (same.1 ▸ c) fun u => Sum.inr.inj ((old 1 (by omega) u.le).trans (congrArg _ zero.1)))
    fun s' l₁ _ ⟨⟨within, but⟩, t⟩ => .pure ?_)
  obtain ⟨h, post⟩ := h.tell t (fun x a => ⟨⟨a.1, (known k lt).mono sub x a⟩, by
      have := core.mono sub x a; exact ⟨same.1 ▸ this.code, same.2.1 ▸ this.value, same.2.2 ▸ this.features⟩⟩)
    (fun _ u => C.tabs _ (getElem_mem lt) i le (A.tabs i le u)) ⟨(A.names i le).1, fun n u => have v := (A.names i le).2 n u
      ⟨v.1, by rw [rank_family C.apart e' v.2.2, v.2.1]⟩⟩ le_rfl fun v u => (within v u).takes
  refine ⟨h.congr le_rfl fun _ => by rw [Nat.forall_lt_succ_right, and_assoc], fun _ u => mem_append_left _ (sub u),
    ⟨⟨but.1.1.trans same.1, but.1.2.1.trans same.2.1, but.1.2.2.trans same.2.2⟩, fun j a b => (but.2 j a (by omega)).trans (old j a (by omega))⟩, fun x a => ?_⟩
  obtain ⟨own, now, later⟩ := left.more x a; obtain ⟨mine, caps⟩ := post x a
  rw [(A.caps i le).1, (A.caps i le).2] at caps
  have more f : capSum (fs.take (k + 1)) f x.W = fun e => capSum (fs.take k) f x.W e + (f fs[k]).val x.W e := funext fun _ => by
    simp only [capSum, take_add_one, e', Option.toList, map_append, sum_append, map_singleton, sum_singleton]
  exact ⟨Nat.forall_lt_succ_right.2 ⟨fun j u => but.2 j (by omega) u.ne ▸ own j u, mine⟩, more _ ▸ (caps _).1 now, more _ ▸ (caps _).2 later⟩

variable [Orderly] [Fact Sane] [Hybrid.Bounds] [Menu.Reach] {E : Menu.Ends.V} {Q : Seating.V} {N : Ending} {G : Output.V → Prop} {T : Output.V → Tabs F → Arrays → Prop}
include B in
theorem Does.layerShapes : Does (declared.V i) fun _ l => l = [] := still_quiet.does.mono fun _ _ => And.left
include B in
theorem Does.reads {L : List ℕ} : Does (L.mapM fun i => declared.V i >>= fun ys => ys.flatMapM fun y => Readable.weight.V y.name >>= fun w => Pure.pure w.reads)
    fun _ l => ∀ v ∈ l, ∃ w, v = .weight w := by
  have (ys : List Model.Shape) : Does (ys.flatMapM fun y => Readable.weight.V y.name >>= fun w => Pure.pure w.reads) fun _ l => ∀ v ∈ l, ∃ w, v = .weight w := by
    induction ys with
    | nil => exact .pure nofun
    | cons y ys ih => rw [flatMapM_cons]; exact .assoc (.one .weight fun w _ => .pure_bind (ih.bind fun _ _ p => .pure (by simpa using p)))
  induction L with
  | nil => exact .pure nofun
  | cons y ys ih =>
    rw [mapM_cons]
    exact .assoc (Does.layerShapes.bind fun _ _ e => (this _).bind fun _ _ p => ih.bind fun _ _ q => .pure (by simpa [e, or_imp, forall_and] using ⟨p, q⟩))
variable (B fs S N) in
/-- What the text says of layer j. -/
def LayerLaid (j : ℕ) (x : Both) : Prop := ((StreamLaid B fs j x ∧ ∀ k < fs.length, (S k).rules j x) ∧ ∀ i, j = i + 1 → x.Zero (skipping B i)) ∧
  (N.S.probeRules j).Hold x.W ∧ N.view j x
variable (B fs S H tabs N) in
/-- Behind i layers. -/
structure Through (l₀ : Log) (P R : Known) (i : ℕ) (s : Menu.Stream.V) (sums : Grid.V) (ps : List Planned.V) (l : Log) : Prop where
  going : Going H tabs (classRank layers fs) l (10 * i + 7) (fun x => R x ∧ ∀ j ≤ i, LayerLaid B fs S N j x) ps
  (since : l₀ ⊆ l) (none : outputs ps = []) (coded : Coded s.table tokens) (fit : N.sums sums)
  knows : Knows H l fun x => P x ∧ s.Core B i x ∧ Leaving B fs S fs.length i s x ∧ N.summed i sums x
variable (C : Cast B families fs S H tabs N.source) (D : Ended E Q B N H G T headByte ((KL.Menu.body fs).cappedEx B))
include C D
theorem Through.next {β l₀ P s sums w} {live : Tensor.V} {f : _ → _ → RV β} {S'} (h : Through B fs S H tabs N l₀ P R i s sums ps l) (lt : i < layers) (kept : N.kept w)
    (held : ∀ x, P x → N.held w x) (e : live = w.2) (go : ∀ s' u l r, Through B fs S H tabs N l₀ P R (i + 1) s' u ps l → Since r₀ n₀ l r (f s' u) S') :
    Since r₀ n₀ l r (do
      let next ← families.foldlM (fun a m => m.block i s a) (← newStream.V families s!"layer{i}")
      let m ← StateT.lift (view.V s!"layer{i}" "all" "identity")
      rule.V (Grid.field.V next.table "code" - Grid.field.V s.table "code") m.tokens []
      f next (← Menu.probe.V E live (i + 1) next.x (s.capsLater + next.caps) (some sums))) S' := by
  obtain ⟨h, since, none, coded, fit, k⟩ := h; subst e
  refine .then'' (.newStream C.words (i + 1) C.forms) fun new l₁ _ ⟨⟨c, ⟨b, _, _, old⟩, zero⟩, t⟩ => ?_
  obtain ⟨h, core⟩ := h.declared t (fun _ => And.left) (nil_subset _) (rank_fixed _ 2) (by simp only [classTime]; omega)
  refine (h.cast C lt c zero core (K := fun j x => s.Core B i x ∧ (S j).own i (s.part j) x) (fun j u x a => have v := (k.more x a).2; ⟨v.1, v.2.1.1 j u⟩)
    fun j F e into a b => (C.blocks j F e).block i lt s into coded a b).bind fun next l₂ _ ⟨h, sub, same, left⟩ => ?_
  replace core : Knows H l₂ (next.Core B (i + 1)) := fun x a =>
    have := core.mono sub x a; ⟨same.1 ▸ this.code, same.2.1 ▸ this.value, same.2.2 ▸ this.features⟩
  rw [← same.1] at c; rw [← same.2.1] at b old; rw [append_subset] at sub; replace k := k.mono sub.1
  refine .made makes_view fun _ ⟨e, _⟩ => .then'' .ruled fun _ _ _ ⟨e', _⟩ => ?_
  subst e e'
  replace h := h.rules (.skipping C.words (C.deep ▸ lt) coded c) (fun x a => ⟨a.1, (k x a).2.1, core x a⟩) (by simp [Event.closing, Event.due])
  refine .past (D.probe (i + 1) lt w next.x _ _ kept b ⟨by simp, by simpa⟩) (mem_append_left _ (sub.2 old)) (fun _ => id) fun u l₃ _ ⟨fit, t⟩ => ?_
  obtain ⟨h, done⟩ := h.declared t (fun x a => by
    obtain ⟨p, -, ⟨-, -, later⟩, q⟩ := k.more x a; have now := (left.more x a).2.1; have := later.1.add' now.1 ⟨later.2.2, now.2.2⟩
    exact ⟨⟨a.1, held x p⟩, (core.more x a).value, ⟨this.1.congr fun _ _ _ _ => by simp [capSum, KL.Menu.body, Function.comp_def, sum_map_add, add_comm],
      fun _ m => (mem_add.1 m).elim (later.2.1 ·) (now.2.1 ·), this.2⟩, by simpa⟩) (nil_subset _) (rank_fixed _ 3) le_rfl
  refine go _ _ _ _ ⟨h.congr le_rfl fun x => ?_, fun _ m => by simp [sub.1 (since m)], none, c, fit,
    fun x a => ⟨(k.more.more x a).1, core.more.more x a, left.more.more x a, done x a⟩⟩
  simp only [← Nat.lt_succ_iff, Nat.forall_lt_succ_right (n := i + 1), LayerLaid, and_assoc, Nat.add_right_cancel_iff, forall_eq']
variable (N G T) in
/-- The outputs behind j turns. -/
def SentBy (j : ℕ) (os : List Output.V) (x : Both) : Prop :=
  (∀ o ∈ os, G o) ∧ ((∀ o ∈ os, T o x.θ x.own) ↔ N.S.unveilRule.Hold x.W ∧ ∀ i < j, ∀ z ∈ N.S.telling i, x.Zero z)
variable (B fs S N) in
def AllLaid (x : Both) : Prop := (((((N.first x ∧ N.embeds x) ∧ N.refusal x) ∧ ∀ j ≤ layers, LayerLaid B fs S N j x) ∧ x.Zero (headInputRule B fs)) ∧ N.last x) ∧
  ∀ j < N.S.turns, (turnCore N.S j).Hold x.W
variable (E Q) in
/-- The schedule behind the verdict's bits. -/
def turning (X : Marked.V) (z : Heading) (s : Menu.Stream.V) (U : Menu.Timetable.V) (roots : List (List Table.V)) : RV (List (List Table.V) × List Planned.V) := do
  let ends := (← StateT.get).tables.filter fun t => ofLayers.V [t.toGrid.table] = []
  let real ← StateT.lift (marking.V embeddingLines fun _ => true)
  let y ← forIn E.turns (U, [z.reveal E]) fun q y => do
    let a ← judge.V (M := E.outline) Q X embeddingLines 32 11 z.next z.chosen z.logit z.allClear real q.1 q.2
    pure (.yield (← Menu.Timetable.stage.V y.1 (ends.map (·.toGrid) ++ s.tables) [] (y.2 ++ a.2.2), []))
  let last (U : Menu.Timetable.V) : RV (List (List Table.V) × List Planned.V) := do
    let a ← take.V ((← StateT.get).tables.map (·.toGrid)) U.oracles
    StateT.lift (V.require (decide ((← StateT.get).rules.isEmpty ∧ a.1.all (·.toGrid.table.hashed))))
    pure (roots, U.stages ++ [⟨a.1, a.2, [], [], U.oracles, []⟩])
  if E.turns.length = 1 then last (← Menu.Timetable.stage.V { y.1 with unused := [] } [] [] []) else last y.1
theorem Going.turning {X z s U roots} (heads : N.S.headTabs ⊆ tabs) (h : Going H tabs (classRank layers fs) l (10 * layers + 12) R U.stages) (none : outputs U.stages = [])
    (fit : N.fit X) (k : Knows H l fun x => N.heads X z x ∧ G (z.reveal E) ∧ (T (z.reveal E) x.θ x.own ↔ N.S.unveilRule.Hold x.W)) :
    Since r₀ n₀ l r (turning E Q X z s U roots) fun y l' r => (r.tables = [] ∧ r.rules = #[]) ∧ (y.1 = roots ∧ l ⊆ l') ∧
      (∃ ρ, Going H tabs (classRank layers fs) l' ρ (fun x => R x ∧ ∀ j < N.S.turns, (turnCore N.S j).Hold x.W) y.2) ∧
      Knows H l' (SentBy N G T N.S.turns (outputs y.2)) := by
  obtain ⟨some, turns, bare⟩ := D.turns
  refine .get (.made (makes_marking bare) fun real hr => ?_)
  refine (Since.forIn (fun j y l' _ => Going H tabs (classRank layers fs) l' (10 * layers + 12 + j) (fun x => R x ∧ ∀ i < j, (turnCore N.S i).Hold x.W) y.1.stages ∧
      l ⊆ l' ∧ (0 < j → y.2 = []) ∧ Knows H l' (SentBy N G T j (outputs y.1.stages ++ y.2)))
    ⟨h.congr le_rfl fun _ => (and_iff_left nofun).symm, fun _ => id, nofun, fun x a => by simpa [SentBy, none] using (k x a).2⟩ ?_).bind ?_
  · rintro j _ hj ⟨U, os⟩ l' r ⟨h, s, -, sent⟩
    rw [turns] at hj; obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hj; simp only [length_map, length_range, getElem_map, getElem_range] at lt ⊢
    refine .then'' (D.turn j lt X z real fit hr) fun a l₁ _ t => ?_
    obtain ⟨h, new⟩ := h.declared t (fun x a => ⟨a.1, (k.mono s x a).1⟩) heads (rank_fixed _ 6) le_rfl
    refine h.stage.bind fun U' l₂ _ ⟨⟨s', o⟩, h⟩ => .pure ⟨_, rfl, h.congr le_rfl fun _ => by rw [Nat.forall_lt_succ_right, and_assoc],
      fun _ m => s' (mem_append_left _ (s m)), fun _ => rfl, fun x a => ?_⟩
    have p := sent.more.mono s' x a; have q := new.mono s' x a
    rw [SentBy, append_nil, o, ← append_assoc]
    exact ⟨forall_mem_append.2 ⟨p.1, q.1⟩, forall_mem_append.trans (by rw [p.2, q.2, Nat.forall_lt_succ_right, and_assoc])⟩
  rintro ⟨U, os⟩ l₁ r ⟨h, s, e, sent⟩
  rw [show E.turns.length = N.S.turns by simp [turns]] at h e sent; obtain rfl : os = [] := e some; rw [append_nil] at sent
  have last {U : Menu.Timetable.V} {l' r} (s : l ⊆ l') (sent : Knows H l' (SentBy N G T N.S.turns (outputs U.stages)))
      (h : Going H tabs (classRank layers fs) l' (10 * layers + 12 + N.S.turns) (fun x => R x ∧ ∀ i < N.S.turns, (turnCore N.S i).Hold x.W) U.stages) :
      Since r₀ n₀ l' r (do
        let a ← take.V ((← StateT.get).tables.map (·.toGrid)) U.oracles
        StateT.lift (V.require (decide ((← StateT.get).rules.isEmpty ∧ a.1.all (·.toGrid.table.hashed))))
        pure (roots, U.stages ++ [⟨a.1, a.2, [], [], U.oracles, []⟩])) fun y l' r => (r.tables = [] ∧ r.rules = #[]) ∧ (y.1 = roots ∧ l ⊆ l') ∧
        (∃ ρ, Going H tabs (classRank layers fs) l' ρ (fun x => R x ∧ ∀ j < N.S.turns, (turnCore N.S j).Hold x.W) y.2) ∧
        Knows H l' (SentBy N G T N.S.turns (outputs y.2)) :=
    .get <| .takeAll fun y _ e => .get <| .made .require fun _ p => .pure ⟨⟨e, Array.isEmpty_iff.1 (of_decide_eq_true p).1⟩,
      ⟨rfl, fun _ m => mem_append_left _ (s m)⟩, ⟨_, h.take (p := ⟨_, _, _, _, _, _⟩) rfl fun _ m => (not_mem_nil m).elim⟩, by simpa [outputs] using sent.more⟩
  dsimp only; split
  · exact (Going.stage (T := { U with unused := [] }) h).bind fun _ _ _ ⟨⟨s', o⟩, h⟩ => last (fun _ m => s' (s m)) (by rw [o, append_nil]; exact sent.mono s') h
  · exact last s sent h
/-- **The schedule** declares the rules and tables, and leaves nothing open. -/
theorem Since.classSchedule {oracles} (heads : N.S.headTabs ⊆ tabs) : Since r₀ n₀ [] r₀ (Menu.schedule.V families Q E oracles) fun y l r =>
    (r.tables = [] ∧ r.rules = #[]) ∧ (∀ t ∈ y.1.flatten, ∃ p ts, .hashed p ts ∈ l ∧ t ∈ ts) ∧
      (∃ ρ, Going H tabs (classRank layers fs) l ρ (AllLaid B fs S N) y.2) ∧ Knows H l (SentBy N G T N.S.turns (outputs y.2)) := by
  unfold Menu.schedule.V
  refine .then'' D.marks fun X l _ ⟨fit, t⟩ => .then'' .takeUnhashed fun lasting _ _ ⟨e, _⟩ => ?_
  obtain ⟨h, kX⟩ := Going.declared (tabs := tabs) (rank := classRank layers fs) (ρ := 0) (ps := [])
    ⟨⟨_, .nil, nodup_nil, nofun⟩, ⟨⟨rfl, rfl⟩, nofun⟩, nofun⟩ t (fun _ => And.left) (nil_subset _) (rank_fixed _ 0) le_rfl
  subst e; replace h := h.hashed (among := fun _ => true) (ts := lasting); replace kX := kX.more (l' := [.hashed (fun _ => true) lasting])
  have one : Event.hashed (fun _ => true) lasting ∈ [] ++ l ++ [.hashed (fun _ => true) lasting] := by simp
  generalize [] ++ l ++ _ = l at h kX one ⊢
  have regroup {β l r S'} {f : Atom.V → Atom.V → Atom.V → RV β} (h : Since r₀ n₀ l r (embedding E X >>= fun y => f y.1.1 y.1.2 y.2) S') :
    Since r₀ n₀ l r (weight.V "head/lines" >>= fun head => StateT.lift (marking.V (channels.take 1) fun _ => true) >>= fun live =>
      weight.V "embedding/lines" >>= fun w => lines.V (M := E.outline) "embedded" X.hot w >>= fun y => StateT.lift (E.storedBack y) >>= fun z => f head live z) S' := h
  refine regroup (.then'' (D.embeds X fit) fun (w, y) l₁ _ ⟨kept, t⟩ => ?_)
  obtain ⟨h, kE⟩ := h.declared t (fun x a => ⟨a.1, kX x a⟩) (nil_subset _) (rank_fixed _ 1) le_rfl
  refine .then'' (.newStream C.words 0 C.forms) fun new l₂ _ ⟨⟨c, ⟨b, _, _, old⟩, zero⟩, t⟩ => ?_
  obtain ⟨h, core⟩ := h.declared t (fun _ => And.left) (nil_subset _) (rank_fixed _ 2) le_rfl
  refine (h.cast C zero_le c zero core (fun _ _ x a => (kE.more x a).2) fun j F e into a b => (C.blocks j F e).start y into a b).bind
    fun s l₃ _ ⟨h, sub, same, left⟩ => ?_
  replace core : Knows H l₃ (s.Core B 0) := fun x a => have := core.mono sub x a; ⟨same.1 ▸ this.code, same.2.1 ▸ this.value, same.2.2 ▸ this.features⟩
  rw [← same.1] at c; rw [← same.2.1] at b old
  have kP : Knows H l₃ fun x => N.marked X x ∧ N.held w x := fun x a => ⟨kX.more.more.mono sub x a, (kE.more.mono sub x a).1⟩
  replace one := sub (mem_append_left _ (mem_append_left _ one)); replace old := sub (mem_append_right _ old); clear sub kX kE t
  refine .then'' (P := fun _ l => l = refusals E s.table) (Does.forIn (fun done _ l => l = refusals { E with refused := done } s.table) rfl
    fun _ _ _ _ _ _ e => .one .ruled fun _ _ => .pure ⟨_, rfl, by simp [e, refusals]⟩) fun _ _ _ e => .then'' .takeUnhashed fun first _ _ ⟨e', _⟩ => ?_
  subst e e'
  replace h := (h.rules (D.refused _ c) (fun x a => ⟨a.1, (core x a).code⟩) (forall_mem_map.2 fun _ _ => ⟨rfl, rfl⟩)).hashed (among := fun _ => true) (ts := first)
  refine .past (D.probe 0 zero_le w s.x _ _ kept b ⟨by simp, nofun⟩) (mem_append_left _ (mem_append_left _ old)) (fun _ => id) fun sums l₄ _ ⟨fits, t⟩ => ?_
  obtain ⟨h, kS⟩ := h.declared t (fun x a => have now := (left.more.more x a).2.1; ⟨⟨a.1, (kP.more.more x a).2⟩, (core.more.more x a).value,
    ⟨now.1.congr fun _ _ _ _ => by simp [capSum, KL.Menu.body, Function.comp_def], now.2⟩, nofun⟩) (nil_subset _) (rank_fixed _ 3) le_rfl
  refine .then'' .weight fun g _ _ ⟨e, _⟩ => .then'' .reads fun read l₅ _ ws => ?_
  subst e; replace h := (h.weights (forall_mem_singleton.2 ⟨g, rfl⟩)).weights ws
  refine (Since.forIn (fun i (y : Menu.Stream.V × Grid.V × Menu.Timetable.V) l _ => Through B fs S H tabs N [.hashed (fun _ => true) lasting, .hashed (fun _ => true) first]
      (fun x => N.marked X x ∧ N.held w x) (fun x => (N.first x ∧ N.embeds x) ∧ N.refusal x) (min i layers) y.1 y.2.1 y.2.2.stages l) ?_ ?_).bind ?_
  · refine ⟨h.congr le_rfl fun x => ?_, by simp [one], rfl, c, fits, fun x a => ⟨kP.more.more.more.more.more x a, core.more.more.more.more.more x a,
      left.more.more.more.more.more x a, kS.more.more x a⟩⟩
    simp only [Nat.zero_min, Nat.le_zero, forall_eq, LayerLaid, true_and, Nat.zero_ne_add_one, false_imp_iff, implies_true, and_true]; tauto
  · rintro i _ hi ⟨s, sums, U⟩ l r h
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi; simp only [length_range, getElem_range] at lt ⊢
    have staged {l₀ P R j s sums l r far coming} (h : Through B fs S H tabs N l₀ P R j s sums U.stages l) : Since r₀ n₀ l r
        (Menu.Timetable.stage.V U (sums :: s.tables) coming [] >>= fun U => Menu.Timetable.farStages.V U far E.pieces >>= fun U => Pure.pure (ForInStep.yield (s, sums, U)))
        fun o l _ => ∃ y, o = .yield y ∧ Through B fs S H tabs N l₀ P R j y.1 y.2.1 y.2.2.stages l :=
      h.going.stage.bind fun _ _ _ ⟨⟨a, b⟩, g⟩ => g.farStages.bind fun _ _ _ ⟨⟨c, d⟩, g⟩ => .pure ⟨_, rfl, g, fun _ m => c (a (h.since m)),
        by rw [d, b, h.none]; rfl, h.coded, h.fit, (h.knows.mono a).mono c⟩
    refine .get ?_; split
    · rw [min_eq_left (by omega)] at h; rw [min_eq_left (by omega)]
      exact h.next C D ‹_› kept (fun _ => And.right) rfl fun _ _ _ _ h => staged h
    · rw [min_eq_right (by omega)] at h; rw [min_eq_right (by omega)]; exact staged h
  clear h kP core left kS t old one c b same zero fits ws
  rintro ⟨s, sums, U⟩ l r h
  rw [length_range, min_eq_right (Nat.le_succ _)] at h; obtain ⟨h, since, none, c, fits, k⟩ := h
  refine .made makes_headInputs fun _ e => ?_
  subst e
  refine Since.assoc' (.then'' (.headInput C.words C.forms c) fun y l₁ _ ⟨b, t⟩ => ?_)
  rw [← C.deep] at t
  obtain ⟨h, kI⟩ := h.declared t (fun x a => ⟨a.1, (k x a).2.1.code.1⟩) (nil_subset _) (rank_fixed _ 4) (by simp only [classTime]; omega)
  change Since _ _ _ _ (heading E Q X w.1 (headByte :: channels) y sums >>= fun z => turning E Q X z s U [lasting, first]) _
  refine .then'' (D.heading X w y sums fit kept b fits) fun z l₂ _ t => ?_
  obtain ⟨h, kH⟩ := h.declared t (fun x a => have p := k.more x a; ⟨⟨a.1, p.1⟩, C.deep ▸ kI x a, p.2.2.2⟩) (nil_subset _) (rank_fixed _ 5) le_rfl
  refine (h.turning C D heads none fit kH).mono fun y l' _ ⟨a, ⟨e, s⟩, b⟩ => ⟨a, fun t m => ?_, b⟩
  have := fun v m => s (mem_append_left _ (mem_append_left _ (@since v m)))
  rw [e, flatten_cons, flatten_singleton, mem_append] at m
  exact m.elim (⟨_, _, this _ (.head _), ·⟩) (⟨_, _, this _ (.tail _ (.head _)), ·⟩)
omit C D in
variable (B fs) in
/-- The rules of streams and families. -/
def Middle (x : Both) : Prop := (∀ z ∈ KL.Menu.headRules fs B, x.Zero z) ∧
  ∀ i ≤ KL.Menu.layers, (KL.Menu.streamRules fs B i).Hold x.W ∧ ∀ G ∈ fs, (G.rules B i).Hold x.W
omit C D in
variable (B fs) in
/-- Codes are 0 past the live channels, and the families keep their promises. -/
def Pledged (x : Both) : Prop := ∀ i ≤ KL.Menu.layers, (let c := KL.Menu.stream B i; let a := Spec.Ex.leaf c.table (.on [⟨13, 94⟩] :: c.ixs)
  x.Zero (a - a * KL.Menu.wide.on)) ∧ ∀ G ∈ fs, (G.promised B i).Hold x.W
omit C D in
theorem Pledged.of {x} (p : ((KL.Menu.honest fs).promised B).Hold x.W) : Pledged B fs x := fun i le => have lt := mem_range.2 (Nat.lt_succ_of_le le)
  ⟨fun _ o => (p.of_all (.head _) _ o).zero _ (mem_append_left _ (mem_map_of_mem lt)), fun _ m => p.of_all (.tail _ (mem_flatMap.2 ⟨i, lt, mem_map_of_mem m⟩))⟩
omit D in
theorem Cast.sound {x} (k : H x) (h : (∀ j ≤ layers, LayerLaid B fs S N j x) ∧ x.Zero (headInputRule B fs)) : Middle B fs x := by
  have w := C.words x k; have d := (head_defined w).2 h.2; have V := Dict.valid (byteDict ++ onChannels B)
  refine ⟨forall_mem_cons.2 ⟨h.2, forall_mem_cons.2 ⟨d.dead V fun η e m i => ?_, forall_mem_singleton.2 (d.dead V fun η e m i => ?_)⟩⟩, fun i le => ?_⟩
  · obtain ⟨-, b, c⟩ := head_vals w m; rw [b, if_pos (c.1 i).2]
  · obtain ⟨a, -, c⟩ := head_vals w m; rw [a, if_pos (c.1 i).1]
  obtain ⟨⟨⟨⟨⟨a, -⟩, b, c⟩, own⟩, skip⟩, -⟩ := h.1 i (C.deep ▸ le); have V := Dict.valid (onChannels B); have g := wide_val (B := B) w [] nofun
  refine ⟨(x.hold_iff _).2 ⟨forall_mem_append.2 ⟨forall_mem_cons.2 ⟨b, forall_mem_cons.2 ⟨c, forall_mem_singleton.2
    (((defined_iff V g).2 b).dead V fun η e m u => (g η e m).trans (if_pos u))⟩⟩, ?_⟩, forall_mem_singleton.2 a, nofun⟩, fun G m => ?_⟩
  · cases i; exacts [nofun, forall_mem_singleton.2 (skip _ rfl)]
  · obtain ⟨j, lt, rfl⟩ := getElem_of_mem m; exact (C.are j _ (getElem?_eq_getElem lt)).sound i (C.deep ▸ le) x k (own j lt)
omit D in
theorem Cast.honest {x} (k : H x) (h : Middle B fs x) (p : Pledged B fs x) {j} (le : j ≤ layers) :
    (StreamLaid B fs j x ∧ ∀ k < fs.length, (S k).rules j x) ∧ ∀ i, j = i + 1 → x.Zero (skipping B i) := by
  replace p := p j (C.deep ▸ le)
  obtain ⟨a, b⟩ := h.2 j (C.deep ▸ le); obtain ⟨z, bits, -⟩ := (x.hold_iff _).1 a
  refine ⟨⟨⟨⟨bits _ (.head _), fun η e m d i u => ?_⟩, z _ (.head _), z _ (.tail _ (.head _))⟩, fun i u => (C.are i _ (getElem?_eq_getElem u)).honest j le x k
    (b _ (getElem_mem u)) (p.2 _ (getElem_mem u))⟩, by rintro i rfl; exact z _ (mem_append_right _ (.head _))⟩
  have o : Ok (Function.update e ⟨13, 94⟩ i) := m.ok.update (by simp; omega)
  have := p.1 _ o
  have g := (wide_val (C.words x k) [] nofun η e m).trans (if_neg d)
  rw [Ex.val_sub, Ex.val_mul, show KL.Menu.wide.on.val x.W _ = KL.Menu.wide.on.val x.W e by simp [KL.Menu.Mask.on, KL.Menu.wide], g, mul_zero, sub_zero,
    show Spec.Ex.val x.W _ _ = (KL.Menu.stream B j).bits x.W e i by simp [KL.Menu.stream, Batch.token, Cell.bits, Batch.card, Batch.slot]] at this
  exact zero_of_small this (by have := x.small (KL.Menu.stream B j).table (i :: vals e (KL.Menu.stream B j).ixs); have := abs_nonneg ((KL.Menu.stream B j).bits x.W e i); unfold Cell.bits at *; omega)
/-- **In the form that the batch takes**, for a branch b with the rules of the ends N.S. Its body has those of the middle and those that move tensors. -/
theorem classSchedulesBy {b : Spec.Branch} {promised oracles} (same : b.tabs = tabs ∧ b.rules = N.S.rules) (heads : N.S.headTabs ⊆ tabs)
    (base : ∀ x x' : Both, (∀ k, k.kind ≠ .cell → x'.W k = x.W k) → H x → H x') (known : ∀ x : Both, Based b.data x.W → Booked.worded x.W → H x)
    (sound : ∀ x, H x → Middle B fs x → N.back x ∧ N.there x ∧ (∀ i ≤ layers, N.view i x) → (N.S.body.rules N.S.toBatch).Hold x.W)
    (honest : ∀ x, H x → (N.S.body.rules N.S.toBatch).Hold x.W → promised.Hold x.W → (Middle B fs x ∧ Pledged B fs x) ∧
      (N.back x ∧ N.there x ∧ ∀ i ≤ layers, N.view i x) ∧ N.refusal x) :
    ClassSchedulesBy G T b promised (Menu.schedule.V families Q E oracles) := fun r n e shaped low => by
  obtain ⟨ticks, probes, parts⟩ := D.parts
  have core (x : Both) : (coreRules N.S).Hold x.W ↔ (N.S.body.rules N.S.toBatch).Hold x.W ∧ N.first x ∧
      x.Zero (N.S.stored embedded [.on [N.S.channel]] - N.S.atToken (N.S.weight "embedding/lines")) ∧ (∀ j ≤ layers, (N.S.probeRules j).Hold x.W) ∧
      ((N.S.hotRules N.S.cut "next0" "next1" "next2" "next3").Hold x.W ∧ x.Zero (N.S.stored (Ends.Model.cell "own_line") [.on [N.S.input]] - N.S.atNext N.S.headLine) ∧
      (reportRules N.S).Hold x.W) ∧ ∀ j < N.S.turns, (turnCore N.S j).Hold x.W := by
    have : N.S.limitRules.Hold x.W := by simp [Ends.Model.limitRules, Ends.Model.gatherings, ticks, hold_all, x.hold_iff {}]
    simp only [coreRules, Ending.first, Ends.Model.tokenRules, hold_all, forall_mem_append, forall_mem_cons, forall_mem_map, mem_range, this, probes,
      Nat.lt_succ_iff, x.hold_iff { zero := _ }, not_mem_nil, false_imp_iff, implies_true, and_true]
    tauto
  refine (Since.classSchedule C D heads n shaped (.nil le_rfl)).mono fun y _ _ ⟨l, ⟨_, s⟩, done, roots, ⟨_, ⟨names, t, nodup, cells⟩, taken, flat⟩, sent⟩ =>
    ⟨l, s, ⟨H, _, ⟨⟨_, _, s, done⟩, ⟨e.1, e.2, shaped, low⟩, ⟨names, same.1 ▸ t, nodup, fun k m => (cells k m).1⟩, base⟩, taken, fun x d w => ?_⟩, flat, roots⟩
  have k := known x d w; simp only [Rules.known, same.2, parts, core]
  refine ⟨⟨k, fun u ⟨⟨⟨a, b, c, d, e, f⟩, g, _⟩, p⟩ => ?_⟩, fun u => have s := sent x u; ⟨s.1, ?_, fun _ p => s.2.2 p.1.2.2⟩⟩
  · obtain ⟨⟨m, p⟩, ⟨q, r, s⟩, t⟩ := honest x k a (p u)
    exact ⟨⟨⟨⟨⟨⟨b, c, q⟩, t⟩, fun j le => ⟨C.honest k m p le, d j le, s j le⟩⟩, m.1 _ (.head _)⟩, r, e.1, e.2.1, e.2.2, g⟩, f⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨a, b, c⟩, -⟩, d⟩, e⟩, f, g, h, i, j⟩, m⟩, o⟩
    exact ⟨⟨sound x k (C.sound k ⟨d, e⟩) ⟨c, f, fun i le => (d i le).2.2⟩, a, b, fun i le => (d i le).2.1, ⟨g, h, i⟩, m⟩, j, s.2.1 o⟩
end Readable.Direct
