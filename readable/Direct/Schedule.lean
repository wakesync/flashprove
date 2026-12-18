-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch declare the rules of the model with its ends. -/
import Direct.Timetable
import KL.EveryGiven
import Mathlib.Data.Nat.Nth
import Direct.Block
import Direct.Head
import Direct.HeadTold
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model List
open Ends.Model (cell)
variable [Setting]
/-- Keys by the step that declares them. -/
def kinds : List (List String) := [markKeys, ["q/sum", "k/sum", "v/sum", "row_top", "o/back", "queries", "keys", "q", "k", "v",
    "heads", "scores", "coarse", "fine",
  "P", "o", "o/value", "mix", "o/rest"], ["safeguard/sums"], ["safeguard/limits"], ["next0", "next1", "next2",
    "next3"], ["own_line"],
  ["safeguard/hits", "safeguard/clear", "safeguard/earlier", "safeguard/answer", "safeguard/named"], ["score", "noise", "margins",
    "noise#stored"],
  ["safeguard/acted", "safeguard/verdict"], ["embedded"], Every.tileKeys ++ Every.lineKeys]
def sitesTo : ℕ → Sites | 0 => [(0, 0)] | i + 1 => sitesTo i ++ [(i + 1, 1)] ++ [(i + 1, 0), (i + 1, 2)]
variable [M : Model] (E : Ends.Model)
section
omit [Setting]
variable [Timed]
def timeOf (i : ℕ) : ℕ → ℕ
  | 0 => 0 | 1 => 10 * begun (i - 1) + 11 | 2 => 10 * begun i + 3 | 3 => 10 * Nat.nth (active ·) i + 19 | 4 =>
      10 * begun layers + 20
  | 5 => 10 * begun layers + 21 | 6 => 10 * begun layers + 22 | 7 => 10 * (begun layers + i) + 23 | 8 =>
      10 * (begun layers + E.turns) + 23
  | 9 => 1 | 10 => 10 * begun (i.unpair.1 - 1) + 11 | _ => 10 * begun i + 2
def time (n : Nm) : ℕ := timeOf E n.layer (kinds.findIdx (n.key ∈ ·))
variable {E}
theorem timed (keys : List String) (c i) (h : keys.Nodup ∧ ∀ k ∈ keys, kinds.findIdx (k ∈ ·) = c := by decide +kernel) :
    (keys.map (cell · i)).Nodup ∧ ∀ n ∈ keys.map (cell · i), n.kind = .cell ∧ time E n = timeOf E i c :=
  ⟨h.1.map fun _ _ e => congrArg (·.key) e, forall_mem_map.2 fun k m => ⟨rfl, congrArg _ (h.2 k m)⟩⟩
theorem time_limits {k} (h : active k) : time E (cell "safeguard/limits" (wordsTo k)) = 10 * k + 19 :=
  ((timed [_] 3 _).2 _ mem_cons_self).2.trans (congrArg (10 * · + 19) (Nat.nth_count h))
theorem sitesTo_perm {m k} (le : m ≤ layers) (h : k < begun m ∨ m = layers) :
    ((sitesTo m).filter (stageOf · = k)).Perm ((Ten.sites M.settings).filter (stageOf · = k)) := by
  have all (n) : (sitesTo n).Perm ((0, 0) :: (range n).flatMap fun i => [(i + 1, 0), (i + 1, 1), (i + 1, 2)]) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sitesTo, range_succ, flatMap_append, append_assoc]; exact ih.append (.swap ..)
  refine .trans (.of_eq ?_) ((all layers).filter _)
  obtain lt | rfl := h; swap; · rfl
  generalize layers = n at le ⊢; induction le with
  | refl => rfl
  | step le ih =>
    have := begun_mono.monotone le
    rw [sitesTo, append_assoc, filter_append, ← ih, (filter_eq_nil_iff (l := _ ++ _)).2 (by
      simp [stageOf, begun_succ]; omega), append_nil]
end

variable [Booked] [X : Fit E] (K : Known)
def pledged (B : Batch) : Rules := (Ten.honest M.settings).promised B
/-- The steps that a classifier changes. H is known ahead, and they ask first and last beside the rules of all. -/
structure Watched (Q : Seating.V) (H first last : Known) (fit : Marked.V → Prop) (is : Tensor.V → Known) : Prop where
  base : ∀ x, H x → K x
  marks : Proves H (markRows.V Q) (fun Y => Mannered ∧ (M.terms.prompted.isSome → M.slots % 2 = 0) ∧
    fit Y) (markKeys.map (cell ·)) (fun x =>
    (E.markRules.Hold x.W ∧ E.patternRules.Hold x.W ∧ (E.hotRules E.byCard "token0" "token1" "token2" "token3").Hold x.W) ∧
      first x) (·.Is E)
  report [Mannered] [Headed E] {Y next chosen logit sums} : fit Y → Fields sums sumsFields true → Proves
    (fun x => (H x ∧ Heads E Y next chosen logit x) ∧ Spread x (cell "safeguard/sums" layers) (rowGroups E ++ [[probe]]) sums)
    (report.V Q Y headLines E.low next chosen logit sums) (fun _ => True) (kinds[6].map (cell ·)) (fun x =>
      (reportRules E).Hold x.W)
    fun y x => Is x (rowDict E) y.1 ((E.closing * (1 - E.beaten)).val x.W) ∧ is y.2 x
  verdict [Mannered] {Y excess t} : M.terms.clamps → let all := Ends.Model.gathered (E.rowCell "" 40).ixs E.gatherings
    Proves (fun x => (H x ∧ Y.Is E x) ∧ is excess x ∧ Is x (rowDict E) (Grid.field.V t "value") (all.val x.W))
      (verdict.V Q Y excess t) (fun _ => True)
      (kinds[8].map (cell ·)) (fun x => (Ends.Model.lay (E.rowCell "safeguard/acted" 40) 117
        (all - 1 + Ends.Model.power 116)).Hold x.W ∧ last x)
      fun y x => ∃ number, y = Q.telling * Tensor.fix.V number (position.diff Q.apart) 0 ∧ Is x (rowDict E) number (toldAt E x.W)
theorem watched [Guarded] {Q L} (rowed : ∀ x, K x → Rowed E L x.W) (seated : Seated E Q L) (p : M.terms.prompted = none) :
    Watched E K Q K (fun _ => True)
    (fun x => (Behind.verdict E E.flag E.excess).Hold x.W) (fun Y => 0 < E.patterns ∧ Y.found.length = 2 ∧ Y.fromLater = none)
    fun a x => Is x ((E.flag, [Model.bit]) :: rowDict E) a ((E.excess - actedEx E).val x.W) where
  base _ := id
  marks := Does.mono (.markRows seated p) fun _ _ h => ⟨⟨h.1.1, by simp [p], h.1.2⟩, h.2.1, h.2.2.mono rowed .rfl (by
    simp) fun _ => id⟩
  report a b := (Does.report seated p a b).mono fun _ _ h =>
    ⟨trivial, h.1, h.2.mono (fun _ a => ⟨⟨rowed _ a.1.1, a.1.2⟩, a.2⟩) .rfl (fun _ _ => .rfl) fun _ => id⟩
  verdict a := (Does.verdict seated p a).mono fun _ _ h =>
    ⟨trivial, h.1.2, (plain_eq (E := E) p).2.2.2 ▸ h.2.mono (fun _ a => ⟨⟨rowed _ a.1.1, a.1.2⟩, a.2⟩) .rfl (fun _ _ =>
      .rfl) fun _ => id⟩
variable (H : Known)
/-- All rules but those on the holders' own arrays. -/
def core (first last : Known) (x : Both) : Prop := Rules.known (coreRules E) (pledged E.toBatch) x ∧ (first x ∧ last x) ∧
  ∀ j < E.turns, clientSlots ≤ E.first j → x.Zero (E.picked j E.closing * leadEx E j)
/-- One output for each turn of the head on clients' slots, and the bits. -/
def SentOutputs (Q : Seating.V) (l : Log) (outputs : List Output.V) : Prop := ∃ (_ : Mannered) (_ : Headed E), ∃ scored bits,
  outputs = scored ++ [⟨"reveal", 0, slot, [], [("verdict", 0, bits)]⟩] ∧
  Forall₂ (fun j o => Knows H l (Scored E j Q.rows o)) ((range E.turns).filter (E.first · < clientSlots)) scored ∧
  Knows H l fun x => ∃ number, bits = Q.telling * Tensor.fix.V number (position.diff Q.apart) 0 ∧
    Is x (rowDict E) number (toldAt E x.W)
variable [Timed] (rules heads : ℕ → Rules) (out : ℕ → Spec.Ex)
/-- The model's layers have these rules, of which attention has heads and leaves out. K is known of the public tensors. -/
structure LayerRules : Prop where
  (ok : M.settings.ok) (size : 0 < layers) (flat : M.turned = false) (ticks : M.terms.clamps → Ticks E) (data : ∀ x, K x →
    Based E.data x.W)
  order : ∀ i ≤ layers, ∀ k, k = 0 ∨ k = 2 ∧ 0 < i → Timed.order (i, k) = laidOrder Ten.channels (siteWidth i k) M.rows
  headed : Mannered → dims.used = dims.tokens → M.settings.width ≤ 24 ∧ 512 ∣ dims.lines ∧
    largestDivisor (dims.lines / 256) 20 ≠ 16 → Headed E
  (all : E.body.rules E.toBatch = .all ((range (layers + 1)).map rules)) (zero : rules 0 = @Ten.layer M.settings E.toBatch 0 .far)
  succ : ∀ i < layers, ∀ W, (rules (i + 1)).Hold W ↔ (heads (i + 1)).Hold W ∧ (tailRulesOn E.toBatch (i + 1) (out (i + 1))).Hold W
  tabs : @Ten.tables M.settings E.toBatch 0 .far ⊆ E.branch.tabs ∧ ∀ i < layers, tailTabs E.toBatch (i + 1) ⊆ E.branch.tabs
  capped : E.body.cappedEx E.toBatch 0 = 0 ∧ ∀ i < layers, E.body.cappedEx E.toBatch (i + 1) =
    (M.settings.outer i).capped E.toBatch i
  tail : ∀ i < layers, ∀ name stream A, LayerBooked name (i + 1) (M.settings.block (i + 1)) →
    Does (layer.V name (M.settings.block (i + 1)) stream A) (Layered E.toBatch (i + 1) K (out (i + 1)) stream A)
/-- What attention declares behind i layers. -/
def Attending (i : ℕ) (stream : Stream.V) (A : Attended.V) (l : Log) : Prop := (∃ names tabs,
    Tells (fun x => K x ∧ stream.Is E.toBatch i (M.settings.outer i) x) l names (Rules.known (heads (i + 1)) (keptWhole E.toBatch
      (i + 1))) tabs
      (fun x => Is x (queryDict E.toBatch) A.o ((out (i + 1)).val x.W)) ∧
    tabs ⊆ E.branch.tabs ∧ names.Nodup ∧ ∀ n ∈ names, n.kind = .cell ∧ time E n = 10 * begun i + 11) ∧
  A.ahead = Timed.ahead i ∧ (∀ t ∈ A.hashed ++ A.behind.flatMap (·.tables), Idle l t) ∧
    ∃ keys c, CountsAt E.toBatch l (i + 1) 1 keys c ∧ Clamps l c ∧
    ∀ j, ∃ ts, tablesAt A.closings j = ts ++ (if j = A.ahead + 2 then [keys] else []) ∧ ∀ t ∈ ts, Idle l t
def part (i : ℕ) (x : Both) : Prop := ((rules i).Hold x.W ∧
  (0 < i → x.honest → (Ten.promised M.settings E.toBatch i).Hold x.W)) ∧ (E.probeRules i).Hold x.W
variable {E K rules heads out} in
theorem LayerRules.part (S : LayerRules E K rules heads out) {i x} (lt : i < layers) : part E rules (i + 1) x ↔
    (Rules.known (heads (i + 1)) (keptWhole E.toBatch (i + 1)) x ∧
      Rules.known (tailRulesOn E.toBatch (i + 1) (out (i + 1))) (tailWhole E.toBatch (i + 1)) x) ∧
        (E.probeRules (i + 1)).Hold x.W := by
  have : (Ten.promised M.settings E.toBatch (i + 1)).Hold x.W ↔ (keptWhole E.toBatch (i + 1)).Hold x.W ∧
    (tailWhole E.toBatch (i + 1)).Hold x.W := by
    simp only [Both.hold_iff, Ten.promised, keptWhole, tailWhole, keptNeuron, forall_mem_cons, not_mem_nil, false_imp_iff,
      implies_true]; tauto
  simp only [Direct.part, S.succ i lt, Rules.known, this, i.succ_pos, true_imp_iff]; tauto
def firstPart (first : Known) (x : Both) : Prop := ((E.markRules.Hold x.W ∧ E.patternRules.Hold x.W ∧
  (E.hotRules E.byCard "token0" "token1" "token2" "token3").Hold x.W) ∧ first x) ∧
    x.Zero (E.stored embedded [.on [E.channel]] - E.atToken (E.weight "embedding/lines"))
variable {E K rules heads out} in
theorem LayerRules.core (S : LayerRules E K rules heads out) (ticks : E.ticks ≠ 0) {first last x} : ((((((firstPart E first x ∧
    ∀ j ≤ layers, Direct.part E rules j x) ∧
    (E.hotRules E.cut "next0" "next1" "next2" "next3").Hold x.W) ∧
    x.Zero (E.stored (cell "own_line") [.on [E.input]] - E.atNext E.headLine)) ∧ (reportRules E).Hold x.W) ∧
    ∀ i < E.turns, (turnCore E i).Hold x.W ∧ (clientSlots ≤ E.first i → x.Zero (E.picked i E.closing * leadEx E i))) ∧
    (Ends.Model.lay (E.rowCell "safeguard/acted" 40) 117 (Ends.Model.gathered
      (E.rowCell "" 40).ixs E.gatherings - 1 + Ends.Model.power 116)).Hold x.W ∧
    last x) ∧ (∀ j < E.ticks, limit E j x) ↔ Direct.core E first last x := by
  have words := gatherings_eq (E := E)
  have parts : (∀ j ≤ layers, Direct.part E rules j x) ↔ Rules.known (E.body.rules E.toBatch) (pledged E.toBatch) x ∧
    ∀ j < layers + 1, (E.probeRules j).Hold x.W := by
    simp only [Direct.part, forall₂_and, Nat.lt_succ_iff, Rules.known, pledged, Ten.honest, S.all, hold_all,
      forall_mem_map, mem_range]
    exact and_congr_left' (and_congr_right' ⟨fun a b j c => a _ c j.succ_pos b, fun a j b c d => by
      cases j; exacts [absurd c (lt_irrefl 0), a d _ b]⟩)
  simp only [parts, Direct.core, firstPart, limit, Ends.Model.tokenRules, coreRules, Ends.Model.limitRules, Rules.known,
    forall_mem_append, hold_all, forall_mem_cons,
    forall_mem_map, mem_range, ticks, words, x.hold_iff { zero := _, bits :=
      _ }, not_mem_nil, false_imp_iff, implies_true, and_true, Agrees.probes,
    Nat.succ_ne_zero, if_false, forall₂_and]
  exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b, c⟩, d⟩, e⟩, ⟨f, g⟩, h⟩, i⟩, j⟩, k⟩, l, m⟩, n, o⟩, p, q⟩ =>
    ⟨⟨⟨⟨⟨f, ⟨c, i, e, j⟩, a, b, k, n, q, p⟩, h⟩, l⟩, g⟩, ⟨d, o⟩, m⟩,
    fun ⟨⟨⟨⟨⟨f, ⟨c, i, e, j⟩, a, b, k, n, q, p⟩, h⟩, l⟩, g⟩, ⟨d, o⟩, m⟩ =>
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b, c⟩, d⟩, e⟩, ⟨f, g⟩, h⟩, i⟩, j⟩, k⟩, l, m⟩, n, o⟩, p, q⟩⟩
omit [Setting] [Timed] in
theorem layerBooked (book : ∀ q ∈ booking, Booked.has q.1 q.2.1 q.2.2) {i} (lt : i < layers) :
    LayerBooked s!"layer{i}" (i + 1) (M.settings.block (i + 1)) :=
  fun _ m => book _ (booked_layer (by have : i < M.settings.layers.size := lt; simp [Ten.Settings.block, this]) m)
omit [Timed] in
theorem Since.verdict {β r₀ n₀ l r Q X a t R} {f : _ → RV β} (h : r.clamps = [] → Since r₀ n₀ l r (verdict.V Q X a t >>= f) R) :
    Since r₀ n₀ l r (verdict.V Q X a t >>= f) R := by
  by_cases e : r.clamps = []; · exact h e
  unfold Model.verdict.V; exact .assoc (.get (.assoc (.made .require fun _ p => absurd (List.isEmpty_iff.1 p) e)))
/-- Behind i layers. -/
structure Passed (P R : Known) (i : ℕ) (stream : Stream.V) (sums : Grid.V) (T : Timetable.V) (l : Log) (r : Relation.V) :
    Prop where
  between : BetweenTurns E H E.branch.tabs (time E) l r.clamps T (begun i) (10 * begun i + 10) (fun x => R x ∧
    ∀ j ≤ i, part E rules j x) T.waiting (sitesTo i)
  none : T.stages.flatMap (·.outputs) = []
  knows : Knows H l fun x => P x ∧ stream.Is E.toBatch i (M.settings.outer i) x ∧
    Spread x (cell "safeguard/sums" i) (rowGroups E ++ [[probe]]) sums
  (axes : stream.x.axes = tokens ++ channels) (fields : Fields sums sumsFields true)
  idle : ∀ u ∈ stream.hashed ++ [sums], Idle l u
variable {E K H rules heads out} {Q : Seating.V} {attend atOnce r₀ n₀}
theorem BetweenTurns.ahead {tabs R i a T l} {r : Relation.V} (on : Ticks E) (lt : i < layers) (e : a = Timed.ahead i) :
    let qs := sitesTo i ++ [(i + 1, 1)]
    BetweenTurns E H tabs (time E) l r.clamps T (begun i) (10 * begun i + 12) R T.waiting qs → T.stages.flatMap (·.outputs) = [] →
    Since r₀ n₀ l r (forIn (range a) T fun _ T => return .yield (← Timetable.stage.V T [] [])) fun U l' s =>
      (l ⊆ l' ∧ U.stages.flatMap (·.outputs) = []) ∧ let k := begun i + Timed.ahead i
        BetweenTurns E H tabs (time E) l' s.clamps U k (10 * k + 12) R U.waiting qs := fun h none => by
  subst e; have next := begun_succ (n := i)
  refine (Since.forIn (fun j U l' s => (l ⊆ l' ∧ U.stages.flatMap (·.outputs) = []) ∧ BetweenTurns E H tabs (time E) l' s.clamps U
    (begun i + j) (10 * (begun i + j) + 12) R U.waiting (sitesTo i ++ [(i + 1, 1)])) ⟨⟨fun _ => id, none⟩, h⟩
    fun j _ hj U l' s ⟨⟨a, o⟩, h⟩ => ?_).mono fun _ _ _ h => by rwa [length_range] at h
  have : j < Timed.ahead i := by simpa using (List.getElem?_eq_some_iff.1 hj).1
  have p := sitesTo_perm (m := i + 1) (k := begun i + j) lt (.inl (by omega))
  rw [sitesTo, filter_append, (filter_eq_nil_iff (l := [_, _])).2 (by simp [stageOf]; omega), append_nil] at p
  exact ((h.beside (.of (qs := []) rfl .nil)).stage on (by omega) time_limits (append_nil _ ▸ p)).bind fun _ _ _ ⟨⟨a', o'⟩, h⟩ =>
    .pure ⟨_, rfl, ⟨fun _ m => a' (a m), by simp [o', o]⟩, by rw [append_nil] at h; exact h.congr (by omega) fun _ => .rfl⟩
theorem BetweenTurns.behinds {tabs rank R k ρ qs T l₀ l} {r : Relation.V} {ys : List Closing.V}
    (h : BetweenTurns E H tabs rank l r.clamps T k ρ R T.waiting qs) (s : l₀ ⊆ l) (idle : ∀ t ∈ ys.flatMap (·.tables), Idle l₀ t)
    (none : T.stages.flatMap (·.outputs) = []) :
    Since r₀ n₀ l r (forIn ys T fun x T => return .yield (← Timetable.stage.V { T with waiting :=
      x :: T.waiting } [] [])) fun U l' r =>
      (l₀ ⊆ l' ∧ U.stages.flatMap (·.outputs) = []) ∧ BetweenTurns E H tabs rank l' r.clamps U k ρ R U.waiting qs :=
  .forIn (fun _ => _) ⟨⟨s, none⟩, h⟩ fun _ y hy _ _ _ ⟨⟨s, o⟩, h⟩ => (h.behind fun t m =>
    (idle t (mem_flatMap.2 ⟨y, mem_of_getElem? hy, m⟩)).mono
    s).bind fun _ _ _ ⟨⟨a, o'⟩, h⟩ => .pure ⟨_, rfl, ⟨fun _ m => a (s m), o'.trans o⟩, h⟩
theorem Passed.next [Guarded] [Mannered] {β P R i stream sums T l r name S'} {m : RV Attended.V} {f : _ → _ → _ → RV β}
    (h : Passed E H rules P R i stream sums T l r) (S : LayerRules E K rules heads out) (base : ∀ x, H x → K x) (on :
      Ticks E) (lt : i < layers)
    (A : Does m (Attending E K heads out i stream)) (b : LayerBooked name (i + 1) (M.settings.block (i + 1)))
    (go : ∀ s u U l r, Passed E H rules P R (i + 1) s u U l r → Since r₀ n₀ l r (f s u U) S') : Since r₀ n₀ l r (do
      let A ← m; let apart ← takeUnhashed.V (·.table.id ∈ A.apart.map (·.table.id))
      let T ← forIn (range A.ahead) { T with waiting := beside.V T.waiting A.closings, lasting := T.lasting ++ apart } fun _ T =>
        return .yield (← Timetable.stage.V T [] [])
      let y ← layer.V name (M.settings.block (i + 1)) stream A
      let more ← probed.V (i + 1) y.1.x stream.capped sums
      let T ← Timetable.stage.V T (y.2.modifyLast (· ++ ⟨[sums], []⟩)) []
      f y.1 more (← forIn A.behind T fun x T => return .yield (← Timetable.stage.V { T with waiting :=
        x :: T.waiting } [] []))) S' := by
  obtain ⟨h, none, k, -, F, idle⟩ := h; have next := begun_succ (n := i)
  refine .then' A fun A l₁ r ⟨⟨_, _, t, tabs, named⟩, a₁, idle₁, keys, c, site, C, closes⟩ e => ?_
  obtain ⟨h, kA⟩ := h.tell t (fun x a => ⟨base x a.1, (k x a).2.1⟩) tabs named (by omega) C e site.only
  have s₁ : l₁ ⊆ l ++ l₁ := subset_append_right ..
  replace h := h.beside (w' := A.closings) (ps := [(i + 1, 1)]) fun j => by
    obtain ⟨ts, u, v⟩ := closes j; rw [u, ← nil_append (filter ..)]; refine (Tagged.idles fun t m => (v t m).mono s₁).append ?_
    split
    · rw [filter_cons_of_pos (by simp [stageOf]; omega)]; exact .site (q := (_, _)) (by simp) (site.mono s₁) (by
        simp [e _ C]) .nil
    · rw [filter_cons_of_neg (by simp [stageOf]; omega)]; exact .nil
  refine .does .takeUnhashed fun apart _ _ ⟨e, _⟩ ⟨_, _, s⟩ => ?_
  subst e; obtain _ | ⟨-, ⟨rfl, -⟩, _ | _⟩ := s
  refine Since.bind (BetweenTurns.ahead on lt a₁ { h.skip (h.sofar.skip h.sofar.2.apart) with } none) fun T l' r ⟨⟨s', none⟩,
    h⟩ => ?_
  replace s' := (append_subset.1 s').1; replace k := k.more.mono s'; replace kA := kA.mono s'; rw [append_subset] at s'
  refine .then' (S.tail i lt _ _ _ b) fun (next, w) l₂ _ ⟨t, ⟨ax, idle₂⟩, _, _, _, c, d, closings, rest, inner, C, idle₃⟩ e => ?_
  replace rest := rest.channels S.flat (S.order _ lt _ (.inl rfl))
  replace inner := inner.channels S.flat (S.order _ lt _ (.inr ⟨rfl, i.succ_pos⟩))
  obtain ⟨h, kN⟩ := h.tell t (fun x a => ⟨base x a.1, (k x a).2.1, kA x a⟩) (S.tabs.2 i lt)
    (timed _ 11 _ (by
      unfold tailKeys innerKeys forwardKeys
      cases (M.settings.block (i + 1)).router <;> simp only [Option.elim] <;> decide +kernel))
    (by simp only [timeOf]; omega) C e (forall_mem_append.2 ⟨rest.only, inner.only⟩)
  refine .then' (.probed (E := E) lt ax ⟨by simp, by simpa⟩) fun more l₃ _ ⟨⟨F, g, m⟩, C', t⟩ e' => ?_
  obtain ⟨h, kP⟩ := h.tell t (fun x a => have b := (k.more x a).2; ⟨(kN x a).stream, S.capped.2 i lt ▸ b.1.capped, by
    simpa using b.2⟩) (nil_subset _)
    (timed [_] 2 _) le_rfl C' e'
  replace kP := (k.more.more.and kN.more).and kP
  generalize e₀ : l' ++ _ ++ _ = all at h kP ⊢
  obtain ⟨s₀, s₂, s₃⟩ : l' ⊆ all ∧ l₂ ⊆ all ∧ l₃ ⊆ all := by simp +contextual [← e₀, subset_def]
  simp only [map_eq_cons_iff, map_eq_nil_iff, forall_mem_append] at closings idle idle₁ idle₃
  obtain ⟨w₁, _, rfl, e₁, w₂, _, rfl, e₂, w₃, _, rfl, e₃, w₄, _, rfl, e₄, rfl⟩ := closings
  refine Since.bind (BetweenTurns.stage on { h.beside (ps := [(i + 1, 0), (i + 1, 2)]) (.of (all :=
    [w₁.tables, w₂.tables, w₃.tables, w₄.tables ++ [sums]])
    (tags := [[(i + 1, 0)], [], [(i + 1, 2)], []]) rfl ?_) with } (by simp only [timeOf]; omega) time_limits (sitesTo_perm (m :=
      i + 1) lt (.inl (by omega))))
      fun U l' r ⟨⟨s, o⟩, h⟩ => (h.behinds s (fun t m => (idle₁.2 t m).mono fun _ m => s₀ (s'.2 m)) (by
        simpa [none] using o)).bind
      fun U l' r ⟨⟨s, o⟩, h⟩ => go _ _ _ _ _ ⟨begun_succ (n := i) ▸ h.congr (by omega) fun x => ?_, o, fun x a =>
        have b := kP.mono s x a; ⟨b.1.1.1, b.1.2, b.2⟩, ax, F,
        forall_mem_append.2 ⟨fun u m => (idle₂ u m).mono fun _ m => s (s₂ m), forall_mem_singleton.2 ⟨_, g, s (s₃ m), by simp⟩⟩⟩
  · rw [e₁, e₂, e₃, e₄, e' _ C', e _ C]
    refine .cons (.site (by simp) (rest.mono s₂) (by simp) .nil) (.cons (.idles fun u m => (idle₃.1 u m).mono s₂)
      (.cons (.site (by simp) (inner.mono s₂) (by simp) .nil) (.cons (.idles ?_) .nil)))
    simpa only [forall_mem_append] using ⟨⟨⟨fun u m => (idle.1 u m).mono fun _ m => s₀ (s'.1 m), fun u m =>
      (idle₁.1 u m).mono fun _ m => s₀ (s'.2 m)⟩,
      fun u m => (idle₃.2 u m).mono s₂⟩, fun u m => (idle.2 u m).mono fun _ m => s₀ (s'.1 m)⟩
  · simp only [← Nat.lt_succ_iff, Nat.forall_lt_succ_right (n := i + 1), S.part lt, and_assoc]
set_option maxHeartbeats 400000 in
/-- **The schedule** declares the rules and tables of the branch, and leaves nothing open. -/
theorem Since.schedule (book : ∀ q ∈ booking, Booked.has q.1 q.2.1 q.2.2) {first last fit is}
    (W : Guarded → Watched E K Q H first last fit is) (S : LayerRules E K rules heads out)
    (A : ∀ i stream, i < layers → supported (M.settings.block (i + 1)) →
      Does (attend i s!"layer{i}" (M.settings.block (i + 1)) stream) (Attending E K heads out i stream))
    (turn : Mannered → atOnce = E.atOnce) (start : r₀.clamps = []) : Since r₀ n₀ [] r₀ (schedule.V Q attend atOnce) fun ps l r =>
      (r.tables = [] ∧ r.rules = #[]) ∧ (∃ rank ρ, Sofar H E.branch.tabs rank l ρ (core E first last) [] ps) ∧
        SentOutputs E H Q l (ps.flatMap (·.outputs)) := by
  have ends' (q) (m : q ∈ endBooking) := book q (mem_append_left _ m)
  simp only [endBooking, forall_mem_cons] at ends'; obtain ⟨bE, bH, bW, bS, -⟩ := ends'
  have : Guarded := ⟨bW, bS⟩
  have ok := S.ok; replace W := W this
  unfold schedule.V
  refine .made .require fun _ p => .made .require fun _ q => ?_
  obtain ⟨used, -, -, on⟩ := of_decide_eq_true p; replace q := Array.all_eq_true.1 (of_decide_eq_true q).2
  have on := And.intro on (S.ticks on)
  refine .then' W.marks fun Y l r ⟨⟨_, even, hX⟩, C, t⟩ e => .does .takeUnhashed fun lasting _ _ ⟨e₁, _⟩ ⟨_, _, s⟩ => ?_
  subst e₁; obtain _ | ⟨-, ⟨rfl, -⟩, _ | _⟩ := s
  obtain ⟨h, kX⟩ := Sofar.tell (tabs := E.branch.tabs) (ρ := 0) ⟨⟨_, .nil, nodup_nil, nofun⟩, .nil⟩ t (fun _ a =>
    a.1) (nil_subset _)
    (timed markKeys 0 0) le_rfl (Staged.nil.append C.inside)
  replace h := h.skip (h.2.apart (among := fun _ => true) (ts := lasting)); replace kX := kX.more (l' := [.hashed (fun _ =>
    true) lasting])
  replace h : BetweenTurns E H _ (time E) _ r.clamps ⟨[], none, [], lasting⟩ 0 _ _ [] [] :=
    ⟨h.congr le_rfl fun _ => (and_iff_left nofun).symm, fun _ => .nil, by rw [e _ C, start]; exact nofun, rfl⟩
  refine BetweenTurns.weight (by exact h) bE fun embedding gE aE h kE => h.weight bH fun head gH aH h kH => ?_
  refine .then' (.lines (E := E) "token0" "token1" "token2" "token3" .embedding (cell "embedded") ⟨.weight, 0, "embedding/lines"⟩
    gE aE (D := [(E.channel, channels)]) (Dict.valid _) (.one mem_cons_self .nil))
    fun V _ _ ⟨_, C, t⟩ e => ?_
  obtain ⟨h, kV⟩ := h.tell t (fun x a => ⟨(kX.more.more x a).hot, kE.more x a⟩) (nil_subset _) (timed [_] 9 0) le_rfl C e
  have zero := q 0 S.size; simp only [supported, all_cons, Bool.and_eq_true, decide_eq_true_eq] at zero
  refine .then' (.outerNorm E.toBatch 0 "embedded" rfl zero.1.2.2.1 (by
    simp only [Ten.Settings.ok, decide_eq_true_eq] at ok; exact ok.2.2.2.2.1))
    fun stream _ _ ⟨t, ⟨c, C, site⟩, ax, idle⟩ e => ?_
  replace site := site.channels S.flat (S.order _ zero_le _ (.inl rfl))
  obtain ⟨h, kS⟩ := h.tell t kV S.tabs.1 (timed outerKeys 11 0) le_rfl C e site.only
  refine .then' (.probed (E := E) (Nat.zero_le _) ax ⟨by simp, nofun⟩) fun sums _ _ ⟨⟨F, g, m⟩, C', t⟩ e' => ?_
  obtain ⟨h, kP⟩ := h.tell t (fun x a => ⟨(kS x a).stream, S.capped.1 ▸ .ofNat,
    nofun⟩) (nil_subset _) (timed [_] 2 0) le_rfl C' e'
  refine (Since.forIn (fun i y l r => Passed E H rules (fun x => Y.Is E x ∧
    Named x ⟨.weight, 0, "head/lines"⟩ [headLines, features M.settings.code] head)
      (firstPart E first) i y.1 y.2.1 y.2.2 l r) ⟨?_, rfl,
    fun x a => ⟨⟨kX.more.more.more.more.more x a, kH.more.more.more x a⟩, kS.more x a, kP x a⟩, ax, F,
    forall_mem_append.2 ⟨fun u m => (idle u m).mono (by simp +contextual [subset_def]), forall_mem_singleton.2 ⟨_, g,
      mem_append_right _ m, by simp⟩⟩⟩ ?_).bind ?_
  · refine { h.congr (by simp [timeOf]) fun x => ?_ with waits := .of rfl (.cons (.site (q := (0, 0)) (by decide) (site.mono (by
      simp +contextual [subset_def])) ?_ .nil) (.cons .nil .nil)) (by rintro (_ | _ | j) <;> rfl) }
    · simp [firstPart, part, S.zero, Ten.layer, hold_all, x.hold_iff { zero :=
        _ }, Ten.source, Ten.Settings.outer, embedded, and_assoc]
    · rw [e' _ C', e _ C]; simp
  · rintro i ⟨B, j⟩ hi ⟨stream, sums, T⟩ l r h
    obtain ⟨hB, rfl⟩ : M.settings.layers[i]? = some B ∧ i = j := by simpa [Array.getElem?_zipIdx, eq_comm] using hi
    obtain ⟨lt, e⟩ := Array.getElem?_eq_some_iff.1 hB; have q := q i lt; rw [e] at q
    obtain rfl : M.settings.block (i + 1) = B := by simp [Ten.Settings.block, hB]
    exact h.next (f := fun s u U => Pure.pure (ForInStep.yield (s, u,
      U))) S W.base on.2 lt (A i stream lt q) (layerBooked book lt) fun _ _ _ _ _ h => .pure ⟨_, rfl, h⟩
  clear h kX kE kH kV kS kP e e' t C C' site ax idle F m
  rintro ⟨stream, sums, T⟩ l r ⟨h, none, k, -, F, -⟩
  simp only [Array.length_toList, Array.size_zipIdx, show M.settings.layers.size = layers from rfl] at h none k F
  refine ((h.beside (.of (qs := []) rfl .nil)).stage on.2 (by
    omega) time_limits (append_nil _ ▸ sitesTo_perm le_rfl (.inr rfl))).bind fun T l r ⟨⟨s, o⟩, h⟩ => ?_
  refine .made .require fun _ p => ?_
  have Z := S.headed ‹_› used (of_decide_eq_true p); replace k :=
    k.mono s; rw [none] at o; rw [append_nil] at h; rw [← X.low, ← X.width]
  refine .then' (.oneHot "next0" "next1" "next2" "next3" (.head Z.toCut)) fun (next, hot) _ _ ⟨C, t⟩ e => ?_
  obtain ⟨h, kN⟩ := h.tell t (fun x a => (S.data x (W.base x a.1))) (nil_subset _) (timed [_, _, _, _] 4 0) le_rfl C e
  refine .then' (.lines "next0" "next1" "next2" "next3" (.head Z.toCut) (cell "own_line") ⟨.weight, 0, "head/lines"⟩
    gH aH (D := [(E.input, features M.settings.code)]) (have := Z.toCut.listed Agrees.cuts.2; Dict.valid _)
    (.one mem_cons_self .nil)) fun line _ _ ⟨_, C, t⟩ e => ?_
  obtain ⟨h, kL⟩ := h.tell t (fun x a => ⟨(kN x a).2, (k.more x a).1.2⟩) (nil_subset _) (timed [_] 5 0) le_rfl C e
  have kH : Knows H _ (Heads E Y next (headSums.V stream line) (headSums.V stream head)) := fun x a => have b := k.more.more x a
    ⟨b.1.1, (kN.more x a).1, is_chosen (X.out ▸ b.2.1.features) (kL x a), is_logit (X.out ▸ b.2.1.features) b.1.2⟩
  refine .then' (W.report hX F) fun (allClear, excess) _ _ ⟨_, C, t⟩ e => .made (makes_marking Names.bare) fun real hr => ?_
  obtain ⟨h, kR⟩ := h.tell t (fun x a => ⟨⟨a.1, kH x a⟩, (k.more.more x a).2.2⟩) (nil_subset _) (timed kinds[6] 6 0) le_rfl C e
  replace kH := kH.more.and kR; clear k kN kL kR e t C s
  generalize l ++ _ ++ _ ++ _ = l at h kH ⊢
  rw [turn ‹_›, turns_eq (E := E) even]
  obtain ⟨R₁, eR, h⟩ : ∃ R₁, R₁ = _ ∧ BetweenTurns E H _ (time E) l _ T _ _ R₁ _ _ := ⟨_, rfl, h⟩
  refine (Since.forIn (fun j y l' r => BetweenTurns E H E.branch.tabs (time E) l' r.clamps y.1 (begun layers + 1 + j) (10 *
    (begun layers + j) + 23)
      (fun x => R₁ x ∧ ∀ i < j, (turnCore E i).Hold x.W ∧ (clientSlots ≤ E.first i → x.Zero (E.picked i E.closing * leadEx E i)))
      y.1.waiting (sitesTo layers) ∧ l ⊆ l' ∧ (∀ u ∈ y.2, Idle l' u) ∧
      Forall₂ (fun j o => Knows H l' (Scored E j Q.rows o)) ((range j).filter (E.first · < clientSlots)) (y.1.stages.flatMap
        (·.outputs)))
    ⟨h.congr le_rfl fun _ => (and_iff_left fun _ a => absurd a (Nat.not_lt_zero _)).symm, fun _ => id, by
      simp, o ▸ .nil⟩ ?_).bind ?_
  · rintro j _ hj ⟨T, earlier⟩ l r ⟨h, s, idle, sent⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hj; simp only [length_map, length_range, getElem_map, getElem_range] at lt ⊢
    refine .then' (.judge lt) fun (margins, hashed, outputs) l' _ ⟨⟨C, new⟩, one, t⟩ e => ?_
    obtain ⟨h, kO⟩ := h.tell t (fun x a => have b := kH.mono s x a; ⟨b.1, b.2.1, is_real hr (S.data x (W.base x a.1))⟩)
      (fun _ m => mem_append_right _ (headTabs_eq (E := E) ▸ mem_singleton.1 m ▸ mem_map_of_mem (mem_range.2 lt)))
        (timed _ 7 j) le_rfl C e
    rw [forall_mem_cons] at new
    refine ((h.beside (.of (qs := []) rfl (.cons (.idles (forall_mem_cons.2 ⟨new.1.mono (by
      simp +contextual [subset_def]), fun u m => (idle u m).mono (by simp +contextual [subset_def])⟩)) .nil))).stage on.2
      (by simp only [timeOf]; omega) time_limits (append_nil _ ▸ sitesTo_perm le_rfl (.inr rfl))).bind fun T l'' r ⟨⟨s', o⟩, h⟩ =>
        .pure ⟨_, rfl, ?_⟩
    rw [append_subset] at s'; rw [append_nil] at h
    refine ⟨h.congr (by omega) fun x => ?_, fun _ m => s'.1 (s m), fun u m => (new.2 u m).mono s'.2, ?_⟩
    · simp only [Nat.forall_lt_succ_right, and_assoc]
    · rw [o, range_succ, filter_append]; refine rel_append (sent.imp fun _ _ a => a.mono s'.1) ?_
      split at one
      · rw [length_eq_zero_iff.1 one, filter_cons_of_neg (by simpa)]; exact .nil
      · obtain ⟨_, rfl⟩ := length_eq_one_iff.1 one; rw [filter_cons_of_pos (by simp; omega)]
        exact .cons (fun x a => kO.mono (append_subset.2 s') x a _ mem_cons_self) .nil
  clear h o; rintro ⟨T, earlier⟩ l' r ⟨h, s, -, sent⟩
  simp only [length_map, length_range] at h sent
  obtain ⟨_, some, -⟩ := Ends.Model.turn_of (S := E) (Agrees.head).2.2 (Z.slots.1 ▸ Z.slots.2)
  have g := h.gathered; have full : wordsTo (begun layers + 1 + E.turns) = E.ticks := (wordsTo_late (by omega)).trans on.2.1.symm
  obtain ⟨n, ticks⟩ := Nat.exists_eq_succ_of_ne_zero (X.ticks ((congrArg (·.clamps) X.terms).trans on.1))
  have words := gatherings_eq.trans ticks
  rw [full, ticks] at g; obtain ⟨u, eu, -⟩ := id g
  refine .verdict fun empty => .then' (W.verdict on.1) fun bits l₁ r ⟨_, C, t⟩ e => .get (.get ?_)
  obtain ⟨h, kB⟩ := h.tell t (fun x a => have b := kH.mono s x a; ⟨⟨a.1, b.1.marked⟩, b.2.2, by
    rw [words, eu]; exact (eu ▸ g).is (.row (fun _ => id) .nil) a.2.1⟩) (nil_subset _) (timed kinds[8] 8 0) le_rfl C e
  refine Since.bind (.stage (Q := fun _ l'' _ => l' ++ l₁ ⊆ l'') (fun _ _ _ _ a _ m => mem_append_left _ (a m))
    (.uncounted (by simp [e _ C, empty]) ⟨h.sofar, fun _ => id⟩)) ?_
  rintro U l'' r ⟨_, p, eU, o, h, s'⟩; refine .get (.get (.made .require fun _ done => ?_))
  refine (Since.forIn (fun _ _ a b => a = l'' ∧ b = r) ⟨rfl, rfl⟩ fun _ _ _ _ _ _ a => (Since.forIn (fun _ _ a b => a = l'' ∧
    b = r) a fun _ _ _ _ _ _ a =>
    .does (.forM (S := fun _ => []) fun _ _ => (Does.lift .require).mono fun _ _ => And.left) fun _ _ _ e ⟨_, _, s⟩ => by
      rw [flatMap_eq_nil_iff.2 fun _ _ => rfl] at e; subst e; cases s; exact .pure ⟨_, rfl, by simpa using a⟩).bind fun _ _ _ a =>
        .pure ⟨_, rfl, a⟩).bind ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  refine .pure ⟨by simpa [and_comm] using done, ⟨_, _, h.congr le_rfl fun x => ?_⟩, ‹_›, Z, _, bits, by
    simp [eU, o], sent.imp fun _ _ a => a.more.mono s', kB.mono s'⟩
  rw [eR, full]; exact S.core (ticks ▸ n.succ_ne_zero)
end Readable.Direct
