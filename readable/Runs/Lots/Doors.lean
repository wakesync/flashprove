-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lots.Plain
import Lots.Filed
import Lots.Afford
import Consts.Open
/- The doors of a class that ask for members. -/
open KL KL.Bridge KL.Spec KL.Ends KL.Menu KL.Klv KL.Lots
namespace Consts
/-- No matrix is listed. -/
def dark (all : List Sketch) (q : Entry × ℕ × Even.Cuts) : Bool := all.all (·.off q.1.n) || !q.1.gated || q.1.n.gate
def seated (seats : Lots.Tree (ℕ × ℕ)) (filed : List (List (Entry × ℕ × Even.Cuts))) (q : ℕ × List (String × List ℕ)) : Bool := q.2.all fun y => let n : Nm := ⟨.weight, q.1, y.1⟩
  ((seats.last (·.1) (Lots.code n) none).bind (pick filed ·.2)).any fun x => x.1.n = n ∧ tops x.1.axes = y.2 ∧ y.1 ∉ ["unused", "tidy"]
theorem seated_ok {seats filed} {A : Axes} (c : A.all (seated seats filed) = true) (more) : A.Lie (proper (filed.flatten.map (·.1) ++ more)) := fun q m y k => by
  obtain ⟨x, f, u⟩ := (Option.any_eq_true ..).1 (List.all_eq_true.1 (List.all_eq_true.1 c q m) y k); obtain ⟨n, t, u⟩ := of_decide_eq_true u; obtain ⟨_, -, f⟩ := Option.bind_eq_some_iff.1 f
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at u
  exact ⟨x.1, List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map_of_mem (picked f)), by simp [n, u]⟩, by simp [n, u]⟩, n, t⟩
/-- Each usual shape has a good sketch. -/
structure Sketched (P : Depth) (D : Llama.Dial) (R : Rules) (free : List (ℕ × String × List ℕ)) (all : List Sketch) : Prop where
  each : ∀ s ∈ Shape.usual P, ∃ S ∈ all, S.Good D s R free
  some : Shape.usual P ≠ []
  paid : P.budgets ≠ []
theorem each_of {l : List Shape} {Q : Shape → Prop} (n) (e : l.length = n) (h : ∀ i < n, Q (l.getD i .small)) : ∀ s ∈ l, Q s := fun _ m => by
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m; exact List.getD_eq_getElem _ _ lt ▸ h i (e ▸ lt)
variable {T : Papers} {L : Bridge.Setup} {P : Depth} {D R free all} (c : Sketched P D R free all) (e : L.lineup = .menu P D) (rules : (narrow D).once = R) (loose : ungated D = free) (ok : fulfilled D)
  (data : let X := ((lined D oneSlot).at (unshared T L) T.terms.toManner).branch.onceData; (X.map (·.1)).Nodup ∧ Small X) (room : Roomy T L D)
include data in
theorem body_data : ((narrow D).onceData.map (·.1)).Nodup ∧ Small (narrow D).onceData := ⟨data.1.sublist ((List.sublist_append_left ..).map _), fun q m => data.2 q (List.mem_append_left _ m)⟩
include c e rules loose ok data room
/-- The body of ShapesFilled. -/
theorem Sketched.filled (off : ∀ x ∈ Cards.matrices L, ∀ S ∈ all, S.off x.n) (lie : Shapes.Lie (shapes D) (proper (L.laid.getD 0 []))) (g : aloof D) (y : (Cards.pairOf T L).Secrets) :
    ∀ s ∈ Shape.chosen P none, ∃ z : (Cards.pairOf T L).Secrets, s.Has (families D) (Cards.read T L z) ∧ (P.spec = "" → ∀ x ∈ Cards.matrices L, Cards.read T L z x.n.layer x.n.key = 0) := fun s m => by
  subst rules loose
  unfold Shape.chosen at m; split at m; swap; · cases m
  obtain ⟨S, k, good⟩ := c.each s m
  exact (room.shaped good ok (body_data data).1 (body_data data).2 c.paid e lie g (off · · S k) y).imp fun _ h => ⟨h.1, fun _ => h.2⟩
/-- The right side of Blanked. -/
theorem Sketched.blanked : ∀ q ∈ (plainest T L).zipIdx, ∃ x : List ℕ → ZMod HashCore.F128.p128, (clip T.pair.shape x = x ∧ Bridge.Tidy (neat (L.laid.headD [])) x) ∧ q.1.1.branch.Format (tensors .weight (L.laid.getD q.2 []) x) ∧
    ∀ e, Ok e → sumT (fun _ => x) e L.word 0 = q.2 ∧ ∀ a ∈ ((L.empty q.2).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]), x (a.map (Aff.val e)) = 0 := fun (q, d) m => by
  subst rules loose
  have fst : (plainest T L).map (·.1) = pair T L := by rw [plainest, List.map_append, List.map_map, List.map_map]; exact honesty_fst T L _
  obtain ⟨_, one, is⟩ := List.map_eq_singleton_iff.1 (fst.trans (show _ = [((lined D oneSlot).at (unshared T L) T.terms.toManner).player] by rw [pair, pairAt, Setup.members, e]; rfl))
  rw [one] at m; cases List.mem_singleton.1 m; obtain ⟨s, k⟩ := List.exists_mem_of_ne_nil _ c.some; obtain ⟨S, -, good⟩ := c.each s k
  dsimp only; rw [is, Nat.cast_zero]; exact room.blank good ok (body_data data).1 (body_data data).2 c.paid
omit c e rules loose ok data room
theorem narrow_once : (narrow D).once = ((body (families D)).narrowed (more D)).once := by simp only [narrow, laced, Body.narrowed]
/-- One number at one place. -/
def alone (shape : List ℕ) (y : Entry) : Bool := y.groups = [[]] ∧ (∀ t ∈ y.body, t.free = []) ∧ (match Lots.bare y.body with | [⟨1, [], [(.leaf _, [⟨a, []⟩, ⟨b, []⟩])]⟩] => List.Forall₂ (· ≤ ·) [a, b] shape | _ => false : Bool)
theorem alone_onto {shape y} (c : alone shape y) : Onto HashCore.F128.p128 shape [y] [] 0 [] := fun w small => ⟨clip shape fun _ => w y.n.layer y.n.key [0], clip_clip .., fun x m l hl => by
  obtain ⟨m, k⟩ := List.mem_filter.1 m; cases List.mem_singleton.1 m; obtain ⟨g, fr, c⟩ := of_decide_eq_true c; split at c; swap; · cases c
  rename_i u; rw [Entry.axes, g] at hl; obtain _ | ⟨⟨⟩, ⟨⟩⟩ := hl
  have := Site.read_at (E := [y]) (n := ⟨.weight, y.n.layer, y.n.key⟩) (τ := fun _ => clip shape fun _ => (w y.n.layer y.n.key [0] : ZMod HashCore.F128.p128)) (List.find?_cons_of_pos (by simp [← (of_decide_eq_true k).1])) (fun t m => by simp [fr t m]) ok_zero
  rw [← bare_val _ ok_zero, u, g] at this
  refine .trans (congrArg ZMod.valMinAbs (this.trans ?_)) (least_cast (p := HashCore.F128.p128) (prime_eq ▸ small _ _ [0]))
  simp [Head.val, Aff.val, clip, show In _ shape from of_decide_eq_true c], by simp⟩
/-- What the kernel shows of a class's layout. -/
structure Housed (P : Depth) (D : Llama.Dial) (filed : List (Entry × ℕ × Even.Cuts)) (body once : Rules) (A : Laws) (lines gated) (loose : List (ℕ × String × List ℕ)) (axes : Axes) : Prop where
  lots : ∃ C : Site, (C.columns = 268435455 ∧ C.rows = 3151) ∧ (C.Passes HashCore.F128.p128 A.ones gated ∧ C.loose.ordered [] ∧ filed.all (C.filed HashCore.F128.p128)) ∧ (C.zero.flatten ⊆ once.zero ∧ C.within.flatten ⊆ once.within) ∧ (C.runs.flatten ⊆ A.runs ∧ C.needs.flatten ⊆ A.needs) ∧
    List.all loose (fun q => C.free ⟨.weight, q.1, q.2.1⟩) ∧ ∃ off, Cards.Afforded D A off lines C.demands ∧ ∀ k ∈ off, .leaf ⟨.weight, 0, k⟩ [.num 0] ∈ once.zero
  members : ∃ all, Sketched P D body loose all ∧ filed.all (dark all)
  lie more : axes.Lie (proper (filed.map (·.1) ++ more))
  gain : ((filed.map (·.1)).find? (·.n = ⟨.weight, 0, "model/gain"⟩)).any (alone [268435455, 3151])
/-- **The checks on a class's layout**, behind the open door. -/
theorem Housed.checks {filed once lines axes more} (h : Housed P D filed (narrow D).once once ((laws (families D)).more once) lines Cards.gated (ungated D) axes) (door : T.part.door.lets True) (e : L.lineup = .menu P D)
    (laid : L.toLayout = ⟨[], [filed.map (·.1) ++ more]⟩) (other : ∀ y ∈ more, y.n.kind ≠ .weight ∧ ∀ t ∈ y.body, ∃ f ∈ t.fs, f.1 = .leaf guardWts) (shape : T.pair.shape = [268435455, 3151])
    (is : let b := ((lined D oneSlot).at (unshared T L) T.terms.toManner).branch; b.once = once ∧ (b.onceData.map (·.1)).Nodup ∧ Small b.onceData) (reach : ∀ {E}, axes.Lie E → withinAxes E once [] ∧ Shapes.Lie (shapes D) E)
    (line : narrowing D = some lines ∧ (narrowing D).any (·.all (·.ok))) (ok : Menu.ok (families D) ∧ aloof D ∧ linedServed D ∧ 0 < tokens ∧ tokens ≤ 2 ^ 20) :
    Cards.roomFaults T L = [] ∧ Cards.estates T L = [] ∧ (Formed T L → pairBlank T L = []) ∧ L.empty 0 = [] ∧
      ((L.laid.headD []).find? (·.n = ⟨.weight, 0, "model/gain"⟩)).any fun x => List.Forall₂ (· ≤ ·) [0] (x.axes.map (·.top)) ∧ ontoBy T.part.door T.pair.modulus T.pair.shape [x] [] 0 [] = [] := by
  obtain ⟨⟨C, ⟨cs, rs⟩, ⟨passes, loose, alike⟩, rules, law, free, off, paid, shut⟩, ⟨all, c, dim⟩, lie, gain⟩ := h
  have own : L.laid.getD 0 [] = filed.map (·.1) ++ more := by rw [laid]; rfl
  have word : L.word = [] := by rw [laid]
  have mine {y} (m : y ∈ L.laid.getD 0 []) (k : y.n.kind = .weight) : ∃ q ∈ filed, q.1 = y := (List.mem_append.1 (own ▸ m)).elim List.mem_map.1 (absurd k <| other y · |>.1)
  have empty : L.empty 0 = [] := List.filterMap_eq_nil_iff.2 fun y m => by
    rw [laid] at m; obtain ⟨m, k⟩ := List.mem_filter.1 m; obtain ⟨q, a, rfl⟩ := mine (own ▸ m) (of_decide_eq_true k); have := List.all_eq_true.1 alike q a
    split; swap; · rfl
    rename_i u _; simp [Site.filed, u] at this
  obtain ⟨r, shaped⟩ := reach (own ▸ lie more); have full := (of_decide_eq_true ok.2.2.1).1
  have room (f : Formed T L) : Roomy T L D := fun w a b s _ => Cards.roomy_of T L e ⟨is.1, rfl⟩ r word is.2.1 is.2.2 ok.1 line.1 (by simpa only [line.1, Option.any_some] using line.2) shut rfl paid (List.all_eq_true.1 free) (fun _ small hold law' met used =>
    let ⟨_, k⟩ := Site.held prime_eq passes rules law small hold law' met used; have := Site.filed_ok (Site.sorted loose) k alike fun y m => (other y m).1
    ⟨_, by rw [shape, ← cs, ← rs]; exact this.1, own ▸ this.2.1, own ▸ this.2.2, by simp [empty]⟩) f w a b s
  have hS : (pair T L)[0]? = some ((lined D oneSlot).at (unshared T L) T.terms.toManner).player := by rw [pair, pairAt, Setup.members, e]; rfl
  refine ⟨?_, ?_, fun f => class_blank door e ok.2.2.1 ok.2.2.2 (fun q m => .inr ?_) fun x m k => ((List.mem_append.1 (own ▸ m)).elim (fun m => ?_) (other x · |>.2)), empty, ?_⟩
  · simp only [Cards.roomFaults, e, hS, Door.spares_open door]; exact ⟨⟨shaped, word, ok.2.1⟩, fun f y _ a b s l => (room f).roomed e y a b s l⟩
  · simp only [Cards.estates, e, hS, Door.spares_open door, List.append_eq_nil_iff, Even.need_nil, decide_eq_true_eq, show setsOf T L = [] by rw [setsOf, e]; rfl]
    refine ⟨⟨⟨is.1 ▸ r, word⟩, is.2⟩, fun f => c.filled e rfl rfl full is.2 (room f) (fun x m => ?_) shaped ok.2.1⟩
    simp only [Cards.matrices, freed, proper, List.mem_filter, decide_eq_true_eq] at m; obtain ⟨q, a, rfl⟩ := mine m.1.1.1 m.1.2.1
    simpa [dark, m.2] using List.all_eq_true.1 dim q a
  · obtain ⟨d, u⟩ := List.getElem?_of_mem m; have := c.blanked e rfl rfl full is.2 (room f) (q, d) (List.mem_zipIdx_iff_getElem?.2 u)
    rwa [show d = 0 by have := (List.getElem?_eq_some_iff.1 u).1; rw [plainest, honesty, honestyAt, Setup.models, e] at this; exact Nat.lt_one_iff.1 this] at this
  · obtain ⟨q, a, rfl⟩ := List.mem_map.1 m; exact absurd ((Site.filed_kind passes (List.all_eq_true.1 alike q a)).symm.trans k) nofun
  obtain ⟨y, f, s⟩ := (Option.any_eq_true ..).1 gain
  rw [laid, List.headD_cons, List.find?_append, f]; exact decide_eq_true ⟨by simp [Entry.axes, (of_decide_eq_true s).1], (Door.spares_open door).2 (shape ▸ alone_onto s)⟩
end Consts
