-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeGuard.lean: what the safeguard's one-time program shows, and the way back. There its tensors stand as weights. -/
import KL.BridgeBackOk
import KL.LayoutBytes
set_option linter.unusedSectionVars false
namespace KL.Bridge
open Finset Function _root_.KL.Even Spec Ends
variable {p : ℕ} [Big p] {Gr : Ground p} {G : Guide}

/-- Rules on raw rows, and for each branch on its own tensors, with what they force. They name the safeguard's tensors as weights. -/
structure Guarding where
  data : Data
  raw : Rules
  each : ℕ → Rules
  Raw : Tensors → Prop
  Shaped : ℕ → Tensors → Prop
structure Guarding.Owes (g : Guarding) (count : ℕ) : Prop where
  raw : ∀ W, Spec.Based g.data W → g.raw.Hold W → g.Raw W.weights
  each : ∀ d < count, ∀ W, Spec.Based g.data W → (g.each d).Hold W → g.Shaped d W.weights
  total : ∀ w, g.Raw w → Fills (·.kind = .cell) fun W => Spec.Based g.data W → W.weights = w → g.raw.Hold W
/-- **What the safeguard's proof means.** -/
def Guards (L : Layout) (g : Guarding) (count : ℕ) (s : List ℕ → ZMod p) : Prop := g.Raw (tensors .guard (L.laid.getD 0 []) s) ∧ ∀ d < count, g.Shaped d (tensors .guard (L.laid.getD d []) s)
def Layout.safeguard (L : Layout) (d : ℕ) : Layout := ⟨[], [((L.laid.getD d []).filter (·.n.kind = .guard)).map fun x => ⟨⟨.weight, x.n.layer, x.n.key⟩, x.groups, x.body.map (.reid fun _ => wts)⟩]⟩
def guardFaults (G : Guide) (X : Files) (g : Guarding) (count : ℕ) (H : ℕ → Hints) : List String :=
  let check (d : ℕ) (R : Rules) := partFaults G X.modulus (X.layout.safeguard d) { X.guard.once with laws := [] } X.guardData (H d) [] (fun _ => wts) [] [(g.data, [], R)]
  tag "safeguard" (check 0 g.raw ++ (List.range count).flatMap fun d => check d (g.each d))
def guardBack (G : Guide) (X : Files) (P : PairPlans) (g : Guarding) (H : Hints) (back : Back) : List String := need (wts ∉ X.guard.once.book.base ∧ blanks (P.guard.owed X.guard false 0) = [] ∧ .format ∉ (P.guard.owed X.guard false 0).debts) (fun _ => "form") ++
  partBack G X.modulus (X.layout.safeguard 0) X.guard.once X.guardData H [] (fun _ => wts) [] (fun _ => P.guard.owed X.guard false 0) (fun _ => back) [(g.data, g.raw)]

theorem tensors_safeguard (L : Layout) (d) (s : List ℕ → ZMod p) : tensors .weight ((L.safeguard d).laid.getD 0 []) s = tensors .guard (L.laid.getD d []) s := by
  funext i key l
  simp only [tensors, read, Layout.safeguard, List.getD_cons_zero, List.find?_map, List.find?_filter]
  rw [show (fun x : Entry => _) = fun x => decide (x.n = ⟨.guard, i, key⟩) from funext fun ⟨⟨k, a, b⟩, _, _⟩ => by cases k <;> simp]
  cases List.find? _ (L.laid.getD d []) <;> simp [sumT_reid, comp_def]
omit [Big p] in
theorem Guards.congr [Big p] {L L' : Layout} {g g' n} (o : L.only .guard = L'.only .guard) (h : g = g') : Guards (p := p) L g n = Guards L' g' n := by
  funext s; simp only [Guards, tensors_only o, h]
def Guarding.branch (g : Guarding) (R : Rules) : Branch := ⟨fun _ => True, g.data, R, [], [], {}, fun _ _ _ => True, fun _ _ _ _ _ => True⟩
variable {X : Files} {g : Guarding} {count : ℕ} {data : Leaves (ZMod p)} (h : X.modulus = p) (pr : (p : ℤ) = prime) (hd : Even.Pub data X.guardData) (owes : g.Owes count)
include h pr hd owes
/-- For soundWith. -/
theorem guards_forced {H} (c : guardFaults G X g count H = []) (σ : Leaves (ZMod p)) (k : ∀ j ∈ X.guard.once.book.base, σ j = data j) (R) (m : R ∈ X.guard.once.rules) (r : R.Holds Gr σ 0 0) :
    Guards X.layout g count (σ wts) := by
  simp only [guardFaults, h, tag_nil, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, List.mem_range] at c
  have one {d A} (c : partFaults G p (X.layout.safeguard d) { X.guard.once with laws := [] } X.guardData (H d) [] (fun _ => wts) [] [(g.data, [], A)] = []) :
      ∃ W, Spec.Based g.data W ∧ A.Hold W ∧ W.weights = tensors .guard (X.layout.laid.getD d []) (σ wts) := by
    obtain ⟨b, x, -, y, z⟩ := (part_ok (Gr := { Gr with Format := fun w => Gr.Format w ∧ Branched (X.layout.safeguard d) [g.branch A] w }) (bs := [g.branch A]) (f := fun b => (b.onceData, [], b.once)) c hd pr
      (by have := Big.low (p := p); simp; omega) (by simp [Layout.safeguard]) (fun _ k => ⟨k.2, absurd rfl⟩) (E := []) nofun ⟨nofun, nofun⟩ nofun).2 σ k R m
      ⟨r.1, fun d m => by have := r.2 d m; cases d <;> first | exact this | exact ⟨this, _, by simp [Layout.branch, Layout.safeguard]; rfl, trivial⟩⟩
    rw [show (X.layout.safeguard d).branch (σ wts) = 0 by simp [Layout.branch, Layout.safeguard]] at x y z
    cases x; exact ⟨_, by rwa [List.append_nil] at y, z, tensors_safeguard ..⟩
  refine ⟨?_, fun d hd => ?_⟩
  · obtain ⟨W, a, b, e⟩ := one c.1; exact e ▸ owes.raw W a b
  · obtain ⟨W, a, b, e⟩ := one (c.2 d hd); exact e ▸ owes.each d hd W a b
/-- For totalWith. -/
theorem guards_total {H P back} (c : guardFaults G X g count H = []) (c' : guardBack G X P g (H 0) back = []) (s) (k : Guards X.layout g count s) : ∃ ω : Leaves (ZMod p), ∀ σ : Leaves (ZMod p), σ wts = s →
    (∀ j ∈ X.guard.once.book.base, j ≠ wts → σ j = data j) → (∀ j ∉ wts :: X.guard.once.book.base, σ j = ω j) → (P.guard.owed X.guard false 0).Holds Gr σ 0 0 := by
  simp only [guardFaults, guardBack, partBack, h, tag_nil, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.mapIdx_cons, List.mapIdx_nil, List.flatten_cons, List.flatten_nil, and_true] at c c'
  obtain ⟨⟨keys, pub⟩, fine⟩ := part_fine (bs := [g.branch g.raw]) (f := fun b => (b.onceData, [], b.once)) c.1 hd pr (by have := Big.low (p := p); simp; omega) (by simp [Layout.safeguard])
  have fine := fine (d := 0) rfl
  obtain ⟨V, small, fill⟩ := owes.total _ k.1
  obtain ⟨ω, fix, back⟩ := back_ok (Gr := { Gr with Format := fun _ => True }) fine c'.2 keys List.not_mem_nil List.not_mem_nil V (update data wts s)
  refine ⟨ω, fun σ a b e => ?_⟩
  have base (j) (m : j ∈ X.guard.once.book.base) : j ≠ wts := fun x => c'.1.1 (x ▸ m)
  have := back σ (fun j _ => ?_) (pub σ fun j m => b j m (base j m)) (fill _ (filled_eq pr fun n l _ => small n l) (fine.basedPlain filling_reads) (a ▸ tensors_safeguard ..)) (by simp [stage, Layout.safeguard]) (by simp [c'.1.2.1]) trivial
  · exact ⟨this.1, fun d m => by have := this.2 d m; cases d <;> first | exact this | exact absurd m c'.1.2.2⟩
  by_cases x : j = wts
  · rw [x, fix _ (by simp), a, update_self]
  by_cases m : j ∈ X.guard.once.book.base
  exacts [by rw [fix _ (by simp [m]), update_of_ne x, b j m x], e j (by simp [x, m])]
omit h pr hd owes
/-! ## The rest of the committed word -/
/-- The last column, the first row and the last row after it. -/
def rowsOf : List Aff → Option (ℕ × ℕ × ℕ) | [⟨0, [(1, u)]⟩, ⟨k, [(1, v)]⟩] => if u = v then none else some (u.top, k, v.top) | _ => none
def Layout.empty (L : Layout) (d : ℕ) : List (ℕ × ℕ × ℕ) := (L.only .weight).getD d [] |>.filterMap fun x => match x.n.key, x.body with | "unused", [⟨1, [], [(.leaf _, a)]⟩] => rowsOf a | _, _ => none
/-- **The format**: that of the branch that the word names on every card, and 0 in the rows that the layout calls unused. -/
def Whole (L : Layout) (bs : List Branch) (w : List ℕ → ZMod p) : Prop := Format L bs w ∧ (∀ e, Ok e → sumT (fun _ => w) e L.word 0 = L.branch w) ∧
  ∀ q ∈ L.empty (L.branch w), ∀ c ≤ q.1, ∀ r ≤ q.2.2, w [c, q.2.1 + r] = 0
theorem Whole.congr {L L' : Layout} {bs bs'} (o : L.only .weight = L'.only .weight) (k : L.word = L'.word) (h : ∀ x : List ℕ → ZMod p, Branched L bs x ↔ Branched L' bs' x) : Whole (p := p) L bs = Whole L' bs' := by
  have t (L : Layout) : L.tidy = neat ((L.only .weight).headD []) := by
    unfold Layout.tidy Layout.only; cases L.laid; · rfl
    simp only [neat, List.headD_cons, List.map_cons, List.filterMap_filter]; congr 1; funext x; by_cases c : x.n.kind = .weight <;> simp [c]
  funext s; simp only [Whole, Format, t, Layout.empty, Layout.branch, o, k, h]
def wholeFaults (L : Layout) (once : List Props) : List String := (once.mapIdx fun d R => (L.empty d).flatMap fun q => need (R.claims.any fun
  | ⟨[], [⟨1, [], [(.leaf 5, a)]⟩]⟩ => rowsOf a = some q | _ => false) fun _ => s!"rows from {q.2.1} of branch {d} aren't shown to be 0").flatten
def emptyFaults (L : Layout) (S : Programs) (P : Plans) (count : ℕ) : List String :=
  need (∀ d < count, ∀ batch, (blanks (P.owed S batch d)).all fun a => (rowsOf a).any (· ∈ L.empty d)) fun _ => "rows that are promised empty"
theorem rowsOf_some {a q} (h : rowsOf a = some q) : ∃ u v : Var, u ≠ v ∧ a = [var u, shift q.2.1 v] ∧ q.1 = u.top ∧ q.2.2 = v.top := by
  unfold rowsOf at h; split at h; swap; · cases h
  obtain ⟨k, h⟩ := Option.ite_none_left_eq_some.1 h; cases h; exact ⟨_, _, k, rfl, rfl, rfl⟩
theorem whole_forced {L : Layout} {bs once} (c : wholeFaults L once = []) (w : List ℕ → ZMod p) (f : Format L bs w) (word : ∀ e, Ok e → sumT (fun _ => w) e L.word 0 = L.branch w)
    (σ : Leaves (ZMod p)) (hσ : σ wts = w) (R) (m : R ∈ once[L.branch w]?) (k : ∀ c ∈ R.claims, c.Holds σ 0 0) : Whole L bs w := by
  refine ⟨f, word, fun q hq a ha r hr => ?_⟩
  simp only [wholeFaults, List.flatten_eq_nil_iff] at c
  obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.1 m
  obtain ⟨x, m, y⟩ := List.any_eq_true.1 (need_nil.1 (List.flatMap_eq_nil_iff.1 (c _ (List.mem_mapIdx.2 ⟨_, hd, rfl⟩)) q hq))
  split at y; swap; · cases y
  obtain ⟨u, v, ne, rfl, b, d⟩ := rowsOf_some (of_decide_eq_true y)
  simpa [cube, Head.val, ne, ← hσ] using k _ m _ ((ok_zero.update (v := u) (b ▸ ha)).update (v := v) (d ▸ hr)) 0 fun _ _ => rfl
theorem whole_valid {L : Layout} {bs : List (Branch × Branch.Honest)} {S P} (c : emptyFaults L S P bs.length = []) (valid : ∀ q ∈ bs, ∀ w, q.1.Format w → q.2.Valid w)
    (w : List ℕ → ZMod p) (k : Whole L (bs.map (·.1)) w) : Format L (bs.map (·.1)) w ∧ Valid L (bs.map (·.2)) S P w := by
  obtain ⟨_, a, f⟩ := k.1.1
  obtain ⟨q, a', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ a)
  refine ⟨k.1, ⟨q.2, by rw [List.getElem?_map, a']; rfl, valid q (List.mem_of_getElem? a') _ f⟩, fun e he => ⟨k.2.1 e he, fun b args m => ?_⟩⟩
  obtain ⟨x, y, z⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 (of_decide_eq_true (need_nil.1 c) _ (List.getElem?_eq_some_iff.1 a').1 b) args m)
  obtain ⟨u, v, -, rfl, b, d⟩ := rowsOf_some y
  simpa using k.2.2 x (of_decide_eq_true z) _ (b ▸ he u) _ (d ▸ he v)
end KL.Bridge
