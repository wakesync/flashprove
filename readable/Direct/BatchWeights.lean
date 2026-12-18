-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The committed rows as the tensors of the function's oracles. -/
import Direct.BatchPlan
import Direct.LaidBooking
import Protocol.Batch
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model List
variable [Setting] [M : Model] {oracles : List ℕ} {r : Relation.V} {θ : Tabs F} {w g : Values} {n : ℕ}
abbrev stock : List (List Shape) := modelOracles.map (·.2) ++ [guardOracle]
/-- The tensors of oracle i, by part and entry, in the rows w of weights or g of the safeguard. -/
def stocked (w g : Values) (i : ℕ) (l : List ℕ) : F := let columns := Readable.volume (stock[i]!)[l[0]!]!.columns
  if i < modelOracles.length then w (modelLayout[i]!.entry M.cards (M.rowLength / M.cards) l[0]! columns l[1]!)
  else g (guardLayout.entry 8 (2 ^ 20) l[0]! columns l[1]!)
def Stocks (oracles : List ℕ) (θ : Tabs F) (w g : Values) : Prop := ∀ i : ℕ, ∀ o ∈ oracles[i]?, θ o = stocked w g i
omit [Setting] in
theorem stocks (d : oracles.Nodup) : Stocks oracles (fun o => stocked w g (oracles.idxOf o)) w g := fun i o e => by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e; simp only [d.idxOf_getElem]
@[reducible] def books : Booked := { has a b c := (a, b, c) ∈ booking }
attribute [local instance] books
/-- The state behind the declarations of these oracles. -/
structure Filed (shapes : List (List Shape)) (oracles : List ℕ) (r : Relation.V) (n : ℕ) : Prop where
  (plain : r.tables = [] ∧ r.rules = #[] ∧ r.clamps = []) (names : r.weights.map (·.name) = shapes.flatten.map (·.name))
  (nodup : (r.weights.map (·.name)).Nodup) (ids : oracles.Nodup ∧ oracles.length = shapes.length ∧ ∀ o ∈ oracles, o < n)
  each : ∀ a ∈ r.weights, ∃ i j : ℕ, ∃ o ∈ oracles[i]?, ∃ l ∈ shapes[i]?, ∃ y ∈ l[j]?, Stocked o (y, j) a
omit M in
theorem Filed.declare {done l width k} (h : Filed done oracles r n) (le : n ≤ k) (b : ∀ y ∈ l, Fitted (y.rows ++ y.columns)) :
    Gives (declare.V l width r) k fun y m => k ≤ y.1 ∧ Filed (done ++ [l]) (oracles ++ [y.1]) y.2 m := by
  refine (gives_declare b h.nodup).mono ?_
  rintro ⟨o, _⟩ m le' ⟨i, d, ws, f, rfl⟩; have lt := le; replace le := le.trans le'
  refine ⟨i.1, h.plain, ?_, d, ⟨?_, by simp [h.ids], ?_⟩, ?_⟩
  · have : ws.map (·.name) = l.zipIdx.map (·.1.name) := by
      rw [eq_comm, ← forall₂_eq_eq_eq, forall₂_map_left_iff, forall₂_map_right_iff]; exact f.imp fun _ _ p => p.name.symm
    rw [map_append, h.names, this, flatten_append, map_append, flatten_singleton, ← zipIdx_map_fst 0 l, map_map, zipIdx_map_fst]; rfl
  · exact nodup_append.2 ⟨h.ids.1, by simp, fun a x => by have := h.ids.2.2 a x; simp at i ⊢; omega⟩
  · exact forall_mem_append.2 ⟨fun a x => (h.ids.2.2 a x).trans_le le, by simpa using i.2⟩
  · refine forall_mem_append.2 ⟨fun a x => ?_, fun a x => ?_⟩
    · obtain ⟨i, j, o, p, l, q, u⟩ := h.each a x
      exact ⟨i, j, o, (getElem?_append_left (List.getElem?_eq_some_iff.1 p).1).trans p, l, (getElem?_append_left (List.getElem?_eq_some_iff.1 q).1).trans q, u⟩
    · obtain ⟨k, lt, rfl⟩ := getElem_of_mem x; have z := f.length_eq; have := (forall₂_iff_get.1 f).2 k (by omega) lt
      exact ⟨done.length, k, o, by simp [← h.ids.2.1], l, by simp, l[k]'(by simpa [← z] using lt), by simp, by simpa using this⟩
omit M in
theorem gives_filed' {done shapes : List (List Shape)} {width} (b : ∀ y ∈ shapes.flatten, Fitted (y.rows ++ y.columns)) (h : Filed done oracles r n) :
    Gives (shapes.mapM (fun x => declare.V x width) r) n fun y => Filed (done ++ shapes) (oracles ++ y.1) y.2 := by
  induction shapes generalizing done oracles r n with
  | nil => exact .pure (by simpa using h)
  | cons l shapes ih =>
    rw [mapM_cons]; rw [flatten_cons, forall_mem_append] at b
    exact (h.declare le_rfl b.1).bind fun ⟨_, _⟩ _ _ p => (ih b.2 p.2).bind fun ⟨_, _⟩ _ _ p => .pure (a := (_, _)) (by simpa using p)
omit M in
theorem gives_filed {done shapes : List (List Shape)} {width} (b : ∀ y ∈ shapes.flatten, Bare (y.rows ++ y.columns)) (h : Filed done oracles r n) :
    Gives (shapes.mapM (fun x => declare.V x width) r) n fun y => Filed (done ++ shapes) (oracles ++ y.1) y.2 :=
  gives_filed' (fun y m => (b y m).unmasked.fitted) h
omit M in
theorem Filed.reads {shapes} (h : Filed shapes oracles r n) : ∀ a ∈ r.weights, ∀ i ∈ a.reads, i ∈ oracles := fun a m i k => by
  obtain ⟨_, _, _, p, _, _, _, _, s⟩ := h.each a m; exact mem_singleton.1 (s.reads ▸ k) ▸ mem_of_getElem? p
variable (h : Filed stock oracles r n) (bare : ∀ y ∈ stock.flatten, Bare (y.rows ++ y.columns))
include h bare
theorem Filed.axes {a k gs} (m : a ∈ r.weights) (b : (a.name, k, gs) ∈ booking) : a.axes = gs.flatten := by
  obtain ⟨i, j, o, -, l, p, y, q, s⟩ := h.each a m
  have u := mem_flatten.2 ⟨l, mem_of_getElem? p, mem_of_getElem? q⟩
  exact (s.axes (bare y u).unmasked).trans (booked_axes (h.names ▸ h.nodup) u b s.name.symm)
theorem Filed.shaped : Shaped r := fun a m => let ⟨_, _, _, _, l, p, y, q, s⟩ := h.each a m
  ⟨s.fair, fun _ _ _ => (s.has (θ := 0) (bare y (mem_flatten.2 ⟨l, mem_of_getElem? p, mem_of_getElem? q⟩)).unmasked).1, fun _ _ => h.axes bare m, nofun⟩
omit h bare [Setting] M in
theorem flat_place_inj {α β} {L : List (List α)} {f : α → β} (d : (L.flatten.map f).Nodup) {i i' j j' : ℕ} {l l' y y'} (a : l ∈ L[i]?) (b : y ∈ l[j]?)
    (a' : l' ∈ L[i']?) (b' : y' ∈ l'[j']?) (e : f y = f y') : i = i' ∧ j = j' := by
  obtain rfl := inj_on_of_nodup_map d (mem_flatten.2 ⟨_, mem_of_getElem? a, mem_of_getElem? b⟩) (mem_flatten.2 ⟨_, mem_of_getElem? a', mem_of_getElem? b'⟩) e
  obtain ⟨p, q⟩ := nodup_flatten.1 (d.of_map _)
  obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 a; obtain ⟨u', rfl⟩ := List.getElem?_eq_some_iff.1 a'
  obtain rfl : i = i' := by
    by_contra c; rcases Nat.lt_or_gt_of_ne c with c | c
    exacts [pairwise_iff_getElem.1 q _ _ u u' c (mem_of_getElem? b) (mem_of_getElem? b'), pairwise_iff_getElem.1 q _ _ u' u c (mem_of_getElem? b') (mem_of_getElem? b)]
  exact ⟨rfl, (getElem?_inj (List.getElem?_eq_some_iff.1 b).1 (p _ (getElem_mem u))).1 (b.trans b'.symm)⟩
/-- **The commitments hold the function's tensors.** -/
theorem Filed.lodged (fit : modelFits ∧ guardFits) (z : Stocks oracles θ w g)
    (named : ∀ q ∈ booking, q.2.1.kind = .weight → (q.1, q.2.1, q.2.2.map Readable.volume) ∈ weightNames) :
    Lodged r (largest oracles + 1) (weightsIn w) (guardIn g) θ := by
  refine ⟨fun _ _ _ => least_valMinAbs _, fun _ _ _ => least_valMinAbs _, fun a m i k => Nat.lt_succ_of_le ?_, fun W hw hg a m k gs b =>
    (fun b : _ ∈ booking => ⟨?_, fun η s => ?_⟩) (b.resolve_right nofun), fun _ _ => trivial⟩
  · exact List.le_max_of_le (h.reads a m i k) le_rfl |>.trans_eq (List.foldr_eq_foldl ..)
  · simp only [booking, endBooking, mem_append, mem_cons, mem_flatMap, mem_map, Prod.mk.injEq, not_mem_nil, or_false] at b
    rcases b with (b | b | b | b) | ⟨_, -, _, -, -, rfl, -⟩ <;> simp [*]
  let at' (name : String) := Classical.epsilon fun p : ℕ × ℕ => ∃ l ∈ stock[p.1]?, ∃ y ∈ l[p.2]?, y.name = name
  have found {i j : ℕ} {l y} (p : l ∈ stock[i]?) (q : y ∈ l[j]?) : at' y.name = (i, j) :=
    let ⟨_, p', _, q', e⟩ := Classical.epsilon_spec (p := fun p : ℕ × ℕ => ∃ l ∈ stock[p.1]?, ∃ z ∈ l[p.2]?, z.name = y.name) ⟨(i, j), l, p, y, q, rfl⟩
    Prod.ext_iff.2 (flat_place_inj (h.names ▸ h.nodup) p' q' p q e)
  obtain ⟨i, j, o, p, l, q, y, u, S⟩ := h.each a m
  rw [booked_reads fit (u := fun name n => stocked w g (at' name).1 [(at' name).2, n]) (fun i j o x k p q e n _ => ?_) (fun j x q n _ => ?_) hw hg b (named _ b) s]
  · rw [(S.has (bare y (mem_flatten.2 ⟨l, mem_of_getElem? q, mem_of_getElem? u⟩)).unmasked).2 η s, S.name, found q u, ← z i o p, ← h.axes bare m b]
  · have lt := (List.getElem?_eq_some_iff.1 p).1
    have c : stock[i]? = some o.2 := by rw [getElem?_append_left (by simpa), getElem?_map, p]; rfl
    simp [found c q, stocked, lt, c, q, e]
  · have c : stock[modelOracles.length]? = some guardOracle := by simp
    simp [found c q, stocked, c, q]
omit h bare in
/-- The declarations and the schedule. -/
theorem gives_plans {b promised G T schedule} (S : SchedulesBy b promised G T schedule) (bare : ∀ y ∈ stock.flatten, Bare (y.rows ++ y.columns)) :
    Gives (StateT.run' (stock.mapM (declare.V · 512) >>= fun x => schedule >>= fun y => pure (x, y)) ⟨[], #[], [], [], []⟩) n fun y n' =>
      ∃ r m l, Filed stock y.1 r m ∧ m ≤ n' ∧ Renders b promised G T r m l y.2 ∧ ∀ t ∈ closings y.2, t.id < n' := by
  have F := gives_filed (width := 512) bare (⟨⟨rfl, rfl, rfl⟩, rfl, .nil, ⟨.nil, rfl, nofun⟩, nofun⟩ : Filed [] [] ⟨[], #[], [], [], []⟩ n)
  generalize stock.mapM (declare.V · 512) = m at F ⊢
  refine (F.bind fun x m _ F => (S _ _ F.plain (F.shaped bare) fun a u i v => F.ids.2.2 i (F.reads a u i v)).bind (f := fun y => pure (x.1, y.1))
    fun y k le ⟨l, s, R⟩ => .pure ?_ :)
  have z : NumberedTables x.2 m := by simp [NumberedTables, ids, F.plain.1]
  exact ⟨_, _, l, F, le, R, fun t u => ((s.moves z).nodup z).2 t (mem_append_left _ (let ⟨_, _, _, S, _⟩ := R; S.taken.1 ▸ u))⟩
omit h bare in
theorem stock_bare [Names heads ["head0", "head1", "head2"]] : ∀ y ∈ stock.flatten, Bare (y.rows ++ y.columns) := bare_declared Names.bare
end Readable.Direct
