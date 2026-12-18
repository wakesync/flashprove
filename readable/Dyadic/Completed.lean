-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The numbers of blocks, and what a stage takes beside the function's tables. -/
import Dyadic.Squares
import Dyadic.SiteForms
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec List Bfloat Function
variable [Setting] [Bfloat]
/-- Between stages, the state has the last copies and their tables of second entries. -/
structure Between (base : List Site.V) (s : Sites.V) (r : Relation.V) (n : ℕ) : Prop where
  (cached : Cached s) (exact : s.exact = #[]) (rules : r.rules = #[]) (all : base ⊆ s.all)
  sites : ∀ y ∈ s.all, y.Good ∧ (y ∈ base ∨ y.mask = none) ∧ ∀ i ∈ y.id :: y.reads, i < n
  (unchecked : s.unchecked.map (·.table.id) = ids r.tables) (unhashed : r.unhashed.map (·.table.id) = ids r.tables) (numbered : NumberedTables r n)
  tables : ∀ t ∈ r.tables, t.Good ∧ t.hashed ∧ t.toGrid.table.coded = [] ∧ t.toGrid.card = Model.card ∧ t.rules = [] ∧ t.wholes = []
  copies : ∀ c ∈ s.copies, ∀ a ∈ c.exact, a.Good ∧ ∀ i ∈ Tensor.reads.V a, i < n
def seconds (s : Sites.V) (r : Relation.V) : List Site.V := r.tables.flatMap (Site.on.V s.all ·.toGrid)
/-- The tables hold the numbers of the sites' blocks, if the rules are 0. -/
structure Squares (sites : List Site.V) (P : Site.V → Prop) (numbers : List Ruled.V) (rules : List Tensor.V) (old n n' : ℕ) : Prop where
  (nodup : (ids numbers).Nodup) (good : ∀ a ∈ rules, a.Good)
  tables : ∀ t ∈ numbers, (t.Good ∧ t.hashed ∧ t.toGrid.table.coded = [] ∧ t.toGrid.card = Model.card ∧ t.rules = [] ∧ t.wholes = []) ∧
    t.toGrid.table.rules = [] ∧ n ≤ t.id ∧ t.id < n'
  sound : ∀ θ, Tame θ → (∀ a ∈ rules, ∀ η, InRange η → a.val θ η = 0) → ∀ y ∈ sites, P y → ∀ η, InRange η → |y.psi.rat θ η| ≤ 32
  honest : ∀ θ, Tame θ → (∀ y ∈ sites, ∀ η, InRange η → y.Gridded θ η ∧ |2 * y.psi.rat θ η| ≤ 1) → ∃ T : Tabs F,
    (∀ t ∈ numbers, ∃ P, (∀ η k c, P η k c → Bit c) ∧ T t.id = t.toGrid.fill P) ∧
    ∀ θ', Tame θ' → (∀ i < old, θ' i = θ i) → (∀ i ∈ ids numbers, θ' i = T i) → ∀ a ∈ rules, ∀ η, InRange η → a.val θ' η = 0
  fixed : ∀ θ θ', Tame θ → Tame θ' → (∀ i ∈ ids numbers ++ sites.flatMap fun y => y.id :: y.reads, θ' i = θ i) →
    ∀ a ∈ rules, ∀ η, InRange η → a.val θ' η = a.val θ η
variable {all sites : List Site.V} {s : Sites.V} {r : Relation.V} {n old first : ℕ} {x : Plan.V} {ys : List Ruled.V}
theorem gives_blocks {ks : List ℕ} (c : Cached s) (k : NumberedTables r n) (G : ∀ y ∈ sites, y.Good ∧ ∀ i ∈ y.id :: y.reads, i < old) (K : ∀ k ∈ ks, k = 36 ∨ k = 80) :
    Gives ((ks.mapM fun k => squares.V "squares" k (sites.filter (Site.squareWords.V · = k)) : XV _) s r) n fun y n' =>
      ∃ numbers rules known, Squares sites (Site.squareWords.V · ∈ ks) numbers rules old n n' ∧ y.1.1.map (·.table.id) = ids numbers ∧
      y.1.2 = { s with exact := s.exact ++ rules.toArray, numbers := known } ∧ Cached y.1.2 ∧
      y.2 = { r with tables := r.tables ++ numbers, unhashed := r.unhashed ++ y.1.1 } := by
  induction ks generalizing s r n with
  | nil => exact .pure ⟨[], [], s.numbers, ⟨.nil, nofun, nofun, nofun, fun _ _ _ => ⟨0, nofun, nofun⟩, nofun⟩, rfl, by simp, c, by simp⟩
  | cons j ks ih =>
    rw [forall_mem_cons] at K; obtain ⟨j, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    rw [mapM_cons]; refine gives_next (gives_squares c k (by omega) fun y m => ⟨(G y (mem_filter.1 m).1).1, ?_⟩) ?_
    · have := of_decide_eq_true (mem_filter.1 m).2; have u := (Bf16.Entry.listed _ (G y (mem_filter.1 m).1).1.entry).2.2.2.2
      unfold Site.squareWords.V at this; split at this <;> omega
    rintro ⟨⟨t, _⟩, _⟩ m le; dsimp only; rintro ⟨B, a, z, _, ⟨T, e, g⟩, i, ⟨t1, t2, t3⟩, rfl, c', rfl⟩
    have sub q (u : q ∈ z) : q.1 ∈ sites := (mem_filter.1 (e ▸ mem_map_of_mem u :)).1
    refine gives_next (ih c' ⟨by simpa [ids, nodup_append] using ⟨k.1, fun y u => ((k.2 y u).trans_le i.1).ne⟩,
      forall_mem_append.2 ⟨fun y u => (k.2 y u).trans_le le, forall_mem_singleton.2 i.2⟩⟩ K.2) ?_
    rintro ⟨⟨ts, _⟩, _⟩ m' le'; dsimp only; rintro ⟨numbers, rules, _, S, e', rfl, c'', rfl⟩
    have new : t.table.id ∉ ids numbers := fun u => let ⟨y, v, w⟩ := mem_map.1 u; (w ▸ (S.tables y v).2.2.1).not_gt i.2
    refine .pure ⟨⟨{ t with table.aside := true }, [], [], []⟩ :: numbers, a :: rules, _, ⟨nodup_cons.2 ⟨new, S.nodup⟩, forall_mem_cons.2 ⟨g, S.good⟩,
      forall_mem_cons.2 ⟨⟨⟨⟨{ T.good with }, nofun, nofun, rfl⟩, t3, t2, (cons.inj T.axes).1, rfl, rfl⟩, t1, i.1, i.2.trans_le le'⟩,
        fun y u => (S.tables y u).imp_right (.imp_right (.imp_left le.trans))⟩, fun θ b zero y u w η o => ?_, fun θ b h => ?_, fun θ θ' b b' h => ?_⟩,
      congrArg _ e', by simp; rfl, c'', by simp⟩
    · rw [forall_mem_cons] at zero; refine (mem_cons.1 w).elim (fun w => ?_) (S.sound θ b zero.2 y u · η o)
      obtain ⟨q, v, rfl⟩ := mem_map.1 (e ▸ mem_filter.2 ⟨u, decide_eq_true w⟩ :); exact T.sound b zero.1 v o
    · obtain ⟨P, p, u⟩ := T.honest b (fun q v => (G _ (sub q v)).2) fun q v => h _ (sub q v); obtain ⟨U, v, w⟩ := S.honest θ b h
      have off i (o : i ∈ ids numbers) : update U t.table.id (t.fill P) i = U i := update_of_ne (by rintro rfl; exact new o) ..
      exact ⟨update U t.table.id (t.fill P), forall_mem_cons.2 ⟨⟨P, p, update_self ..⟩, fun y o => off _ (mem_map_of_mem o) ▸ v y o⟩, fun θ' b' l o =>
        forall_mem_cons.2 ⟨u θ' b' l ((o _ (.head _)).trans (update_self ..)), w θ' b' l fun i d => (o i (.tail _ d)).trans (off i d)⟩⟩
    · exact forall_mem_cons.2 ⟨fun η => T.fixed b b' (h _ (.head _)) fun q v i o => h i (mem_append_right _ (mem_flatMap.2 ⟨_, sub q v, o⟩)),
        S.fixed θ θ' b b' fun i o => h i (.tail _ o)⟩
theorem found {L : List Ruled.V} (d : (ids L).Nodup) (h : ys ⊆ L) : ((ids ys).filterMap fun i => L.find? (·.toGrid.table.id = i)) = ys := by
  rw [ids, filterMap_map, filterMap_congr (g := some) fun y m => ?_, filterMap_some]
  cases e : L.find? (·.toGrid.table.id = y.id) with
  | none => simpa using find?_eq_none.1 e y (h m)
  | some z => exact e.trans (congrArg _ (inj_on_of_nodup_map d (mem_of_find?_eq_some e) (h m) (by simpa using find?_some e)))
theorem gives_takeUnhashed (d : (ids r.tables).Nodup) (h : ys ⊆ r.tables) (e : r.unhashed.map (·.table.id) = ids ys) :
    Gives (takeUnhashed.V (fun _ => true) r) n fun y _ => y = (ys.map (·.toGrid.table), { r with unhashed := [] }) := .pure <| by
  rw [← found d h, ← e]; simp [filterMap_map, map_filterMap, comp_def]
theorem gives_take {ts : List Grid.V} (d : (ids r.tables).Nodup) (h : ys.Perm r.tables) (e : ts.map (·.table.id) = ids ys) (z : r.rules = #[]) :
    Gives (take.V ts [] r) n fun y _ => y.1.1 = ys ∧ y.2 = { r with tables := [] } := Gives.require.bind fun _ _ _ _ => .pure <| by
  have u y (m : y ∈ r.tables) : y.toGrid.table.id ∈ ids ys := mem_map_of_mem (h.symm.subset m)
  simp only [partition_eq_filter_filter, e, z, filter_eq_self.2 fun y m => decide_eq_true (u y m), found d h.subset]
  simpa using u
theorem gives_sitesOf {ts : List Grid.V} : Gives ((ts.flatMapM sitesOf.V : XV _) s r) n fun y _ => y = ((ts.flatMap (Site.on.V s.all), s), r) := by
  induction ts generalizing n with
  | nil => exact .pure rfl
  | cons t ts ih => rw [flatMapM_cons]; exact gives_next (m := ts.flatMapM sitesOf.V) (k := fun l => pure (_ ++ l)) ih fun _ _ _ e => .pure (e ▸ rfl)
theorem masking {y : Site.V} (G : y.Good) {a} (m : a ∈ y.mask) (θ) : Has (y.masked - a) θ fun η => (y.masked : Tensor.V).val θ η - a.val θ η :=
  (Has.self G.masked.1).sub (.self (G.mask a m))
/-- The plan z that the stage runs. -/
structure Completed (x : Plan.V) (s : Sites.V) (r : Relation.V) (n n' : ℕ) (z : Plan.V) (numbers : List Ruled.V) : Prop where
  same : ∃ more exact, more.Perm (r.tables ++ numbers) ∧ z = { x with
    closing := x.closing ++ more, exact, behind := r.tables.map (·.toGrid.table) ++ x.behind ++ numbers.map (·.toGrid.table) }
  (nodup : (ids numbers).Nodup) (good : ∀ a ∈ z.exact, a.Good)
  tables : ∀ t ∈ numbers, (t.Good ∧ t.hashed ∧ t.toGrid.table.coded = [] ∧ t.toGrid.card = Model.card ∧ t.rules = [] ∧ t.wholes = []) ∧
    t.toGrid.table.rules = [] ∧ n ≤ t.id ∧ t.id < n'
  sound : ∀ θ, Tame θ → (∀ a ∈ z.exact, ∀ η, InRange η → a.val θ η = 0) → (∀ a ∈ x.exact ++ s.copies.flatMap (·.exact), ∀ η, InRange η → a.val θ η = 0) ∧
    ∀ y ∈ seconds s r ++ x.sites, ∀ η, InRange η → y.At θ false η
  honest : ∀ θ, Tame θ → (∀ a ∈ x.exact ++ s.copies.flatMap (·.exact), ∀ η, InRange η → a.val θ η = 0) →
    (∀ y ∈ seconds s r ++ x.sites, ∀ η, InRange η → y.Gridded θ η ∧ y.At θ true η) → ∃ θ', Tame θ' ∧ (∀ i ∉ ids numbers, θ' i = θ i) ∧
    (∀ t ∈ numbers, ∃ P, θ' t.id = t.toGrid.fill P) ∧ ∀ a ∈ z.exact, ∀ η, InRange η → a.val θ' η = 0
  fixed : ∀ θ θ', Tame θ → Tame θ' → (∀ i ∈ ids numbers ++ (seconds s r ++ x.sites).flatMap (fun y => y.id :: y.reads) ++
    (x.exact ++ s.copies.flatMap (·.exact)).flatMap Tensor.reads.V, θ' i = θ i) → ∀ a ∈ z.exact, ∀ η, InRange η → a.val θ' η = a.val θ η
theorem gives_completed {weights integers rooted loose} (P : Plated first all ys) (S : Staged first all ys weights integers rooted loose x)
    (h : Between all s r n) (old : ∀ i ∈ x.here weights, i < n) (apart : ∀ i ∈ ids r.tables, i ∉ ids ys) :
    Gives (Plan.completed.V x s r) n fun y n' => (∃ numbers, Completed x s r n n' y.1.1.1 numbers) ∧ y.1.1.2 = ids s.copies ∧
      Between all y.1.2 y.2 n' ∧ y.2.tables = [] ∧ ∃ known, y.1.2 = { s with unchecked := [], copies := [], numbers := known } := by
  have sub : seconds s r ++ x.sites ⊆ s.all := append_subset.2 ⟨fun y m => let ⟨_, _, u⟩ := mem_flatMap.1 m; (mem_on.1 u).1, fun y m => h.all (S.among m)⟩
  have free y (m : y ∈ s.all) a (k : a ∈ y.mask) : y ∈ all ∧ ∀ t ∈ ys, y.id = t.id → t.hashed = false := by
    have u := (h.sites y m).2.1.resolve_right (by simp [Option.mem_def.1 k])
    exact ⟨u, fun t v e => (liesIn_iff.1 ((P.tables t v).2.2.2.1 y (mem_on.2 ⟨u, e⟩))).2.1.symm.trans ((P.sites y u).2.2.1.mask.1 (by simp [Option.mem_def.1 k])).2⟩
  have own {p : Tensor.V → Prop} : (∀ a ∈ x.closing.flatMap fun t => (Site.on.V s.all t.toGrid).flatMap Site.masking.V, p a) ↔
      ∀ y ∈ seconds s r ++ x.sites, ∀ a ∈ y.mask, p (y.masked - a) := by
    simp only [forall_mem_flatMap, Site.masking.V, forall_mem_map, Option.mem_toList, mem_on]
    refine ⟨fun k y m a u => ?_, fun k t m y u a v => k y (mem_append_right _ (S.checked y (free y u.1 a v).1 ?_)) a v⟩; swap
    · exact u.2 ▸ mem_map_of_mem (mem_filter.2 ⟨m, by simp [(free y u.1 a v).2 t (S.closes m) u.2]⟩)
    obtain ⟨v, w⟩ := free y (sub m) a u
    rcases mem_append.1 m with m' | m'
    · obtain ⟨t, o, e⟩ := mem_flatMap.1 m'; exact absurd (P.sites y v).2.2.2 (apart _ ((mem_on.1 e).2 ▸ mem_map_of_mem o))
    rcases mem_append.1 (S.sites y m').1 with o | o
    · obtain ⟨t, o, e⟩ := mem_map.1 ((mem_append.1 (S.roots.subset o)).elim (fun o => map_subset _ (filter_subset _ S.closes) o) (S.stays ·))
      simpa [w t (mem_filter.1 o).1 e.symm] using (mem_filter.1 o).2
    · obtain ⟨t, o, e⟩ := mem_map.1 o; exact k t (mem_filter.1 o).1 y ⟨sub m, e.symm⟩ a u
  have G y (m : y ∈ seconds s r ++ x.sites) := h.sites y (sub m)
  have rest : ∀ a ∈ x.exact ++ s.copies.flatMap (·.exact), a.Good ∧ ∀ i ∈ Tensor.reads.V a, i < n := forall_mem_append.2
    ⟨fun a m => ⟨S.good a (mem_append_right _ m), fun i u => old i ((S.exact a m).2 u)⟩, forall_mem_flatMap.2 h.copies⟩
  have same : s.unchecked.flatMap (Site.on.V s.all) = seconds s r := by
    have := congrArg (flatMap fun i => (s.all.filter (·.table.table.id = i)).sortBy (·.first ≤ ·.first)) h.unchecked
    rwa [ids, flatMap_map, flatMap_map] at this
  refine gives_next (Q := fun y m => y = _ ∧ n = m) (.pure ⟨rfl, rfl⟩) ?_; rintro _ _ - ⟨rfl, rfl⟩
  refine gives_lift (gives_takeUnhashed h.numbered.1 (Subset.refl _) h.unhashed) ?_; rintro _ _ l₁ rfl
  refine gives_next gives_sitesOf ?_; rintro _ _ l₂ rfl; dsimp only; rw [same]
  refine gives_next (gives_blocks h.cached ⟨h.numbered.1, fun y m => (h.numbered.2 y m).trans_le (l₁.trans l₂)⟩ (fun y m => ⟨(G y m).1, (G y m).2.2⟩) fun k m => ?_) ?_
  · obtain ⟨y, -, rfl⟩ := mem_map.1 (mem_eraseDups.1 m); unfold Site.squareWords.V; split <;> simp
  rintro ⟨⟨ts, _⟩, _⟩ _ l₃; dsimp only; rintro ⟨numbers, rules, known, Q, e, rfl, c, rfl⟩
  have new : ∀ i ∈ ids numbers, n ≤ i := forall_mem_map.2 fun t m => (l₁.trans l₂).trans (Q.tables t m).2.2.1
  have d : (ids (r.tables ++ numbers)).Nodup := by
   rw [ids, map_append]; exact nodup_append.2 ⟨h.numbered.1, Q.nodup,
    forall_mem_map.2 fun t m i u => ((h.numbered.2 t m).trans_le (new i u)).ne⟩
  refine gives_lift (gives_takeUnhashed d (subset_append_right ..) e) ?_; rintro _ _ l₄ rfl
  have p : (if x.last then r.tables ++ numbers else numbers ++ r.tables).Perm (r.tables ++ numbers) := by split; exacts [.rfl, perm_append_comm]
  refine gives_lift (gives_take d p (by split <;> rw [map_append, h.unchecked, e, ids, ids, ids, map_append]) h.rules) ?_
  rintro ⟨⟨_, _⟩, _⟩ _ l₅; dsimp only; rintro ⟨rfl, rfl⟩
  have masks θ θ' y (m : y ∈ seconds s r ++ x.sites) (u : ∀ i ∈ y.id :: y.reads, θ' i = θ i) a (v : a ∈ y.mask) η (o : InRange η) :
      (y.masked - a).val θ' η = (y.masked - a).val θ η := by
    rw [(masking (G y m).1 v _).2 η o, (masking (G y m).1 v _).2 η o]
    beta_reduce; rw [(G y m).1.masked.1.val_reads fun i k => u i (by simp [(G y m).1.masked.2.1 i k]),
      ((G y m).1.mask a v).val_reads fun i k => u i (by simp [Site.V.reads, Site.V.sums, Option.mem_def.1 v, k])]
  refine .pure ⟨⟨numbers, ⟨_, _, p, rfl⟩, Q.nodup, ?_, fun t m => (Q.tables t m).imp_right (.imp_right (by omega)), fun θ b z => ?_, fun θ b z k => ?_, fun θ θ' b b' k => ?_⟩,
    rfl, ⟨c, rfl, h.rules, h.all, fun y m => (h.sites y m).imp_right (.imp_right fun u i v => (u i v).trans_le (by omega)), rfl, rfl, ⟨.nil, nofun⟩, nofun, nofun⟩,
    rfl, known, by rw [h.exact]⟩
  all_goals simp only [h.exact, Array.empty_append, forall_mem_append (l₂ := rules), forall_mem_append (l₂ := x.exact), forall_mem_append (l₂ := flatMap _ s.copies), own] at *
  · exact ⟨⟨⟨fun y m a v => (masking (G y m).1 v 0).1, (rest.2 · · |>.1)⟩, (rest.1 · · |>.1)⟩, Q.good⟩
  · exact ⟨⟨z.1.2, z.1.1.2⟩, fun y m η o => ⟨Q.sound θ b z.2 y m (mem_eraseDups.2 (mem_map_of_mem m)) η o,
      fun a v => sub_eq_zero.1 (((masking (G y m).1 v θ).2 η o).symm.trans (z.1.1.1 y m a v η o)), nofun⟩⟩
  · obtain ⟨T, u, v⟩ := Q.honest θ b fun y m η o => ⟨(k y m η o).1, by
      rw [(G y m).1.psi.2.2 θ η o (b.whole _ _)]; convert ((k y m η o).2.2.2 rfl).1 using 2; ring⟩
    have low i (lt : i < n) : (if i ∈ ids numbers then T i else θ i) = θ i := if_neg fun c => lt.not_ge (new i c)
    have b' : Tame fun i => if i ∈ ids numbers then T i else θ i := fun i l w => by
      dsimp only; split; swap; · exact b i l w
      obtain ⟨t, m, rfl⟩ := mem_map.1 ‹_›; obtain ⟨P, p, e⟩ := u t m
      rw [e, Grid.V.fill]; split; swap; · exact .inl rfl
      obtain ⟨_, -, _, -, -, q⟩ := ‹∃ _, _›.choose_spec; exact p _ _ _ q
    exact ⟨_, b', fun i m => if_neg m, fun t m => (u t m).imp fun _ q => (if_pos (mem_map_of_mem m)).trans q.2,
      ⟨⟨fun y m a w η o => (masks θ _ y m (fun i q => low i ((G y m).2.2 i q)) a w η o).trans
        (((masking (G y m).1 w θ).2 η o).trans (sub_eq_zero.2 ((k y m η o).2.2.1 a w))),
      fun a m η o => ((rest.2 a m).1.val_reads fun i q => low i ((rest.2 a m).2 i q)).trans (z.2 a m η o)⟩,
      fun a m η o => ((rest.1 a m).1.val_reads fun i q => low i ((rest.1 a m).2 i q)).trans (z.1 a m η o)⟩, v _ b' low fun i m => if_pos m⟩
  · rw [forall_mem_append, forall_mem_flatMap, forall_mem_append (l₁ := x.exact)] at k
    exact ⟨⟨⟨fun y m => masks θ θ' y m fun i q => k.1 i (mem_append_right _ (mem_flatMap.2 ⟨y, m, q⟩)),
      fun a m η _ => (rest.2 a m).1.val_reads (k.2.2 a m)⟩, fun a m η _ => (rest.1 a m).1.val_reads (k.2.1 a m)⟩, Q.fixed θ θ' b b' k.1⟩
theorem AllStaged.mem {weights integers rooted loose plans} (S : AllStaged first all ys weights integers rooted loose plans) (m : x ∈ plans) :
    ∃ rooted loose, Staged first all ys weights integers rooted loose x := by
  induction m generalizing rooted loose with
  | head => exact ⟨_, _, S.1⟩
  | tail _ _ ih => exact ih S.2
theorem Staged.under {weights integers rooted loose} (S : Staged first all ys weights integers rooted loose x) (le : first ≤ n) (h : ∀ y ∈ ys, y.id < n) :
    ∀ i ∈ x.here weights, i < n := by
  have k {p} : ∀ i ∈ ids (ys.filter p), i < n := forall_mem_map.2 fun y m => h y (mem_filter.1 m).1
  have c {p} : ∀ i ∈ ids (x.closing.filter p), i < n := forall_mem_map.2 fun y m => h y (S.closes (mem_filter.1 m).1)
  simp only [Plan.V.here, Plan.V.left, forall_mem_append]
  exact ⟨⟨c, c⟩, ⟨fun i m => (S.low i m).trans_le le, fun i m => k i (S.stays m)⟩, fun i m => k i (S.free m)⟩
theorem Scheduled.between {plans weights integers rooted} (h : Scheduled first plans s r n) (le : first ≤ n)
    (S : AllStaged first s.all (closings plans) weights integers rooted [] plans) (all : ∀ y ∈ s.all, ∃ x ∈ plans, y ∈ x.sites) : Between s.all s r n := by
  obtain ⟨a, b, c, d, e, f⟩ := h.left
  refine ⟨h.cached, a, e, Subset.refl _, fun y m => ⟨(h.sites y m).1, .inl m, ?_⟩, by simp [b, d, ids], by simp [f, d, ids], by simp [NumberedTables, d, ids],
    by simp [d], by simp [c]⟩
  obtain ⟨x, u, v⟩ := all y m; obtain ⟨_, _, T⟩ := S.mem u; have o := T.under le fun y m => (h.tables y m).2.2
  refine forall_mem_cons.2 ⟨o _ ?_, fun i k => o i ((T.sites y v).2 k)⟩
  have := (mem_append.1 (T.sites y v).1).imp_left (T.roots.subset ·)
  simp only [Plan.V.here, Plan.V.left, mem_append] at this ⊢; tauto
end Readable.Direct.Dy
