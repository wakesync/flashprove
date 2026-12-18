-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The plan runs along all moves. -/
import Direct.HonestPlanRig
import Direct.HonestPlanRun
import KL.FastPlan
import KL.CompleteRun
noncomputable section
open scoped Classical
namespace Readable.Direct.Rig
open KL Function
local notation "F" => ZMod prime
variable {R : Rig} {say : ℕ → Scene → Hid → List ℕ → F} {slots : ℕ} {cfg : Config} {h : KL.Mind} {owed : Props} {plan : Plan} {a b : List Move}
local infixr:60 " ⊳ " => List.Subset.trans
def ends : Move → Bool | .assert .. | .trust .. => true | _ => false

theorem run_keeps {y} : ∀ {b : List Move} {z}, run cfg b z = some y → z.fixed ⊆ y.fixed ∧ z.shown ⊆ y.shown ∧ (∀ i ∈ z.ids, i ∈ y.shown → i ∈ z.shown) ∧
    ∀ m ∈ b, ∀ i ∈ m.news, i ∉ z.ids ∧ i ∈ y.ids
  | [], _, e => Option.some.inj e ▸ ⟨fun _ => id, fun _ => id, fun _ _ => id, nofun⟩
  | m :: b, z, e => by
    obtain ⟨x, s, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨k1, k2, k3, k4⟩ := run_keeps e
    have s := step_cases s
    exact ⟨s.fixed_sub ⊳ k1, s.shown ⊳ k2, fun i u v => s.shown_old i u (k3 i (s.ids u) v),
      List.forall_mem_cons.2 ⟨fun i u => ⟨s.news.2.2 i u, List.map_subset _ k1 (s.cp_news u)⟩, fun m u i v => (k4 m u i v).imp_left (mt (s.ids ·))⟩⟩
theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, (f x).isSome) → (l.mapM f).isSome
  | [], _ => rfl
  | x :: l, k => by
    obtain ⟨_, u⟩ := Option.isSome_iff_exists.1 (k x (.head _))
    obtain ⟨_, v⟩ := Option.isSome_iff_exists.1 (mapM_some fun y m => k y (.tail _ m))
    simp [u, v]
/-- These arrays have a bound. -/
def Bound (h : KL.Mind) (l : List ℕ) : Prop := l ⊆ h.dep.map (·.1)
theorem Bound.deps {l} (k : Bound h l) : (h.look.deps l).isSome := by
  rw [Look.deps, Option.isSome_map]
  exact mapM_some fun i m => by obtain ⟨q, u, rfl⟩ := List.mem_map.1 (k m); exact List.lookup_isSome_iff.2 ⟨q, u, beq_self_eq_true _⟩
theorem Bound.terms {ts} (k : Bound h (ids ts)) (no : ∀ q ∈ h.made, ¬q.2 matches .scalars ..) : (h.look.bound ts).isSome := by
  rw [Look.bound, Option.isSome_map]
  refine mapM_some fun f m => ?_
  obtain ⟨t, u, v⟩ := List.mem_flatMap.1 m
  unfold Look.reach; split; · rfl
  exact Bound.deps fun i x => k (mem_ids.2 ⟨t, u, _, v, x⟩)
theorem Bound.up {l h'} (k : Bound h l) (s : h.dep ⊆ h'.dep) : Bound h' l := k ⊳ (List.map_subset _ s)

variable (R a b h) in
/-- Behind the moves a and ahead of b. -/
structure At : Prop where
  (left : h.left = b) (ran : run R.cfg b h.z = some R.fin) (now : h.z.now = (drawsOf a).length)
  apart : (h.made.map (·.1)).Nodup
  plain : ∀ q ∈ h.made, ¬q.2 matches .scalars ..
  shown : R.shownAt a ⊆ h.z.shown
  bound : Bound h (h.z.shown ++ h.z.oracles)
  hot : ∀ M t n, .oneHot M t n ∈ h.z.sure → .oneHot M t n ∈ h.facts
  dep : R.start.dep ⊆ h.dep
  facts : R.start.facts ⊆ h.facts ∧ ∀ m ∈ a, m.facts ⊆ h.facts
  draws : ∀ r, ∀ d ∈ (drawsOf a)[r]?, (r, d) ∈ h.draws
  all : R.start.all.sub h.all
  defined : ∀ id ps ts, .define id ps ts ∈ a → equal (leaf id ps) ts ∈ h.all.claims
  opened : ∀ id f M s i r, .query id f M s i r ∈ a → picked id (leaf M [s, i]) f s i [r] ∈ h.all.claims ∧ .oneHot M (s.top + 1) (i.top + 1) ∈ h.facts
theorem At.own (k : At R h a b) {id how} (needs : (h.look.needs how).isSome) (new : id ∉ h.ids) (fit : how.ok h.z.now slots (2 ^ 64))
    (no : ¬how matches .scalars ..) : ∃ h', h.step R.cfg owed plan slots (2 ^ 64) (.own id how) = some h' ∧ At R h' a b ∧ h'.z = h.z ∧
      h'.made = (id, how) :: h.made ∧ h.dep ⊆ h'.dep ∧ Bound h' [id] := by
  obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 needs
  have f : h.facts ⊆ how.facts id ++ h.facts := List.subset_append_right ..
  have c : h.all.claims ⊆ h.all.claims ++ how.claims id := List.subset_append_left ..
  rw [KL.Mind.step, e, Option.bind_some, if_pos ⟨new, fit⟩]
  refine ⟨_, rfl, ?_, rfl, rfl, List.subset_cons_self .., by simp [Bound]⟩
  exact { k with
    apart := List.nodup_cons.2 ⟨mt (List.mem_append_right _) new, k.apart⟩, plain := List.forall_mem_cons.2 ⟨no, k.plain⟩
    bound := k.bound.up (List.subset_cons_self ..), hot := fun _ _ _ m => f (k.hot _ _ _ m), dep := k.dep ⊳ (List.subset_cons_self ..)
    facts := ⟨k.facts.1 ⊳ f, fun m u => (k.facts.2 m u) ⊳ f⟩, all := ⟨k.all.1 ⊳ c, k.all.2 ⊳ (List.subset_append_left ..)⟩
    defined := fun _ _ _ m => c (k.defined _ _ _ m), opened := fun _ _ _ _ _ _ m => (k.opened _ _ _ _ _ _ m).imp (c ·) (f ·) }
theorem At.owns : ∀ (l : List (ℕ × How)) {h}, At R h a b → (l.map (·.1)).Nodup → (∀ q ∈ l, (∀ g : KL.Mind, h.dep ⊆ g.dep → (g.look.needs q.2).isSome) ∧ q.1 ∉ h.ids ∧
      (∀ now, q.2.ok now slots (2 ^ 64)) ∧ ¬q.2 matches .scalars ..) → ∃ h', (making l).foldlM (fun h x => h.step R.cfg owed plan slots (2 ^ 64) x) h = some h' ∧
      At R h' a b ∧ h'.made = l.reverse ++ h.made ∧ h.dep ⊆ h'.dep ∧ Bound h' (l.map (·.1))
  | [], h, k, _, _ => ⟨h, rfl, k, rfl, fun _ => id, nofun⟩
  | q :: l, h, k, apart, each => by
    obtain ⟨u1, u2, u3, u4⟩ := each q (.head _)
    obtain ⟨g, e, k, z, made, dep, me⟩ := k.own (owed := owed) (plan := plan) (u1 _ fun _ => id) u2 (u3 _) u4
    obtain ⟨h', e', k', made', dep', all⟩ := At.owns l k (List.nodup_cons.1 apart).2 fun x m => (each x (.tail _ m)).imp (fun u g s => u g (dep ⊳ s)) <| .imp_left fun n c => by
      simp only [KL.Mind.ids, z, made, List.map_cons, List.mem_append, List.mem_cons] at c n
      exact c.elim (n <| .inl ·) (·.elim (fun e => (List.nodup_cons.1 apart).1 (List.mem_map.2 ⟨x, m, e⟩)) (n <| .inr ·))
    exact ⟨h', by rw [making, List.map_cons, List.foldlM_cons, e]; exact e', k', by simp [made', made], dep ⊳ dep',
      List.cons_subset.2 ⟨me.up dep' (.head _), all⟩⟩

theorem drawsOf_snoc (m) : drawsOf (a ++ [m]) = drawsOf a ++ drawsOf [m] := List.filterMap_append
theorem shownAt_snoc (m) : R.shownAt (a ++ [m]) = R.shownAt a ++ showsOf m := by simp [shownAt]
theorem shows_news (m : Move) : showsOf m ⊆ m.news := by unfold showsOf; split <;> simp [Move.news, ghostLeaf]
/-- A move that takes a leaf of the plan. -/
theorem At.keep {m id shape how} (k : At R h a (m :: b)) (takes : m.takes = some (id, some shape)) (made : h.made.lookup id = some how)
    (fit : how.shape = some shape ∧ (width id = 16 ∨ how.short)) (me : Bound h [id]) : ∃ h', h.step R.cfg owed plan slots (2 ^ 64) (.next true 0) = some h' ∧
      At R h' (a ++ [m]) b ∧ h'.made = h.made ∧ h'.dep = h.dep ∧ id ∈ h'.z.ids := by
  obtain ⟨z, s, ran⟩ := Option.bind_eq_some_iff.1 k.ran
  refine ⟨{ h with z, left := b }, by simp [KL.Mind.step, k.left, s, takes, made, fit], ?_⟩
  have s := step_cases s
  have none : m.facts = [] ∧ drawsOf [m] = [] ∧ z.now = h.z.now ∧ z.sure = h.z.sure ∧ showsOf m ⊆ z.shown ∧ z.shown ++ z.oracles ⊆ id :: (h.z.shown ++ h.z.oracles) ∧
      id ∈ z.ids ∧ (∀ i ps ts, .define i ps ts ≠ m) ∧ ∀ i f M s u r, .query i f M s u r ≠ m := by
    cases s <;> simp [Move.takes] at takes <;> obtain ⟨rfl, -⟩ := takes <;> simp +contextual [Move.facts, drawsOf, showsOf, KL.State.ids, List.subset_def, or_imp]
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := none
  have d : drawsOf (a ++ [m]) = drawsOf a := by rw [drawsOf_snoc, n2, List.append_nil]
  refine ⟨{ k with left := rfl, ran, now := d ▸ n3.trans k.now, shown := ?_, bound := ?_, hot := n4 ▸ k.hot, facts := ?_, draws := d ▸ k.draws, defined := ?_, opened := ?_ }, rfl, rfl, n7⟩
  · exact shownAt_snoc m ▸ List.append_subset.2 ⟨k.shown ⊳ s.shown, n5⟩
  · exact n6 ⊳ (List.cons_subset.2 ⟨me (.head _), k.bound⟩)
  · exact ⟨k.facts.1, List.forall_mem_append.2 ⟨k.facts.2, List.forall_mem_singleton.2 (n1 ▸ nofun)⟩⟩
  · exact fun _ _ _ u => k.defined _ _ _ (by simpa [n8] using u)
  · exact fun _ _ _ _ _ _ u => k.opened _ _ _ _ _ _ (by simpa [n9] using u)
/-- A move that runs by itself. -/
theorem At.pass {m} (k : At R h a (m :: b)) (kind : m.plain ∨ ends m) (takes : ∀ q ∈ m.takes, q.2 = none) (new : ∀ i ∈ m.news, i ∉ h.ids)
    (seen : showsOf m ⊆ R.fin.shown) : ∃ h', h.step R.cfg owed plan slots (2 ^ 64) (.next false 0) = some h' ∧ At R h' (a ++ [m]) b ∧ h'.made = h.made ∧ h.dep ⊆ h'.dep := by
  obtain ⟨z, s, ran⟩ := Option.bind_eq_some_iff.1 k.ran
  rw [KL.Mind.step, k.left, List.head?_cons, Option.bind_some, s, Option.bind_some, if_pos ⟨new, takes⟩]
  refine ⟨_, rfl, ?_, rfl, List.subset_append_right ..⟩
  have s := step_cases s
  have f : h.facts ⊆ m.facts ++ h.facts := List.subset_append_right ..
  have shows : showsOf m ⊆ z.shown := fun i u => (run_keeps ran).2.2.1 i (s.cp_news (shows_news m u)) (seen u)
  have key : z.now = h.z.now + (drawsOf [m]).length ∧ m.draws h.z.now = (drawsOf [m]).map (h.z.now, ·) ∧ (drawsOf [m]).length ≤ 1 ∧
      (∀ x ∈ z.sure, x ∈ m.facts ∨ x ∈ h.z.sure) ∧ ∀ i ∈ z.shown ++ z.oracles, i ∈ (h.look.newDeps m).map (·.1) ∨ i ∈ h.z.shown ++ h.z.oracles := by
    have one {id : ℕ} {o : Option ℕ} (x : o.isSome) : (o.toList.map (id, ·)).map (·.1) = [id] := by cases o; exacts [(nomatch x), rfl]
    have sub {l} (x : l ⊆ h.z.shown) : Bound h l := x ⊳ List.subset_append_left .. ⊳ k.bound
    cases s
    case draw => simp +contextual [drawsOf, Move.draws, Move.facts, Look.newDeps, comp_def, or_imp]
    case query hf _ hM _ _ =>
      refine ⟨rfl, rfl, Nat.zero_le _, fun _ => .inr, ?_⟩
      rw [Look.newDeps, one (Bound.deps (List.cons_subset.2 ⟨k.bound (List.mem_append_right _ hf), sub (List.cons_subset.2 ⟨hM, List.nil_subset _⟩)⟩))]; simp
    case define =>
      refine ⟨rfl, rfl, Nat.zero_le _, fun _ => .inr, ?_⟩
      dsimp only; split; swap; · exact fun _ => .inr
      rw [Look.newDeps, one ((sub ‹_›).terms k.plain)]; simp
    case ghost =>
      have hq := ‹ghostLeaf _ = _›
      clear * - hq sub
      refine ⟨rfl, rfl, Nat.zero_le _, by simp +contextual [Move.facts], ?_⟩
      dsimp only; split; swap; · exact fun _ => .inr
      rename_i told
      revert told hq; cases ‹KL.Fact› <;> intro hq told <;> try cases told
      cases hq
      obtain ⟨d, e⟩ := Option.isSome_iff_exists.1 (sub (l := Ghost.ids ‹_›) (by
        simp only [Fact.told, Option.isSome_ite] at told; simp only [decide_eq_true_eq] at told; exact told.2.2)).deps
      simp +contextual [Look.newDeps, ghostLeaf, e]
    case send | commit => cases takes _ rfl
    case assert | trust => exact ⟨rfl, rfl, Nat.zero_le _, fun _ => .inr, fun _ => .inr⟩
    all_goals rcases kind with x | x <;> cases x
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  have c : h.all.claims ⊆ ((h.gained R.cfg 0 z m false).add h.all).claims := List.subset_append_right ..
  refine { k with
    left := rfl, ran, now := by rw [drawsOf_snoc, List.length_append, ← k.now]; exact k1
    shown := shownAt_snoc m ▸ List.append_subset.2 ⟨k.shown ⊳ s.shown, shows⟩
    bound := fun i u => List.map_append ▸ List.mem_append.2 ((k5 i u).imp_right (k.bound ·))
    hot := fun _ _ _ u => List.mem_append.2 ((k4 _ u).imp_right (k.hot _ _ _)), dep := k.dep ⊳ (List.subset_append_right ..)
    facts := ⟨k.facts.1 ⊳ f, List.forall_mem_append.2 ⟨fun x u => (k.facts.2 x u) ⊳ f, List.forall_mem_singleton.2 (List.subset_append_left ..)⟩⟩
    all := ⟨k.all.1 ⊳ c, k.all.2 ⊳ (List.subset_append_right ..)⟩, draws := fun r d u => ?_, defined := fun _ _ _ u => ?_, opened := fun _ _ _ _ _ _ u => ?_ }
  · rw [drawsOf_snoc, Option.mem_def, List.getElem?_append] at u
    split at u; · exact List.mem_append_right _ (k.draws r d u)
    obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.1 u
    exact List.mem_append_left _ (k2 ▸ List.mem_map.2 ⟨d, List.mem_of_getElem? u, by rw [k.now]; congr; omega⟩)
  · rcases List.mem_append.1 u with u | u; · exact c (k.defined _ _ _ u)
    cases List.mem_singleton.1 u
    simp [KL.Mind.gained, KL.Mind.gains, Props.sub, Props.add]
  · rcases List.mem_append.1 u with u | u; · exact (k.opened _ _ _ _ _ _ u).imp (c ·) (f ·)
    cases List.mem_singleton.1 u
    cases s with | query _ _ _ _ hot => exact ⟨by simp [KL.Mind.gained, KL.Mind.gains, Props.sub, Props.add, k.hot _ _ _ hot], f (k.hot _ _ _ hot)⟩

/-- The numbers that later moves and their drafts take are free. -/
def Free (h : KL.Mind) (b : List Move) : Prop := ∀ m ∈ b, ∀ i ∈ m.news, i ∉ h.made.map (·.1) ∧ draftId i ∉ h.made.map (·.1)
theorem Ok.cut (ok : R.Ok) {m} (e : R.start.left = a ++ m :: b) : (∃ c, R.P.moves = a ++ m :: c) ∨ ends m := by
  obtain ⟨goal, checks, l⟩ := ok.left
  rcases List.append_eq_append_iff.1 (l.symm.trans e) with ⟨x, -, u⟩ | ⟨_ | ⟨_, c⟩, u, v⟩
  · have : m ∈ [Move.assert 0 goal true, .trust 0 ⟨checks, []⟩] := u ▸ by simp
    rcases this with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> exact .inr rfl
  · cases v; exact .inr rfl
  · cases v; exact .inl ⟨c, u⟩
theorem At.recipe (k : At R h a b) (held : Bound h (R.secrets.map (·.1))) (id shape) : (h.look.needs (R.recipe say a id shape)).isSome ∧
    (R.recipe say a id shape).ok h.z.now slots (2 ^ 64) := by
  refine ⟨Bound.terms (fun i m => ?_) k.plain, How.any_ok (fun x m => ?_) (anyAxes_nodup _)⟩
  · obtain ⟨q, u, rfl⟩ := List.mem_map.1 (anyTerms_ids.1 m)
    exact (List.mem_append.1 u).elim (fun u => k.bound (List.mem_append_left _ (k.shown (of_decide_eq_true (List.mem_filter.1 u).2)))) (held <| List.mem_map_of_mem ·)
  · simp only [Ken.names, ken, List.mem_map, List.mem_flatMap] at m
    obtain ⟨_, ⟨q, u, _, -, rfl⟩, rfl⟩ := m
    exact k.now ▸ (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 u)).1
theorem along_runs (ok : R.Ok) : ∀ (b a : List Move) {h}, R.start.left = a ++ b → At R h a b → Free h b → Bound h (R.secrets.map (·.1)) →
    ∃ h', (R.along say a b).foldlM (fun h x => h.step R.cfg owed plan slots (2 ^ 64) x) h = some h' ∧ At R h' R.start.left []
  | [], a, h, e, k, _, _ => ⟨h, rfl, by rwa [e, List.append_nil]⟩
  | m :: b, a, h, e, k, free, held => by
    have later := (run_keeps k.ran).2.2.2
    have small {i} (u : i ∈ R.fin.ids) : i < 2 ^ 44 ∨ i % 8 = 0 := ok.small i (by simp [u])
    have new i (u : i ∈ m.news) : i ∉ h.ids := fun x => (List.mem_append.1 x).elim (later m (.head _) i u).1 (free m (.head _) i u).1
    have go {g} := along_runs ok b (a ++ [m]) (h := g) (by simp [e])
    by_cases takes : ∀ q ∈ m.takes, q.2 = none
    · obtain ⟨g, s, k, made, dep⟩ := k.pass (owed := owed) (plan := plan) (slots := slots) ((ok.cut e).imp_left fun ⟨c, u⟩ => List.all_eq_true.1 ok.plain m (by simp [u])) takes new
        ((ok.cut e).elim (fun ⟨c, u⟩ i v => ok.shown (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, by simp [u], v⟩))) fun x => by cases m <;> cases x <;> exact nofun)
      have : R.owns say a m = [] ∧ m.takes.any (·.2.isSome) = false := by
        unfold owns; rcases u : m.takes with _ | ⟨_, _ | _⟩; exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nomatch takes _ u]
      rw [along, this.1, this.2, making, List.map_nil, List.nil_append, List.foldlM_cons, s]
      exact go k (fun x u => made ▸ free x (.tail _ u)) (held.up dep)
    obtain ⟨id, shape, takes⟩ : ∃ id shape, m.takes = some (id, some shape) := by
      rcases u : m.takes with _ | ⟨_, _ | _⟩ <;> simp [u] at takes ⊢
    obtain ⟨c, cut⟩ := (ok.cut e).resolve_right fun x => by cases m <;> cases x <;> cases takes
    have me : id ∈ m.news := by cases m <;> simp_all [Move.takes, Move.news]
    have low := small (later m (.head _) id me).2
    obtain ⟨g, how, s, k, made, fit, keys, dep, bound⟩ : ∃ g how, (making (R.owns say a m)).foldlM (fun h x => h.step R.cfg owed plan slots (2 ^ 64) x) h = some g ∧
        At R g a (m :: b) ∧ g.made.lookup id = some how ∧ (how.shape = some shape ∧ (width id = 16 ∨ how.short)) ∧
        g.made.map (·.1) ⊆ id :: draftId id :: h.made.map (·.1) ∧ h.dep ⊆ g.dep ∧ Bound g [id] := by
      obtain ⟨r1, r2⟩ := k.recipe (say := say) (slots := slots) held id shape
      simp only [owns, takes]
      rcases sp : R.special.lookup id with _ | how <;> simp only [Option.elim]
      split
      · obtain ⟨g, s, k, -, made, dep, bound⟩ := k.own (owed := owed) (plan := plan) r1 (new id me) r2 nofun
        exact ⟨g, R.recipe say a id shape, by simpa [making] using s, k, by simp [made], ⟨congrArg some (tops_anyAxes _), .inl ‹_›⟩, by simp [made], dep, bound⟩
      · obtain ⟨g, s, k, z, made, dep, bound⟩ := k.own (owed := owed) (plan := plan) (id := draftId id) r1 (fun x => (List.mem_append.1 x).elim
          (fun x => by have := small (List.map_subset _ (run_keeps k.ran).1 x); unfold draftId at this; omega) (free m (.head _) id me).2) r2 nofun
        obtain ⟨g', s', k, -, made', dep', bound'⟩ := k.own (owed := owed) (plan := plan) (id := id) (how := .narrow (draftId id) (anyAxes shape)) (slots := slots)
          (Bound.deps (How.narrow_reads ▸ bound)) (fun x => new id me (by
            simp only [KL.Mind.ids, z, made, List.map_cons, List.mem_append, List.mem_cons] at x ⊢
            exact x.imp_right (·.resolve_left (by unfold draftId; omega)))) How.narrow_ok nofun
        exact ⟨g', .narrow (draftId id) (anyAxes shape), by simp [making, s, s', -Nat.reducePow], k, by simp [made'], ⟨congrArg some (tops_anyAxes _), .inr rfl⟩, by simp [made', made], dep ⊳ dep', bound'⟩
      · obtain rfl : m = .send id shape := by
          cases m <;> simp [Move.takes] at takes
          · simp [takes]
          · cases takes.1; cases sp.symm.trans (ok.unspecial _ _ _ (cut ▸ List.mem_append_right _ (.head _))).1
        obtain ⟨w, form, kind, fit, reads⟩ := (ok.special _ _ _ _ cut).2 how sp
        have : Bound h how.reads := fun i u => (List.mem_append.1 (reads i u)).elim (k.bound <| List.mem_append_left _ <| k.shown ·) (List.map_subset _ k.dep ·)
        obtain ⟨g, s, k, -, made, dep, bound⟩ := k.own (owed := owed) (plan := plan) (how := how) (slots := slots)
          (by cases how <;> first | cases kind; done | exact this.terms k.plain | exact this.deps) (new id me) (fit ..) (by cases how <;> first | cases kind; done | nofun)
        exact ⟨g, _, by simpa [making] using s, k, by simp [made], ⟨form, .inl w⟩, by simp [made], dep, bound⟩
    obtain ⟨g', s', k', made', dep', old⟩ := k.keep (owed := owed) (plan := plan) (slots := slots) takes made fit bound
    rw [along, takes, List.foldlM_append, s]
    simp only [Option.any_some, Option.isSome_some, Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, s']
    refine go k' (fun x u i v => ?_) (held.up (dep' ▸ dep))
    have ne : i ≠ id := fun x' => ((run_keeps k'.ran).2.2.2 x u i v).1 (x' ▸ old)
    have lt := small (later x (.tail _ u) i v).2
    refine (free x (.tail _ u) i v).imp (mt fun y => ?_) (mt fun y => ?_) <;> have := keys (made' ▸ y) <;>
      simp only [List.mem_cons, draftId] at this <;> exact (this.resolve_left (by omega)).resolve_left (by omega)
theorem along_owns {m c} : ∀ (d a : List Move), making (R.owns say (a ++ d) m) ⊆ R.along say a (d ++ m :: c)
  | [], a => by rw [List.append_nil]; exact List.subset_append_left ..
  | x :: d, a => fun _ u => List.mem_append_right _ (.tail _ (along_owns d (a ++ [x]) (by simpa using u)))
theorem firsts_keys {q} (ok : R.Ok) (m : q ∈ R.firsts) : ¬(q.1 < 2 ^ 44 ∨ q.1 % 8 = 0) ∧ q.1 % 8 ≠ 4 ∧ q.1 % 8 ≠ 6 := by
  have : cellSlots = 2 ^ 44 := by unfold cellSlots; rfl
  simp only [firsts, List.mem_append, List.mem_map, List.mem_range] at m
  rcases m with (⟨s, u, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, u, rfl⟩) | ⟨x, u, rfl⟩
  iterate 3 simp only [tapeId, longId, Bool.toNat_false, Bool.toNat_true]; omega
  have := ok.small x.1 (List.mem_append_right _ (List.mem_map_of_mem u))
  simp only [witnessId]; omega
theorem own_along {i how} : ∀ {b a}, .own i how ∈ R.along say a b → ∃ m ∈ b, ∃ j ∈ m.news, i = j ∨ i = draftId j
  | m :: b, a, u => by
    rcases List.mem_append.1 u with u | _ | ⟨_, u⟩; swap; · exact (own_along u).imp fun _ => .imp_left (.tail _)
    obtain ⟨⟨_, _⟩, v, ⟨⟩⟩ := List.mem_map.1 u
    unfold owns at v; split at v; swap; · cases v
    rename_i id _ takes
    refine ⟨m, .head _, id, by cases m <;> simp_all [Move.takes, Move.news], ?_⟩
    cases e : R.special.lookup id <;> simp only [e, Option.elim] at v <;> [split at v; skip] <;> simp at v <;> tauto
theorem hoping_runs : ∀ (l : List ℕ) {h : KL.Mind}, (∀ q ∈ l, flagId q ∈ h.ids ∧ flagId q ∉ cfg.own) → (l.map (.hope <| raised ·)).foldlM
    (fun h x => h.step cfg owed plan slots (2 ^ 64) x) h = some { h with all := h.all.add ⟨[], l.map raised⟩ }
  | [], _, _ => by simp [Props.add]
  | q :: l, h, k => by
    rw [List.map_cons, List.foldlM_cons, KL.Mind.step, if_pos ⟨List.cons_subset.2 ⟨(k q (.head _)).1, nofun⟩, List.forall_mem_singleton.2 (k q (.head _)).2⟩]
    exact (hoping_runs l (h := { h with all := h.all.add ⟨[], [raised q]⟩ }) fun x m => k x (.tail _ m)).trans (by simp [Props.add])
theorem Ok.primed (ok : R.Ok) {q} (m : q ∈ R.primes) : q ∈ drawn R.P.moves ∧ ∀ x ∈ madeIn R.P.moves, x.1 = q → x.2.2 = .prime := by
  obtain ⟨x, u, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 (List.mem_ite_nil_left.1 m).2); exact ((ok.late.2 x (List.mem_filter.1 u).1).2 (of_decide_eq_true (List.mem_filter.1 u).2)).2
theorem primes_apart : R.primes.Nodup := by unfold primes; split; exacts [.nil, List.nodup_dedup _]

/-- **The walk.** -/
theorem walk (ok : R.Ok) (room : 2 ^ 44 ≤ slots) (owed plan) : ∃ h, (R.walking say).foldlM
    (fun h a => h.step R.cfg owed plan slots (2 ^ 64) a) R.start = some h ∧ R.Walked say h := by
  have top : cellSlots = 2 ^ 44 := by unfold cellSlots; rfl
  have small {i} (u : i ∈ R.fin.ids) : i < 2 ^ 44 ∨ i % 8 = 0 := ok.small i (by simp [u])
  have first : At R R.start [] R.start.left := ⟨rfl, ok.ran, ok.now, ok.made.1, fun q m => (ok.made.2.2 q m).1, by simp [shownAt, ok.play.1],
    ok.play.1 ▸ fun i m => ok.dep.1 i (List.mem_append_left _ m), fun _ _ _ m => absurd m (ok.cool _ _ _), fun _ => id, ⟨fun _ => id, nofun⟩, nofun, ⟨fun _ => id, fun _ => id⟩, nofun, nofun⟩
  obtain ⟨g, s, k, made, dep, bound⟩ := first.owns (owed := owed) (plan := plan) (slots := slots) R.firsts (by
    have one (b) : ((List.range cellSlots).map (tapeId b)).Nodup := List.nodup_range.map fun x y e => by unfold tapeId at e; omega
    simp only [firsts, List.map_append, List.map_map, comp_def, List.nodup_append, List.mem_append, List.mem_map, List.mem_range]
    refine ⟨⟨one _, ⟨one _, List.nodup_range.map fun x y e => by unfold longId at e; omega, ?_⟩, ?_⟩, by simpa [comp_def] using ok.made.2.1.map (f := witnessId) fun _ _ e => by unfold witnessId at e; omega, ?_⟩
    · rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩; simp only [tapeId, longId, Bool.toNat_true]; omega
    · rintro _ ⟨_, -, rfl⟩ _ (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) <;> simp only [tapeId, longId, Bool.toNat_false, Bool.toNat_true] <;> omega
    · rintro _ (⟨_, u, rfl⟩ | ⟨_, u, rfl⟩ | ⟨_, u, rfl⟩) _ ⟨_, -, rfl⟩ <;> simp only [tapeId, longId, witnessId, Bool.toNat_false, Bool.toNat_true] <;> omega) fun q m => by
    refine (and_left_comm.1 ⟨fun x => (firsts_keys ok m).1 ((List.mem_append.1 x).elim (small <| List.map_subset _ (run_keeps ok.ran).1 ·)
      fun x => ok.small _ (List.mem_append_left _ (List.mem_append_right _ x))), ?_⟩)
    simp only [firsts, List.mem_append, List.mem_map, List.mem_range] at m
    rcases m with (⟨s, u, rfl⟩ | ⟨s, u, rfl⟩ | ⟨s, u, rfl⟩) | ⟨x, u, rfl⟩
    iterate 3 exact ⟨fun _ _ => rfl, fun _ => decide_eq_true ⟨by omega, by decide⟩, nofun⟩
    exact ⟨fun _ _ => rfl, fun _ => rfl, nofun⟩
  obtain ⟨goal, checks, left⟩ := ok.left
  obtain ⟨h, s', k⟩ := along_runs (say := say) (owed := owed) (plan := plan) (slots := slots) ok R.start.left [] rfl k (fun m u i v => by
    have lt := small ((run_keeps ok.ran).2.2.2 m u i v).2
    have u : m ∈ R.P.moves := (List.mem_append.1 (left ▸ u : m ∈ trusting ..)).resolve_right (by rintro (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩) <;> cases v)
    simp only [made, List.mem_map, List.mem_append, List.mem_reverse, draftId]
    refine ⟨?_, ?_⟩ <;> rintro ⟨q, x | x, e⟩
    · have := firsts_keys ok x; omega
    · exact (ok.made.2.2 q x).2 m u (e ▸ v)
    · have := firsts_keys ok x; omega
    · have := ok.small q.1 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem x))); omega) fun i u => by
    simp only [secrets, List.append_assoc, List.map_append, List.mem_append] at u
    rcases u with u | u | u | u | u | u
    · obtain ⟨q, v, rfl⟩ := List.mem_map.1 u
      exact List.mem_map_of_mem (f := (·.1)) (dep (ok.dep.2 q v))
    iterate 4 exact bound (by simp [firsts, tapeKen, comp_def] at u ⊢; simp only [u, true_or, or_true])
    exact List.map_subset _ dep (ok.dep.1 i (List.mem_append_right _ (by simpa using u)))
  have sub : R.P.moves ⊆ R.start.left := left ▸ List.subset_append_left ..
  have below := (KL.Mind.cp_run_below s').2.2.1
  have big q (u : flagId q ∈ R.fin.ids) : False := by have := small u; unfold flagId at this; omega
  obtain ⟨f, t, k, more, -⟩ := k.owns (owed := owed) (plan := plan) (slots := slots) R.flags (by
    simpa only [flags, List.map_map] using primes_apart.map fun x y e => by simp only [comp, flagId] at e; omega) (List.forall_mem_map.2 fun q m => by
    refine ⟨fun g s => Option.isSome_map.trans (Bound.deps (List.cons_subset.2 ⟨k.bound.up s (List.mem_append_left _
      (Option.some.inj k.ran ▸ ok.shown (List.mem_append_right _ (drawn_shows (ok.primed m).1)))), nofun⟩)), fun x => ?_,
      fun _ => decide_eq_true ⟨by unfold Rig.top; split <;> omega, by decide⟩, nofun⟩
    obtain ⟨y, u, e⟩ := List.mem_map.1 ((List.mem_append.1 x).resolve_left (Option.some.inj k.ran ▸ big q))
    simp only [below, made, List.mem_append, List.mem_reverse, flagId] at u e
    rcases u with (u | u) | u
    · have := firsts_keys ok u; omega
    · have := ok.small y.1 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem u))); omega
    · obtain ⟨m, v, j, w, u⟩ := own_along u
      have := small ((run_keeps ok.ran).2.2.2 m v j w).2; unfold draftId at u; omega)
  have flagged : R.flags ⊆ f.made := by simp [more]
  replace below q u : q ∈ f.made := more ▸ List.mem_append_right _ ((below q).2 u)
  have c : f.all.claims ⊆ (f.all.add ⟨[], R.primes.map raised⟩).claims := List.subset_append_left ..
  refine ⟨{ f with all := f.all.add ⟨[], R.primes.map raised⟩ }, by
      simp only [walking, List.foldlM_append, s, s', t, Option.bind_eq_bind, Option.bind_some]
      exact hoping_runs _ fun q m => ⟨List.mem_append_right _ (List.mem_map_of_mem (f := (·.1)) (flagged (List.mem_map_of_mem m))),
        fun x => big q (List.map_subset _ (run_keeps ok.ran).1 (ok.tidy.own x))⟩,
    Option.some.inj k.ran, k.left, k.apart, ⟨fun q m => below q (.inl (by simpa [made, or_comm] using m)), fun a m b e q u => below q (.inr ?_)⟩,
    k.dep, k.facts.imp_right fun x m u => x m (sub u), ?_, ⟨k.all.1 ⊳ c, k.all.2 ⊳ List.subset_append_left ..⟩, fun _ _ _ u => c (k.defined _ _ _ (sub u)),
    fun _ _ _ _ _ _ u => (k.opened _ _ _ _ _ _ (sub u)).imp_left (c ·), flagged, List.subset_append_right ..⟩
  · rw [left, trusting, e, List.append_assoc, List.cons_append]
    exact along_owns a [] (List.mem_map_of_mem u)
  · have := k.draws; rwa [left, trusting, drawsOf, List.filterMap_append, show List.filterMap _ [_, _] = [] from rfl, List.append_nil] at this
theorem plan_hoped {d} : .hope d ∈ (R.plan say).acts ↔ ∃ q ∈ R.primes, raised q = d := by
  have : ∀ b a, .hope d ∉ R.along say a b := fun b => by induction b <;> simp [along, making, *]
  simp only [Rig.plan, walking, lasts, making]; split <;> simp [this]
theorem plan_hopes (none : R.primes = []) : (R.plan say).hopes = [] :=
  List.filterMap_eq_nil_iff.2 fun x m => by cases x <;> first | rfl | simp [plan_hoped, none] at m
theorem plan_randoms (b) : ((R.again b).plan say).randoms = (R.plan say).randoms := by
  have one (R : Rig) : (R.plan say).randoms = (Plan.mk (making R.firsts) [] []).randoms ++ (Plan.mk (R.along say [] R.start.left) [] []).randoms := by
    simp only [Plan.randoms, Rig.plan, walking, lasts, making, flags, List.filterMap_append, List.filterMap_map, comp_def]; split <;> simp
  have two l : ∀ a, (Plan.mk ((R.again b).along say a l) [] []).randoms = (Plan.mk (R.along say a l) [] []).randoms := by
    induction l with
    | nil => exact fun _ => rfl
    | cons m l ih =>
      intro a; simp only [Plan.randoms, along, List.filterMap_append, List.filterMap_cons] at ih ⊢; rw [ih]; congr 1
      unfold owns; split; swap; · rfl
      dsimp only; cases R.special.lookup _; swap; · rfl
      dsimp only [Option.elim]; split <;> rfl
  rw [one, one, two]; rfl
section
variable {size fin acts} (e : List.foldlM (fun h a => KL.Mind.step cfg h owed plan slots size a) h acts = some fin) (done : fin.left = [])
include e done
theorem drawn_new {q} (m : q ∈ drawn h.left) : q ∉ h.ids := by
  induction acts generalizing h with
  | nil => cases e; simp [done, drawn] at m
  | cons x l ih =>
    obtain ⟨g, s, e⟩ := Option.bind_eq_some_iff.1 e
    refine fun u => ih e ?_ ((KL.Mind.cp_step_below s).1.ids u)
    by_cases n : ∀ a b, x ≠ .next a b; · exact (KL.Mind.cp_step_same s n).2 ▸ m
    obtain ⟨_, _, rfl⟩ : ∃ a b, x = .next a b := by simpa only [not_forall, ne_eq, not_not] using n
    obtain ⟨y, v, -, new, -⟩ := KL.Mind.cp_next_cases s
    refine (List.mem_append.1 (show q ∈ drawn (y :: _) from v ▸ m)).resolve_left fun w => ?_
    cases y <;> first | cases w | exact (new q u).elim (· w) nofun
theorem tailed_fair (apart : (fin.made.map (·.1)).Nodup) (made : R.flags ⊆ fin.made) (big : ∀ q, flagId q ∉ fin.z.ids)
    (hoped : ∀ d, .hope d ∈ acts → ∃ q ∈ R.primes, raised q = d) (primed : ∀ q ∈ R.primes, (q ∈ h.ids ∨ q ∈ drawn h.left) ∧
      ∀ x ∈ madeIn h.left, x.1 = q → x.2.2 = .prime) : tailed cfg owed plan slots size R.hopes acts h := by
  induction acts generalizing h with
  | nil =>
    cases e; exact decide_eq_true (List.forall_mem_map.2 fun q m => List.cons_subset.2 ⟨(primed q m).1.resolve_right (by simp [done, drawn]), nofun⟩)
  | cons x l ih =>
    have below := (KL.Mind.cp_run_below e).1
    obtain ⟨g, s, e⟩ := Option.bind_eq_some_iff.1 e
    have up := (KL.Mind.cp_step_below s).1.ids
    have key : madeIn g.left ⊆ madeIn h.left ∧ (h.toss x).elim (drawn h.left = drawn g.left) fun t =>
        t.2 ⊆ madeIn h.left ∧ drawn h.left ⊆ g.ids ++ drawn g.left := by
      by_cases n : ∀ a b, x ≠ .next a b
      · rw [(KL.Mind.cp_step_same s n).2]; cases x <;> first | exact ⟨fun _ => id, rfl⟩ | cases n _ _ rfl
      obtain ⟨_, _, rfl⟩ : ∃ a b, x = .next a b := by simpa only [not_forall, ne_eq, not_not] using n
      obtain ⟨y, v, w, -⟩ := KL.Mind.cp_next_cases s
      unfold KL.Mind.toss; rw [v]
      refine ⟨List.subset_append_right .., ?_⟩
      cases y <;> try rfl
      exact ⟨List.subset_append_left .., List.append_subset.2 ⟨(step_cases w).cp_news ⊳ List.subset_append_left .. ⊳ List.subset_append_left ..,
        List.subset_append_right ..⟩⟩
    rw [tailed, show h.step _ _ _ _ _ x = _ from s]
    refine decide_eq_true ⟨List.forall_mem_map.2 fun q m => ?_, ?_, ih e (fun d m => hoped d (.tail _ m)) fun q m =>
      (primed q m).imp (·.elim (.inl <| up ·) fun u => ?_) fun u y v => u y (key.1 v)⟩
    · cases t : h.toss x <;> rw [t] at key
      · exact decide_eq_true (List.forall_mem_singleton.2 fun u => (primed q m).1.resolve_right fun v => drawn_new e done (key.2 ▸ v) u)
      · exact decide_eq_true fun y u => (primed q m).2 _ (key.2.1 (mem_of_lookup u)) rfl
    · cases x <;> try rfl
      obtain ⟨q, m, rfl⟩ := hoped _ (.head _)
      refine List.any_eq_true.2 ⟨_, List.mem_map_of_mem m, decide_eq_true ⟨rfl, ?_⟩⟩
      obtain ⟨y, u, v⟩ := List.mem_map.1 ((List.mem_append.1 ((Option.ite_none_right_eq_some.1 s).1.1 (.head _))).resolve_left
        fun u => big q (List.map_subset _ below.2.1 u))
      obtain ⟨how, w⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨y, u, beq_iff_eq.2 v.symm⟩)
      exact w.trans ((lookup_of_mem apart (below.1 (mem_of_lookup w))).symm.trans (lookup_of_mem apart (made (List.mem_map_of_mem m))))
    · cases t : h.toss x <;> rw [t] at key
      exacts [.inr (key.2 ▸ u), List.mem_append.1 (key.2.2 u)]
end
theorem hopes_rare (few : R.primes.length ≤ 2 ^ 12) : tailErr R.hopes ≤ 1 / 2 ^ 180 := by
  have apart := primes_apart (R := R)
  unfold hopes top; generalize R.primes = l at *
  obtain _ | ⟨a, l⟩ := l; · simp [tailErr]
  have : (l.length : ℚ≥0) ≤ 2 ^ 12 := by exact_mod_cast (Nat.le_succ _).trans few
  rw [tailErr, List.map_map, List.map_cons, List.sum_cons, List.map_congr_left (g := fun _ => 1 / 2 ^ 193 + 2 ^ 126 / 2 ^ 352) fun q m => by
    simp only [comp, Hope.err, List.head?_cons, Option.some.injEq, if_neg fun e : a = q => (List.nodup_cons.1 apart).1 (e ▸ m), Nat.cast_zero, zero_add, one_mul]]
  simp only [comp, Hope.err, List.head?_cons, if_true, List.map_const', List.sum_replicate, nsmul_eq_mul]
  refine (add_le_add_right (mul_le_mul_left this _) _).trans ?_
  rw [← NNRat.coe_le_coe, pow_add 2 176 176]; norm_num
theorem tailed_of {size acts h'} (none : ∀ d, .hope d ∉ acts)
    (e : List.foldlM (fun h a => KL.Mind.step cfg h owed plan slots size a) h acts = some h') : tailed cfg owed plan slots size [] acts h := by
  induction acts generalizing h with
  | nil => simp [tailed]
  | cons x l ih =>
    obtain ⟨g, s, e⟩ := Option.bind_eq_some_iff.1 e
    have : h.hoping [] x := by cases x <;> first | rfl | exact absurd (.head _) (none _)
    simp [tailed, s, this, ih (fun d m => none d (.tail _ m)) e]
theorem expand_acts (cfg acts ms z) : expand cfg (List.map .act acts) ms z = acts := by
  induction acts generalizing ms z with
  | nil => rfl
  | cons x l ih => cases x <;> cases ms <;> simp [expand, Cue.at, ih]
end Readable.Direct.Rig
