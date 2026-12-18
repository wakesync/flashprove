-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commit proof of a class is sound. -/
import Direct.ClassFront
import Direct.CommitProof
import Direct.DescentWild
import Direct.TilesServing
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open Finset Model Stand Menu Products
variable [Setting] [M : Outline] {trees : List (ℕ × Readable.Tree)} {sets : List (String × Readable.Values)} {within : List (String × String)}
  {stated : V (Array Tensor.V × Format.V)} {worded C : Values → Prop} {μ : Meanings} {o : Oracles.V} {s : State} {i : IndexState.V}
  {γ : Ghost} {w v : All} {A P R : Prop} {K : Readings} {r : Rider} {d : Descent.V}
local notation "c" => cardCount
attribute [local instance] strictWalk
theorem Ground.probe {m} (h : Ground γ w A K v r) (p : Probes m P R) : wp (fromP m) v fun _ v' => R ∧ Ground γ w (A ∧ P) K v' r :=
  wp_mono ((h.mono id (add_zero _)).spec (m := StateT.lift m) (taken := 0) (left := 0) (Q := fun _ => R) (G := fun _ => P) fun g _ _ z f =>
    wp_lift (wp_mono (p _ (v.2.s.worth g.μ + v.2.o.worth g.μ + (z + 0)) f.state.1) fun _ _ ⟨a, δ, b, _, e⟩ => ⟨_, (fine_gains f b).2, (fine_gains f b).1, a, fun k =>
      have k := (holds_gains f b).1 k; have := e sure ((add_assoc ..).trans k.1); ⟨⟨this.1, k.2⟩, this.2⟩⟩)) fun _ _ => .imp_right (·.mono id (add_zero _).symm)
/-! ## Words that fail the last tests -/
theorem idles_trees (ts) : ∀ μ o s, o.Fine μ s → wp (descendTrees.V ts) (o, s) fun ts' p =>
    (∃ μ', o.Later μ s μ' p.1 p.2 ∧ p.1.Fine μ' p.2) ∧ List.Forall₂ V.Like ts ts' := fun μ o s f => by
  refine wp_then (wp_foldlM (fun _ ts' p => (∃ μ', o.Later μ s μ' p.1 p.2 ∧ p.1.Fine μ' p.2) ∧ List.Forall₂ V.Like ts ts')
    ⟨⟨_, later_refl, f⟩, List.forall₂_same.2 fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩⟩ fun _ now _ us ⟨_, _⟩ _ ⟨⟨_, l, f⟩, a⟩ => ?_) fun _ ⟨_, _⟩ q => ?_
  · unfold lowerTrees.V; simp only [mapM_lowered]; wp_steps
    refine (Sumcheck.spec_move 0).use 0 f fun _ _ _ _ l' f' _ _ => wp_pure ⟨⟨_, later_trans l l', f'⟩, like_trans a (List.forall₂_iff_get.2 ⟨by simp [lowerAll], fun _ _ _ => ?_⟩)⟩
    simp only [lowerAll, List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx]; split
    exacts [⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩]
  wp_steps; exact q
def Meek (out : TreesV) : Prop := ∀ q ∈ out, ∀ p ∈ q.2, ∀ t, p.1.Like t → ∀ γ w, Calm γ w (p.2 t)
theorem wp_marked {y points t} (f : s.Fine) : wp (Chunk.marked.V y points t) s fun p s' => (∃ δ, Gains s s' δ) ∧ p.1.rows = t.rows ∧ p.1.leaves = t.leaves :=
  wp_bind (once_marks.gives.wp fun _ _ => wp_bind ((AtOnce.mapM fun _ _ => .vector).gives.wp fun _ _ => wp_bind (wp_define fun _ _ _ => wp_bind
    (wp_define fun _ _ _ => wp_bind (wp_pure (wp_then (wp_addKnown f) fun _ _ g => wp_pure ⟨⟨_, g⟩, rfl, rfl⟩))))))
theorem calm_leaves (cards : c = M.cards) {a z t} : Calm γ w (Atom.claimLeaves.V a z t) := by
  obtain ⟨_, y, e, shape, -⟩ := onEntries_is (t := t) fun j _ => z.x (t.first + j)
  unfold Atom.claimLeaves.V; rw [e]; cases a.kind <;> try exact .fail
  refine Calm.then (Q := (· = y)) (Calm.bind (f := fun _ => pure y) (P := (· = y)) (.mild .known) fun _ => .pure rfl :) ?_; rintro _ rfl
  cases z.onLimb <;> exact calm_claimRows _ _ (by exact shape) rfl _
theorem meek_grow {x points tops} (cards : c = M.cards) (fine : ∀ q ∈ trees, q.2.Fine) (asked : Demanded trees sets x) (top : OnTops ((countedOf trees sets x).map (·.toMember)) tops)
    (f : s.Fine) : wp (growTrees trees sets x points tops) s fun out s' => Meek out ∧ ∃ δ, Gains s s' δ := by
  refine wp_mono (wp_mapM_each (∃ δ, Gains s · δ) (fun _ q => Meek [q]) ⟨_, .refl f⟩ fun q m s' ⟨_, g⟩ => ?_) fun _ _ =>
    .imp_left fun a q m => let ⟨_, _, k⟩ := forall₂_right_mem a m; k q (.head _)
  obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem m; simp only [List.length_zip, lt_min_iff] at lt
  obtain ⟨_, _, is⟩ := (List.forall₂_iff_get.1 top).2 k (by simpa using lt.1) lt.2
  simp only [List.get_eq_getElem, List.getElem_zipIdx, List.getElem_map, List.getElem_zip] at is ⊢
  rw [is]; obtain m | m := List.mem_append.1 (List.getElem_mem lt.1) <;> obtain ⟨y, m, e⟩ := List.mem_map.1 m <;> rw [← e]
  · obtain ⟨q, a, _, b, m⟩ := asked.mem.1 m
    refine wp_bind (wp_then (wp_marked g.fine) fun p _ ⟨⟨_, g'⟩, u, v⟩ => wp_pure (wp_pure ⟨?_, _, g.trans g'⟩))
    simp only [Meek, List.forall_mem_singleton]
    refine fun t l _ _ => .idle (.of fun μ o s => ?_)
    obtain ⟨_, k, -⟩ := ((Chunk.mem_chunks (fine q a) b).1 y m).1.claimLeaves (x := p.2) (o := o) (s := s) ⟨l.2.1.trans u, l.2.2.1.trans v⟩
    exact ⟨_, _, _, _, Exact.spec μ k⟩
  exact wp_bind (wp_pure (wp_pure ⟨List.forall_mem_singleton.2 (List.forall_mem_map.2 fun u _ t _ γ w => calm_leaves cards), _, g⟩))
theorem calm_bring {out oracle due} (h : Meek out) : Calm γ w (bringToRows.V out (fun _ => pure ()) oracle due) := by
  refine (calm_descend _).bind fun _ => .bind .pure fun _ => Calm.then (Q := List.Forall₂ V.Like (((out.filter (·.1 = oracle)).flatMap (·.2)).map (·.1)))
    (.lift fun _ ⟨⟨_, l, f⟩, e⟩ =>
    wp_fromO (wp_mono (idles_trees _ _ _ _ f.low.o) fun _ _ ⟨⟨_, a, b⟩, k⟩ => ?_)) fun ts like => ?_
  · have q := f.low.below a a.keeps b f.low.d.1 rfl rfl; have q := f.onLow q.1 rfl q.2.1; exact ⟨⟨⟨_, l.trans q.1, q.2⟩, e⟩, k⟩
  rw [List.forall₂_map_left_iff] at like
  have all (q : _ × _ × (_ → _)) (m : q ∈ ts.zip ((out.filter (·.1 = oracle)).flatMap (·.2))) : Calm γ w (q.2.2 q.1) := let ⟨_, a, b⟩ := List.mem_flatMap.1 (List.of_mem_zip m).2
    h _ (List.mem_of_mem_filter a) _ b _ (List.forall₂_zip like.flip m) γ w
  generalize ts.zip _ = l at all
  induction l with
  | nil => exact .pure
  | cons q l ih => exact (all q (.head _)).bind fun _ => ih fun q m => all q (.tail _ m)
theorem calm_middle {y : Opener} (fine : ∀ q ∈ trees, q.2.Fine) (h : Meek y.2.2.2.1) : Calm γ w (y.middle trees) (· = y.2.2.2.2) := by
  refine Calm.bind ?_ fun _ => (calm_bring h).bind fun _ => .bind (.forM fun _ => .idle (.of fun _ _ _ => ⟨_, _, _, _, spec_closeWords⟩)) fun _ => .pure rfl
  generalize y.1.2.rules.toList = l
  induction trees generalizing l with
  | nil => exact .pure
  | cons q trees ih =>
    refine Calm.bind ((calm_bring h).bind fun _ => .bind .get fun _ => .bind (.mild (.made .require)) fun _ => ?_) fun _ => ih (fun q m => fine q (.tail _ m)) _
    have two {β γ'} {a : OV Unit} {b : OV β} {z : γ'} (h : Idles (a >>= fun _ => b)) :
        Calm γ w (StateT.lift (fromO a) >>= fun _ => (StateT.lift (fromO b) >>= fun _ => pure ()) >>= fun _ => pure z) := (Calm.idle h).bind (f := fun _ => pure z) fun _ => .pure
    refine two fun _ _ _ f => ?_
    exact wp_bind (wp_modifyGet (wp_mono (wild_flush { f with claims := ⟨nofun, f.claims.2⟩ } (List.forall_mem_append.2 ⟨fun k m => (f.claims.1 k m).1,
      List.forall_mem_singleton.2 (fine q (.head _)).fits⟩)) fun _ _ => .imp fun _ => .imp_left fun l => { l with }))
variable (trees) in
def tiledScene (x : Format.V) (words : List Words) (u : Values) (μ : Meanings) : Tabs F := Function.update (tiledTabs trees u) x.advice (wordsAt μ words)
theorem wp_opener (st : StatesTiled trees sets within stated worded C) (cards : c = M.cards) {u} (has : worded u) (z : F) (h : o.Fine μ s) :
    wp (opener trees sets stated) (o, s) fun y p => ∃ μ', o.Later μ s μ' p.1 p.2 ∧ p.1.Fine μ' p.2 ∧ TiePinned y.2.2.2.2 o.stack[0]!.oracle μ' p.1 p.2 ∧
      let x := y.1.2; let θ := tiledScene trees x y.2.1 u μ'; if WordBits (labelled trees) within then
        Primed trees sets within y.1.1 x ∧ (worded u → Suffices trees sets within y.1.1 x C u) ∧ (∀ w ∈ y.2.1, Even w.key ∧ p.2.Fixed w.key) ∧
        (∀ q ∈ y.2.2.2.1, q.1 ∈ x.advice :: trees.map (·.1) ∧ Sprouted trees sets x y.2.2.1.1 q.2) ∧
        (p.1.Holds μ' p.2 (z + (y.2.2.2.1.map fun q => allWorth c (q.2.map (·.1)) (gapLeaves y.2.2.1.1 (tiledEntries x (tiledOf trees sets x) θ))).sum) →
          (∀ q ∈ trees, q.2.Ranged (sets.lookup ·) (θ (x.advice + 1))) ∧
          ∀ m ∈ x.members, m.1.reads = [x.advice] → ∀ n < volume m.1.axes, Once.Among m.2.least m.2.most (m.1.entry θ n))
      else Meek y.2.2.2.1 := by
  have made : Makes stated fun y => WordBits (labelled trees) within → Formal y.1 y.2 ∧ ∀ u, worded u → Suffices trees sets within y.1 y.2 C u := by
    by_cases b : WordBits (labelled trees) within; exacts [(st.makes _ has b.sane).mono fun _ q _ => q, st.quiet.mono fun _ _ => (absurd · b)]
  refine wp_bind (wp_lift ((made _).wp fun ⟨ids, x⟩ _ le q => ?_))
  have k := (Leads.start h z).gains (h.state.1.more le)
  refine wp_bind (wp_lift (wp_require fun a => wp_bind (wp_lift (wp_ghost (wp_bind (wp_lift (wp_require fun b =>
    wp_bind (k.pass spec_commitWords fun words μ₁ _ _ k _ g => ?_))))))))
  have tied {μ₂ o₂ s₂ G t Q} (k : Leads μ o s G μ₂ o₂ s₂ t) (n : ∀ y μ₃ o₃ s₃, Leads μ o s G μ₃ o₃ s₃ t → Keeps μ₂ s₂ μ₃ s₃ →
      TiePinned y o.stack[0]!.oracle μ₃ o₃ s₃ → Q y (o₃, s₃)) : wp (tie.V o₂.stack[0]!.oracle) (o₂, s₂) Q :=
    k.pass spec_tie fun t μ₃ _ _ k' l' ⟨a, _, _, _, width, _, _, fixed, copy⟩ => n _ _ _ _ k' l'.keeps
      ⟨a, fixed, (stack_same k.later.stack 0).1 ▸ fun pad => tied_of_gaps pad width copy⟩
  by_cases bits : WordBits (labelled trees) within; swap
  · exact wp_bind (k.use (spec_batchInSets (fun _ _ _ _ => (0, [])) fun _ _ m => let ⟨⟨_, _, _, _, _, _, e⟩, n⟩ := mem_bagOf.1 m; (n (e ▸ rfl)).elim)
      fun y _ _ _ k _ p => wp_bind (wp_lift (wp_mono (meek_grow cards st.fine ⟨a, b⟩ p.2 k.state) fun _ _ ⟨m, _, g⟩ => wp_bind (wp_get (wp_bind
        (tied (k.gains g) fun _ _ _ _ k _ pin => wp_pure ⟨_, k.1, k.2, pin, (if_neg bits).mpr m⟩))))))
  have ready : Primed trees sets within ids x := ⟨(q bits).1, ⟨a, b⟩, st.fine, bits, cards⟩
  let θ := tiledScene trees x words u μ₁
  refine wp_bind (k.use (spec_batchInSets _ (ready.fits (θ := θ))) fun y _ _ _ k l p => wp_bind (wp_lift (wp_mono (ready.grow p.1 p.2 k.state)
    fun out _ ⟨δ, g', all, worth⟩ => wp_bind (wp_get (wp_bind (tied (k.gains g') fun _ μ₃ _ _ k l' pin => wp_pure ⟨_, k.1, k.2, pin, (if_pos bits).mpr ?_⟩))))))
  have keeps := (l.keeps.trans (g'.toKeeps _)).trans l'; have old w m := (g.2.2.2 w m).2.1
  have e : tiledScene trees x words u μ₃ = θ := by simp only [θ, tiledScene, wordsAt_congr fun w m => (keeps _ (old w m)).2]
  refine ⟨ready, (q bits).2 u, fun w m => ⟨(g.2.2.2 w m).1, (keeps _ (old w m)).1⟩, all, e ▸ fun a => ready.listed.1 (k.3 ?_).2⟩
  convert a using 1; simp only [worth θ, Pi.zero_apply]; ring
theorem goes_alone {a : Tensor.V} (ok : a.Sound) (takes : ∀ A, Taking (Ground γ w A) d) (h : StandsOn (Ground γ w A) d v r) :
    Goes (batchAlone a) d v fun _ d' v' => d.Near d' ∧ StandsOn (Ground γ w (A ∧ a.Zero γ.θ)) d' v' r := by
  have via {A A' d' v} (n : d.Near d') (s : StandsOn (Ground γ w A) d' v r) (h : A → A') : StandsOn (Ground γ w A') d' v r := ⟨s.1, (takes _).near n, s.2.2.mono h rfl⟩
  have n : d.Near { d with vectors := #[] } := ⟨_, _, _, _, rfl⟩
  refine .bind (.modifyGet (.bind ((Ground.floor False.elim).make makes_fresh ⟨{ h.1 with vectors := nofun }, h.2.1.near n, h.2.2⟩ fun key _ _ h => ?_)))
  by_cases z : a.Zero γ.θ
  · exact (goes_batchIn (T := ⟨a, [], 0⟩) (Ground.floor False.elim) (Ground.floor False.elim) ok nofun (fun _ _ _ => Ground.joins fun p _ => ⟨p, z⟩)
      ((takes _).near n) h).mono fun _ _ _ q => ⟨n.trans q.1, q.2.2⟩
  obtain ⟨η, p, ne⟩ : ∃ η, InRange η ∧ a.val γ.θ η ≠ 0 := by simpa [Tensor.V.Zero] using z
  exact (goes_batchIn (T := ⟨a, [key], γ.θ⟩) (I' := Ground γ w False) (Ground.floor id) (Ground.floor False.elim) ok (fun _ => ⟨ok, _, by simp, .start p ne⟩)
    (fun _ _ k => Ground.joins fun _ => k trivial rfl rfl) ((takes _).near n) (via n h fun _ => trivial)).mono
      fun _ _ _ q => ⟨n.trans q.1, via (n.trans q.1) q.2.2 nofun⟩
theorem goes_wild {y : Opener} (fine : ∀ q ∈ trees, q.2.Fine) (bits : ¬WordBits (labelled trees) within) (h : Meek y.2.2.2.1) (first : γ.Fine w) (none : w.2.d.links = []) :
    Goes (y.rest trees within) (y.state trees (Descent.start.V 0)) w fun t d v => t = y.2.2.2.2 ∧ ∃ K, Ground γ w A K v d.owed := by
  have add {d n q} (t : Wild γ w d w) (h : ∀ T ∈ Registered.tree.V q, T.Fine) : Wild γ w { d with commitments := d.commitments.insert n q } w := by
    refine { t with tiles n p m := ?_ }
    simp only [Assoc.get?_insert] at m; split at m; swap; · exact t.3 n p m
    cases m; exact fun T m x _ _ _ f => wp_mono (wild_claim (h T m) f) fun _ _ k => ⟨_, k.1, k.2.1⟩
  have wild (l : List (ℕ × Readable.Tree)) (h : ∀ q ∈ l, q.2.Fine) (d) (t : Wild γ w d w) : Wild γ w (planted l d) w := by
    induction l generalizing d with
    | nil => exact t
    | cons q l ih => exact ih (fun q m => h q (.tail _ m)) _ (add t (by rintro _ ⟨⟩; exact h q (.head _)))
  have alone a : Calm γ w (batchAlone a) := by unfold batchAlone; calm; exact calm_batchIn _ _ _
  have t : Wild γ w (y.state trees (Descent.start.V 0)) w := add (wild _ fine (Descent.start.V 0) ⟨⟨⟨_, .refl, first⟩, none⟩, nofun, nofun, rfl⟩) (by nofun)
  refine (calm_middle fine h _ w t).then fun _ _ _ ⟨⟨_, t⟩, e⟩ => ?_
  refine (Calm.mild (fun _ f => wp_mono (probes_first (List.forall_mem_map.2 fine) _ 0 f) fun _ _ ⟨_, _, g, _⟩ => ⟨_, g⟩) _ _ t).then fun _ _ _ ⟨⟨_, t⟩, _⟩ => ?_
  refine (Calm.forM alone _ _ t).then fun _ d _ ⟨⟨_, t⟩, _⟩ => .bind (.lift (wp_mono ((t.ground (r := d.owed)).probe probes_last) fun _ _ k => ?_))
  exact .pure ⟨e, _, k.2.mono (absurd ·.2 bits) rfl⟩
theorem goes_tests {ids : List Tensor.V} {t : Tie.V} (fine : ∀ q ∈ trees, q.2.Fine) (ok : ∀ a ∈ ids, a.Sound) (takes : ∀ A, Taking (Ground γ w A) d)
    (h : StandsOn (Ground γ w A) d v 0) (e : A → (∀ T ∈ trees.map (·.2), ∀ a ∈ T.areas, a.tile > 0 → a.Counted T) → Paging → (∀ a ∈ ids, a.Zero γ.θ) → P) :
    Goes (do StateT.lift (fromP (firstTests.V (trees.map (·.2)))); ids.forM batchAlone; StateT.lift (fromP (lastTests.V (trees.map (·.2)) within)); pure t) d v
      fun t' d v => t' = t ∧ ∃ K, Ground γ w P K v d.owed := by
  refine .bind (.lift (wp_mono (h.2.2.probe (probes_first (List.forall_mem_map.2 fine))) fun _ v ⟨hot, g⟩ => ?_))
  refine (Goes.forM (fun done d' v => d.Near d' ∧ StandsOn (Ground γ w (_ ∧ ∀ a ∈ done, a.Zero γ.θ)) d' v 0) ⟨.refl, h.1, takes _, g.mono (⟨·, nofun⟩) rfl⟩
    fun done a _ _ _ e ⟨n, k⟩ => ?_).then fun _ _ _ ⟨_, k⟩ => .bind (.lift (wp_mono (k.2.2.probe probes_last) fun _ _ g => ?_)); swap
  · exact (goes_alone (ok a (by simp [e])) (fun A => (takes A).near n) k).mono fun _ _ _ ⟨n', k⟩ => ⟨n.trans n', k.1, (takes _).near (n.trans n'),
      k.2.2.mono (fun q => ⟨q.1.1, List.forall_mem_append.2 ⟨q.1.2, by simpa using q.2⟩⟩) rfl⟩
  exact .pure ⟨rfl, _, g.2.mono (fun ⟨⟨⟨a, b, z⟩, u⟩, bits⟩ => e a b (fun p m => ⟨hot bits p m, z p m⟩) u) (zero_add _).symm⟩
theorem cells_taken {n} (h : γ.θ n = stackRows w.2.o.stack[0]!) : TakesCells (Ground γ w A) n := fun z x t ok size ended twice =>
  .lift fun v _ _ g => g.pass fun γ' l _ => by
    obtain ⟨_, a, b⟩ := ok.claimLeaves (x := x) (o := v.2.o) (s := v.2.s) size
    have e : γ.θ n = stackRows v.2.o.stack[0]! := by rw [h]; unfold stackRows; rw [(stack_same l.low.stack 0).1]
    exact ⟨_, by rw [e, ← b ended twice γ'.μ]; exact Exact.spec _ a⟩
theorem goes_tame {y : Opener} (ready : Primed trees sets within y.1.1 y.1.2) : let x := y.1.2; let u := stackRows w.2.o.stack[0]!
    (∀ q ∈ y.2.2.2.1, q.1 ∈ x.advice :: trees.map (·.1) ∧ Sprouted trees sets x y.2.2.1.1 q.2) → γ.θ (x.advice + 1) = u → (∀ q ∈ trees, γ.θ q.1 = q.2.tensor u) →
    (∀ {A}, Takes (Ground γ w A) x.advice (takeRows.V (.inr (.inl y.2.1)))) →
    Ground γ w A [] w (fun θ => (y.2.2.2.1.map fun q => allWorth c (q.2.map (·.1)) (gapLeaves y.2.2.1.1 (tiledEntries x (tiledOf trees sets x) θ))).sum) →
    (A → (∀ T ∈ trees.map (·.2), ∀ a ∈ T.areas, a.tile > 0 → a.Counted T) → Paging → (∀ a ∈ x.rules ++ y.1.1, a.Zero γ.θ) → P) →
    Goes (y.rest trees within) (y.state trees (Descent.start.V 0)) w fun t d v => t = y.2.2.2.2 ∧ ∃ K, Ground γ w P K v d.owed := by
  intro x u all low tabs words start e
  have stands A r := Opener.stands (I := Ground γ w A) (w := w) (r := r) (y := y)
    (fun q m => Serving.tiles (n := q.1) (by rw [tabs q m]; exact serving_tree (ready.fine q m) (ready.tame m)) _ rfl) words
  have numbers : (trees.map fun q => (q.1, Tree.kept.V q.2)).map (·.1) = trees.map (·.1) := List.map_map
  have B A : Bears (Ground γ w A) (fun θ => gapLeaves y.2.2.1.1 (tiledEntries x (tiledOf trees sets x) θ)) y.2.2.2.1 fun m => ∀ μ o s, ∃ facts, Spec m μ o s 0 0 facts :=
    ⟨fun ts _ _ _ a g => wp_mono (g.spec (left := fun ts θ => allWorth c ts (gapLeaves y.2.2.1.1 (tiledEntries x (tiledOf trees sets x) θ)))
      fun _ _ _ => spec_descendTrees _ fun t m => (a t m).1) fun _ _ k => ⟨k.1, k.2.mono And.left rfl⟩,
    fun q m p k => ((all q m).2 p k).imp_right fun a t b e => a t b e _ _ (Ground.floor False.elim) (cells_taken low),
    fun _ a _ _ _ g => (g.mono id (add_zero _)).pass (taken := 0) fun _ _ _ => a .., fun _ _ _ g => (g.mono id (add_zero _)).pass (taken := 0) fun _ _ _ => ⟨_, spec_flush⟩⟩
  refine (goes_oracles (J := fun l => Ground γ w ((∀ a ∈ l, a.Zero γ.θ) → A ∧ ∀ a ∈ x.rules.toList, a.Zero γ.θ)) (r := 0) (fun _ => B _)
    (fun l due later sub split => lowers (fun a m => ready.sound a (Array.mem_append_left _ (Array.mem_toList_iff.1 (sub m)))) (fun A => (stands A 0).1)
      fun a b d => a fun u m => (List.mem_append.1 (split m)).elim (b u) (d u))
    (List.forall_mem_map.2 fun q m μ _ _ => ⟨_, Exact.spec μ fun [_] => exact_closeTame (ready.tame m)⟩) (fun _ _ _ _ => ⟨_, spec_closeWords⟩)
    (numbers ▸ ready.asked.2.1) (fun q m => numbers ▸ (all q m).1) ((stands _ _).2 (start.mono And.intro (zero_add _)))).then ?_
  rintro _ d v ⟨⟨rfl, n⟩, k⟩
  exact goes_tests ready.fine (fun a m => ready.sound a (Array.mem_append_right _ (Array.mem_toList_iff.1 m))) (fun A => (stands A 0).1.near n) k
    fun a tiles pages ids => e (a nofun).1 tiles pages fun b m => (Array.mem_append.1 m).elim ((a nofun).2 b <| Array.mem_toList_iff.2 ·) (ids b <| Array.mem_toList_iff.2 ·)
/-- What a proof on one stack leaves for the delegation. -/
def Conveys (m : FV Tie.V) (R : Values → Prop) (i : IndexState.V) (o : Oracles.V) (s : State) : Prop :=
  wp (m (Descent.start.V 0)) (All.start 0 i o s) fun y w => Descent.empty.V y.2 → w.Empty → ∃ μ', w.2.o.Fine μ' w.2.s ∧ IFine w.2.i μ' w.2.o w.2.s ∧
    w.2.o.stack.map (fun z => (z.oracle, z.width, z.limbs)) = o.stack.map (fun z => (z.oracle, z.width, z.limbs)) ∧
    TiePinned y.1 o.stack[0]!.oracle μ' w.2.o w.2.s ∧ (Indexing μ' w.2.i w.2.o w.2.s 0 → R (stackRows o.stack[0]!))
omit M in
theorem Conveys.lead {α} {m : V α} {g} (fine : o.Fine μ s) (index : IFine i μ o s) (h : Makes m fun y => ∀ s, o.Fine μ s → IFine i μ o s → Conveys (g y) C i o s) :
    Conveys (StateT.lift (fromP m) >>= g) C i o s := show wp (fromP m >>= fun y => g y _) _ _ from wp_bind (wp_fromP ((h _).wp fun _ _ le q =>
  have k := fine.state.1.more le; q _ (fine_gains fine k).1 (index_stable index (k.toKeeps _) rfl).1))
theorem conveys_tiled (st : StatesTiled trees sets within stated worded C) (cards : c = M.cards) (fine : o.Fine μ s) (index : IFine i μ o s)
    (has : worded (stackRows o.stack[0]!)) : Conveys (proveTiled.V trees sets within stated) C i o s := by
  rw [Conveys, proveTiled_eq]
  refine wp_bind (wp_fromO (wp_mono (wp_opener st cards has (Iowed i μ) fine) fun y ⟨o', s'⟩ ⟨μ', l, h, pinned, q⟩ => ?_))
  obtain ⟨index, owed, -⟩ := index_stable index l.keeps l.stack
  let θ := tiledScene trees y.1.2 y.2.1 (stackRows o.stack[0]!) μ'; let γ := Ghost.first μ' default θ 0; let w := All.start 0 i o' s'
  have first : γ.Fine w := Ghost.fine_first h index zero_le
  suffices Goes (y.rest trees within) (y.state trees (Descent.start.V 0)) w fun t d v => t = y.2.2.2.2 ∧ ∃ K, Ground γ w (C (stackRows o.stack[0]!)) K v d.owed by
    refine wp_mono this ?_
    rintro ⟨_, d⟩ v ⟨rfl, _, γ', l', g, k, -⟩ a b
    exact ⟨γ'.μ, g.low.o, g.low.i, l'.low.stack.trans l.stack, pinned.later l'.low.keeps l'.low.tie,
      fun x => k ((g.holds_empty b).2 ⟨owed_empty a ▸ x, l'.same.2.2.2.2 trivial⟩)⟩
  split at q <;> rename_i bits; swap
  · exact goes_wild st.fine bits q first rfl
  obtain ⟨ready, enough, fixed, all, sets⟩ := q
  obtain ⟨low, tabs⟩ := ready.asked.tabs (θ := θ) fun _ n => Function.update_of_ne n ..
  refine goes_tame ready all (rows_same l 0 ▸ low :) (rows_same l 0 ▸ tabs :) (Serving.takes (by rw [show γ.θ _ = _ from Function.update_self ..]; exact serving_words fixed))
    (.start first fun k => sets ?_) fun ⟨ranged, members⟩ tiles pages zero => (enough has θ tabs).1 ⟨bits, tiles, pages, List.forall_mem_map.2 (low ▸ ranged)⟩ ⟨members, zero⟩
  have k := ((first.holds_empty All.empty_start).1 k).1.1
  rw [← owed, add_comm]; exact k
omit M in
/-- **To the end**: the copy is tied, and the committed matrix meets C. -/
theorem Conveys.ends {m file words} (h : Conveys m C i o s) (held : ∀ q ∈ words, HasWords o q.2 q.1) : let z := o.stack[0]!.oracle
    0 < z.code.randomness → z.rows ≠ 0 → z.code.padStart ≤ z.code.randomness →
    wp (toTheEnd.V file m words) (i, o, s) fun t _ => Tied t z ∧ C (stackRows o.stack[0]!) := fun pos some pad => by
  refine wp_bind (wp_toDelegation (wp_mono h fun ⟨t, _⟩ ⟨_, _, _, i, o', s'⟩ k a b => ?_))
  obtain ⟨μ', h, index, stack, pinned, e⟩ := k a b; have same : o'.stack[0]!.oracle = _ := (stack_same stack 0).1
  refine wp_bind (wp_bind (wp_lift (wp_mono (wp_flushI h index) fun _ ⟨_, _⟩ ⟨_, h, index, a, b, keeps⟩ => wp_pure (wp_groundEnding (k := fun _ => pure t) h index
    (fun _ u v => wp_pure ⟨pinned.2.2 pad fun r lt => ?_, e (a u)⟩) fun q m => keeps _ _ ((held q m).later stack)))))
  have m : o'.stack[0]! ∈ o'.stack := by
    by_cases k : 0 < o'.stack.size; · simp [k]
    rw [getElem!_neg o'.stack 0 k] at same; exact absurd (same ▸ rfl) some
  exact same ▸ (b v _ m r (same ▸ lt)).2 (same ▸ pos) t pinned.1
end Readable.Direct
