-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LaterStep.lean: packages made with the batch and packages made when they are asked have near laws. -/
import KL.LaterCore
import KL.Lifetime
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Later
open VerifiableInference Prob Posting
open Ride (expect_swap expect_le_one event_eq event_bind event_map' event_mono union_le bind_le_on event_none)
local notation "Batch" => VerifiableInference.Batch
variable {A B N C : Type} {I : Interface} {S : ServiceSimulator I A B} {O : Opening S N C} {join} (g : Good O join)
  {leak : Batch I.Mode → PMF (A × B)} {now : Batch I.Mode → N} {bitCheck : Batch I.Mode → B} {own : Batch I.Mode → ClientRequest → C}
abbrev Shut (O : Opening S N C) : Type := ((ℕ × ℕ) × ClientRequest) × I.Package × O.Mark
/-- The early side at drawn packages. -/
def Ties (bs : List (Batch I.Mode)) (τ : O.late.State) (z : List (Shut O)) (e : S.State × Held I) : Prop :=
  g.Ahead (z.map (·.2.2)) e.1 τ.1 ∧ e.2.map (·.map (·.1)) = bs.map (·.members.map (·.1)) ∧ (∀ x ∈ z, look e.2 x.1.1 = some (x.1.2, x.2.1)) ∧ ∀ key, ∀ p ∈ τ.2.2 key, ∃ r, look e.2 key = some (r, p)
variable (own) in
/-- The late side: each package that isn't made has its law in the list. -/
def Waits (bs : List (Batch I.Mode)) (τ : O.late.State) (l : List (PMF (Shut O))) : Prop :=
  τ.2.1.length = bs.length ∧ (∀ p ∈ l, Rare (fun x => g.inputs x.2.2) p) ∧ ∀ k i, ∀ b ∈ bs[k]?, ∀ m ∈ b.members[i]?, τ.2.2 (k, i) = none → ∃ f ∈ τ.2.1[k]?, (f i (m.1, own b m.1)).map (((k, i), m.1), ·) ∈ l
theorem look_more {held : Held I} {key x} (u : look held key = some x) (y) : look (held ++ [y]) key = some x := by
  obtain ⟨a, v, w⟩ := Option.bind_eq_some_iff.1 u
  rw [look, List.getElem?_append_left (List.getElem?_eq_some_iff.1 v).1]; exact u
theorem look_first {held : Held I} {bs : List (Batch I.Mode)} (u : held.map (·.map (·.1)) = bs.map (·.members.map (·.1))) (k i) : (look held (k, i)).map (·.1) = (bs[k]?.bind (·.members[i]?)).map (·.1) := by
  have := congrArg (fun l => l[k]?.bind (·[i]?)) u
  simpa [look, Option.bind_map, Option.map_bind, Function.comp_def] using this
theorem part_none {c σ kept k a} (e : kept[k]? = none) : (S.world leak c).part (σ, kept) k a = PMF.pure (none, σ, kept) := by simp only [ServiceSimulator.world, e]; rfl
theorem part_some {c σ kept k a t} (e : kept[k]? = some t) : (S.world leak c).part (σ, kept) k a = (S.part σ k a t).map fun x => (x.1, x.2, kept) := by simp only [ServiceSimulator.world, e]
theorem batch_eq {c σ kept b a t} (e : leak b = PMF.pure (a, t)) : (S.world leak c).batch (σ, kept) b =
    (S.batch σ b.mode b.corrupted a).map fun x => ((b.mode, x.1, b.corrupted.zipIdx.map fun m => (m.1, x.2.1 m.2)), x.2.2, kept ++ [t]) := by
  simp only [ServiceSimulator.world, e]; exact PMF.pure_bind ..
theorem pure_then {α β : Type} (a : α) (f : α → PMF β) : PMF.pure a >>= f = f a := PMF.pure_bind ..
variable {sched : ServiceView I.later → Option (Batch I.Mode)} {most all count : ℕ} {F : ServiceView I.later → ℝ≥0∞} (one : ∀ v, F v ≤ 1)
  (fits : ∀ v, ∀ b ∈ sched v, b.members.length ≤ most ∧ leak (everyone b) = PMF.pure (join b.mode (now b) (b.members.map (own b ·.1)), bitCheck b))
variable (leak bitCheck sched count F) in
def worst (D : Adversary I.later) (n v bs τ z) := ⨆ e, ⨆ _ : Ties g bs τ z e, expect ((build sched D n v e.2).out (S.world leak count) n (e.1, bs.map bitCheck)) F
include one in
theorem worst_le {D n v bs τ z} : worst g leak bitCheck sched count F D n v bs τ z ≤ 1 := iSup₂_le fun _ _ => expect_le_one _ one
include one fits
set_option maxHeartbeats 800000 in
theorem steps : ∀ (D : Adversary I.later) n v q p s bs τ l, D.Bounded q p s → Waits g own bs τ l → l.length + n * most ≤ all →
    expect (draws l) (worst g leak bitCheck sched count F D n v bs τ) ≤
      expect ((O.late.byAsk.world (fun b => PMF.pure (now b, b.toldAt bitCheck own)) count).steps sched D n v (τ, bs.map (·.toldAt bitCheck own))) F + (q + 2 * (l.length + n * most) : ℕ) * (all * (1 / 2 ^ 319))
  | .stop, _, _, _, _, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _, _, _, _, _ => ((expect_mono _ fun z => iSup₂_le fun _ _ => le_rfl).trans_eq (expect_const ..)).trans le_self_add
  | .query _ _, _, _, 0, _, _, _, _, _, b, _, _ => absurd b.1 (lt_irrefl _)
  | .query y next, n, v, q + 1, _, _, bs, τ, l, b, w, le => by
    refine (miss (c := all * (1 / 2 ^ 319)) (g := fun z => expect (S.query τ.1 y) fun a => worst g leak bitCheck sched count F (next a.1) n { v with queryLog := v.queryLog ++ [(y, a.1)] } bs (a.2, τ.2) z) (fun _ => worst_le g one)
      ((draws_rare l fun p m => (w.2.1 p m).1 y).trans (by gcongr; omega)) fun z good => iSup₂_le fun e t => ?_).trans ?_
    · erw [expect_bind, expect_map]
      refine g.query _ _ _ y t.1 (List.forall_mem_map.2 fun x m c => good ⟨x, m, c⟩) _ _ ?_
      rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, r⟩
      exact le_iSup₂_of_le (_, e.2) ⟨r, t.2⟩ le_rfl
    · erw [expect_swap, expect_bind, expect_map, expect_map]
      refine (add_le_add_left (more fun a _ => steps (next a.1) n _ q _ _ bs (a.2, τ.2) l (b.2 _) w le) _).trans (le_of_eq ?_)
      rw [add_assoc, ← add_one_mul, ← Nat.cast_succ, Nat.add_right_comm q 1]
  | .sample d next, n, v, q, _, _, bs, τ, l, b, w, le => by
    refine (expect_mono _ (G := fun z => expect (PMF.uniformOfFintype _) fun a => worst g leak bitCheck sched count F (next a) n { v with randomSamples := v.randomSamples ++ [a.val] } bs τ z) fun z => iSup₂_le fun e t => ?_).trans ?_
    · erw [expect_bind]; exact expect_mono _ fun a => le_iSup₂_of_le e t le_rfl
    · erw [expect_swap, expect_bind]; exact more fun a _ => steps (next a) n _ q _ _ bs τ l (b _) w le
  | .askPart k (.inl x) next, n, v, q, _, _, bs, τ, l, b, w, le => by
    rw [World.steps]
    cases e₁ : bs[k]? with
    | none =>
      erw [part_none (by rw [List.getElem?_map, e₁]; rfl), pure_then]
      refine le_trans (expect_mono _ fun z => iSup₂_mono fun e t => ?_) (steps (next none) n _ q _ _ bs τ l (b.2.2 _) w le)
      erw [build, Tree.out, part_none (by rw [List.getElem?_map, e₁]; rfl), pure_then]; rfl
    | some t' =>
      rw [part_some (by rw [List.getElem?_map, e₁]; rfl)]
      refine (expect_mono _ (G := fun z => expect (S.part τ.1 k x (bitCheck t')) fun a => worst g leak bitCheck sched count F (next (a.1.map .inl)) n { v with parts := v.parts ++ [(k, .inl x, a.1.map .inl)] } bs (a.2, τ.2) z) fun z => iSup₂_le fun e t => ?_).trans ?_
      · erw [build, Tree.out, part_some (by rw [List.getElem?_map, e₁]; rfl), expect_bind, expect_map]
        refine g.part _ _ _ k x _ t.1 _ _ ?_
        rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, r⟩
        exact le_iSup₂_of_le (_, e.2) ⟨r, t.2⟩ le_rfl
      · erw [expect_swap, expect_bind, expect_map, expect_map]
        exact more fun a _ => steps (next _) n _ q _ _ bs (a.2, τ.2) l (b.2.2 _) w le
  | .askPart k (.inr i) next, n, v, q, _, _, bs, τ, l, b, w, le => by
    have known y (u : ∀ z e, Ties g bs τ z e → (look e.2 (k, i)).map .inr = y) := (expect_mono (F := worst g leak bitCheck sched count F (.askPart k (.inr i) next) n v bs τ) _ fun z => iSup₂_mono fun e t => by
      rw [build, u z e t]).trans (steps (next y) n { v with parts := v.parts ++ [(k, .inr i, y)] } q _ _ bs τ l (b.2.2 _) w le)
    rw [World.steps]
    cases e₁ : bs[k]? with
    | none => erw [part_none (by rw [List.getElem?_map, e₁]; rfl), pure_then]; exact known none fun z e t => by simpa [e₁] using look_first t.2.1 k i
    | some t' =>
    rw [part_some (by rw [List.getElem?_map, e₁]; rfl), show O.late.byAsk.part τ k (.inr i) (t'.toldAt bitCheck own) = O.late.part τ k (.inr i) (.inr (t'.members[i]?.map fun m => (m.1, own t' m.1))) from rfl]
    cases e₂ : t'.members[i]? with
    | none => erw [PMF.pure_map, pure_then]; exact known none fun z e t => by simpa [e₁, e₂] using look_first t.2.1 k i
    | some m =>
    conv => enter [2, 1, 1, 1, 2]; simp only [Option.map_some, Opening.late]
    cases e₃ : τ.2.2 (k, i) with
    | some p =>
      erw [PMF.pure_map, pure_then]
      refine known _ fun z e t => ?_
      obtain ⟨r, u⟩ := t.2.2.2 _ _ e₃
      have := look_first t.2.1 k i
      simp only [u, e₁, e₂, Option.map_some, Option.bind_some, Option.some.injEq] at this ⊢
      rw [this]
    | none =>
    obtain ⟨f, e₄, mem⟩ := w.2.2 k i _ e₁ _ e₂ e₃
    have rare := w.2.1 _ mem
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem mem
    rw [show τ.2.1[k]? = some f from e₄]
    simp only [List.length_append, List.length_cons] at le
    erw [expect_bind, expect_map, expect_map, draws_append, expect_bind]
    simp only [draws, expect_map, expect_bind]
    rw [expect_swap]
    refine more fun x hx => ?_
    have ih := steps (next (some (.inr (m.1, x.1)))) n { v with parts := v.parts ++ [(k, .inr i, some (.inr (m.1, x.1)))] } q _ _ bs (O.lay τ.1 x.2, τ.2.1, Function.update τ.2.2 (k, i) x.1) (l₁ ++ l₂) (b.2.2 _)
      ⟨w.1, fun p u => w.2.1 p (by simp only [List.mem_append, List.mem_cons] at u ⊢; tauto), fun k' i' b' u m' u' shut => by
        have ne : (k', i') ≠ (k, i) := fun c => by rw [c] at shut; simp at shut
        obtain ⟨f', a, c⟩ := w.2.2 k' i' b' u m' u' ((Function.update_of_ne ne ..).symm.trans shut)
        refine ⟨f', a, List.mem_append.2 ((List.mem_append.1 c).imp_right fun d => (List.mem_cons.1 d).resolve_left fun same => ne ?_)⟩
        obtain ⟨y, -, e⟩ := (PMF.mem_support_map_iff ..).1 (same ▸ (PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩)
        exact congrArg (·.1.1) e⟩ (by simp only [List.length_append]; omega)
    rw [draws_append, expect_bind] at ih
    refine (miss (c := 2 * (all * (1 / 2 ^ 319))) (fun _ => expect_le_one _ fun _ => worst_le g one) ((union_le _ (g.inputs x.2) _ fun y _ => draws_rare l₁ fun p u => (w.2.1 p (List.mem_append_left _ u)).1 y).trans ?_)
      fun a good => ?_).trans ((add_le_add_left ih _).trans (le_of_eq ?_))
    · gcongr; exacts [Nat.cast_le_ofNat.2 (rare.2 _ ((PMF.mem_support_map_iff ..).2 ⟨x, hx, rfl⟩)), by omega]
    · rw [expect_map]
      refine expect_mono _ fun c => iSup₂_le fun e t => ?_
      have u := t.2.2.1 _ (List.mem_append_right _ (.head _))
      rw [build, show look e.2 (k, i) = _ from u]
      refine le_iSup₂_of_le e ⟨?_, t.2.1, fun y s => t.2.2.1 y (by simp only [List.mem_append, List.mem_cons] at s ⊢; tauto), fun key p s => ?_⟩ le_rfl
      · rw [List.map_append]
        exact g.lay _ _ _ _ _ (by simpa using t.1) (List.forall_mem_map.2 fun m' s y s' c => good ⟨y, s', m', s, c⟩)
      · by_cases c : key = (k, i)
        · subst c; obtain rfl : x.1 = p := by simpa using s
          exact ⟨_, u⟩
        · exact t.2.2.2 key p ((Function.update_of_ne c ..).symm.trans s)
    · simp only [List.length_append, List.length_cons]; push_cast; ring
  | .nextBatch next, n + 1, v, q, _, _, bs, τ, l, b, w, le => by
    rw [World.steps]
    cases e₁ : sched v with
    | none => exact ((expect_mono _ fun z => iSup₂_le fun _ _ => by rw [build, e₁]; rfl).trans_eq (expect_const ..)).trans le_self_add
    | some t' =>
    obtain ⟨few, told⟩ := fits v t' e₁
    let x := t'.members.map fun m => (m.1, own t' m.1)
    let s f : Shown I.later := (t'.mode, f, t'.corrupted.map (·, ()))
    let key (u : (ClientRequest × C) × ℕ) := ((bs.length, u.2), u.1.1)
    refine (expect_mono _ (G := fun z => expect (whole O τ.1 t'.mode (now t') x) fun a => worst g leak bitCheck sched count F (next (s a.1.1)) n { v with batches := v.batches ++ [s a.1.1] } (bs ++ [t'])
      (a.1.2.2, τ.2.1 ++ [a.1.2.1], τ.2.2) (z ++ (x.zipIdx.zip a.2).map (Prod.map key id))) fun z => iSup₂_le fun e t => ?_).trans ?_
    · erw [build, e₁, Option.elim, Tree.out, batch_eq told, expect_bind, expect_map, everyone_corrupted]
      have := g.batch _ _ _ t'.mode (now t') x t.1
      simp only [x, List.map_map, Function.comp_def] at this
      refine this _ _ ?_
      rintro ⟨_, pk, σ⟩ ⟨⟨_, f, τ'⟩, d⟩ ⟨rfl, r, r'⟩
      have len : d.length = x.zipIdx.length := by simpa [x] using (congrArg List.length r).symm
      have held : e.2.length = bs.length := by simpa using congrArg List.length t.2.1
      refine le_iSup₂_of_le (σ, _) ⟨?_, ?_, List.forall_mem_append.2 ⟨fun y u => look_more (t.2.2.1 y u) _, List.forall_mem_map.2 fun y u => ?_⟩, fun key p u => (t.2.2.2 key p u).imp fun _ u => look_more u _⟩
        (le_of_eq (by rw [List.map_append]; rfl))
      · rw [List.map_append, List.map_map]
        conv at r' => enter [2, 2]; dsimp only; rw [← List.map_snd_zip len.le, List.map_map]
        exact r'
      · simp [t.2.1, Function.comp_def]
      · obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem u
        have := congrArg (·[j]?) r
        simp only [List.length_zip, len, min_self, List.length_zipIdx, List.length_map, x] at lt
        simp only [List.length_zipIdx, List.length_map, x] at len
        simp [lt, len] at this
        simp [look, key, ← held, x, lt, this]
    · have shown : t'.corrupted.zipIdx.map (fun m => (m.1, ())) = t'.corrupted.map (·, ()) := List.ext_getElem (by simp) (by simp)
      simp only [whole, expect_bind, expect_map]
      erw [batch_eq rfl, expect_swap, expect_bind, expect_map, expect_map]
      dsimp only; rw [shown]
      refine more fun a ha => ?_
      have ih := steps (next (s a.1)) n { v with batches := v.batches ++ [s a.1] } q _ _ (bs ++ [t']) (a.2.2, τ.2.1 ++ [a.2.1], τ.2.2) (l ++ (x.zipIdx.map fun u => (a.2.1 u.2 u.1).map (u, ·)).map (·.map (Prod.map key id))) (b _)
        ⟨by simpa using w.1, List.forall_mem_append.2 ⟨w.2.1, List.forall_mem_map.2 (List.forall_mem_map.2 fun u _ => .map (.map (g.rare _ _ _ a ha ..)))⟩, fun k i b' u m u' shut => by
          by_cases lt : k < bs.length
          · obtain ⟨f, c, d⟩ := w.2.2 k i b' ((List.getElem?_append_left lt).symm.trans u) m u' shut
            exact ⟨f, (List.getElem?_append_left (w.1 ▸ lt)).trans c, List.mem_append_left _ d⟩
          obtain rfl : k = bs.length := by have := (List.getElem?_eq_some_iff.1 u).1; simp at this; omega
          obtain rfl : t' = b' := by simpa using u
          refine ⟨a.2.1, by simp [← w.1], List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨((m.1, own t' m.1), i), List.mem_zipIdx_iff_getElem?.2 ?_, rfl⟩, PMF.map_comp ..⟩)⟩
          rw [List.getElem?_map, show t'.members[i]? = _ from u']; rfl⟩ (by simp only [List.length_append, List.length_map, List.length_zipIdx, x]; rw [Nat.succ_mul] at le; omega)
      rw [draws_append, draws_map, draws_zip, expect_bind, List.map_append] at ih
      simp only [expect_map] at ih
      refine ih.trans (add_le_add le_rfl ?_)
      gcongr ?_ * _
      simp only [List.length_append, List.length_map, List.length_zipIdx, x, Nat.cast_le]; rw [Nat.succ_mul n]; omega
omit one fits
theorem near_map {α β : Type} (f : α → β) {a b ε} (near : statisticalDistance (VerifiableInference.Prob a) (eventProbability b) ≤ ε) : statisticalDistance (VerifiableInference.Prob (f <$> a)) (eventProbability (b.map f)) ≤ ε := by
  simp only [statisticalDistance, VerifiableInference.Prob, Extending.run_map, eventProbability, PMF.toOuterMeasure_map_apply] at near ⊢
  exact iSup_le fun event => (le_iSup_of_le (f ⁻¹' event) le_rfl).trans near
include g
set_option exponentiation.threshold 400 in
/-- **From all clients at once to each at any later time.** -/
theorem later [Lifetime] {s : Service I} {limits : Limits I.Mode} {ε} (zk : ZeroKnowledgeBy S s leak limits ε)
    (fits : ∀ b : Batch I.Mode, limits.admits b.mode (b.members.map (·.1)) → b.members.length ≤ 2 ^ 32 ∧ leak (everyone b) = PMF.pure (join b.mode (now b) (b.members.map (own b ·.1)), bitCheck b))
    (few : limits.batches ≤ Lifetime.turns ∧ limits.queries ≤ 2 ^ 64) : ZeroKnowledgeLater O.simulator s now bitCheck own limits (ε + 1 / 2 ^ 192) := by
  refine Star.remembered (I := I.later) (X := O.late.byAsk) fun run => ?_
  let root c p := build run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p } []
  have ok c p := build_ok (P := fun b => limits.admits b.mode (b.members.map (·.1))) (fun v b m => everyone_members b ▸ run.fits v b m) _ run.batchCount { commitment := c, published := p } [] _ _ _ (run.bounded c p)
  have near := (zk ⟨scheduler root, fun c p => (root c p).erase, run.batchCount, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m, fun c p => (ok c p).2, run.few⟩).1
  have real : s.later.world.experiment run.scheduler run.adversary run.batchCount = back root <$> s.world.experiment (scheduler root) (fun c p => (root c p).erase) run.batchCount :=
    Eq.trans ((Ride.assoc ..).trans (congrArg (RandomizedOracleAlgorithm.bind _) (funext fun y => (build_real s ..).symm))) (Extending.experiment_back s.world root _).symm
  refine (Extending.triangle _ (eventProbability (((S.world leak run.batchCount).experiment (scheduler root) (fun c p => (root c p).erase) run.batchCount).map (back root))) _).trans (add_le_add ?_ ?_)
  · rw [real]; exact near_map _ near
  have le E : pr (((S.world leak run.batchCount).experiment (scheduler root) (fun c p => (root c p).erase) run.batchCount).map (back root)) E ≤
      pr (run.ideal O.late.byAsk fun b => PMF.pure (now b, b.toldAt bitCheck own)) E + 1 / 2 ^ 192 := by
    refine (congrArg (pr · E) ((Extending.experiment_back (S.world leak run.batchCount) root _).trans (PMF.bind_map ..))).trans_le (le_of_le_of_eq ?_ (congrArg (pr · E + _) ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm)
    rw [show ∀ p, pr p E = _ from (event_eq · E), show ∀ p, pr p E = _ from (event_eq · E), expect_bind, expect_bind]
    refine more fun y _ => le_trans ?_ ((steps g (all := 2 ^ 62) (count := run.batchCount) (F := E.indicator 1) (fun v => Set.indicator_le_self' (fun _ _ => zero_le_one) v) (fun v b m => fits b (run.fits v b m)) _ run.batchCount { commitment := y.1, published := y.2.1 } _ _ _ [] (y.2.2, [], fun _ => none) [] (run.bounded y.1 y.2.1)
      ⟨rfl, nofun, nofun⟩ (by have := run.few; have := Lifetime.most; simp only [List.length_nil]; omega)).trans (add_le_add le_rfl ?_))
    · rw [draws, expect_pure]; exact le_iSup₂_of_le (y.2.2, []) ⟨g.start _, rfl, nofun, nofun⟩ le_rfl
    refine (mul_le_mul_left (Nat.cast_le.2 (show _ ≤ 2 ^ 65 by have := run.few; have := Lifetime.most; simp only [List.length_nil]; omega)) _).trans ?_
    over_turns
  refine iSup_le fun E => max_le (tsub_le_iff_left.2 (le E)) (tsub_le_iff_left.2 ((ENNReal.add_le_add_iff_right (pr_ne_top _ Eᶜ)).1 ((pr_add_compl ..).trans_le ?_)))
  rw [add_assoc, add_comm (1 / _)]
  exact (pr_add_compl _ E).symm.trans_le (add_le_add le_rfl (le _))
end FlashProve.Compiler.Later
