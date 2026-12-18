-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BitsLater.lean: clients show their files, with the opening of their bits, at any later time. After KL/BitsGame and KL/LaterGives. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.BitsLifts
import KL.SlotAskLater
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler
variable {I : Interface} {Mode A B N C D X : Type}
/-- What an ask tells: the bits of a slot, or the request of this number with its score, and its bits if it is served. -/
def Batch.toldWithBits (batch : Batch Mode) (bits : Batch Mode → ℕ → C) (own : Batch Mode → ClientRequest → D) (served : D → Bool) : ℕ ⊕ ℕ → C ⊕ Option (ClientRequest × D × Option C)
  | .inl slot => .inl (bits batch slot)
  | .inr number => .inr (batch.members[number]?.map fun member => let score := own batch member.1; (member.1, score, if served score then some (bits batch number) else none))
/-- **Zero knowledge when clients show their files, with the opening of their bits, at any later time.** "now" is told with a batch, the bits of a slot when it is asked, and a request with its score and bits when its client shows. -/
def ZeroKnowledgeLaterWithBits (simulator : ServiceSimulator (I.withBits X).later N (C ⊕ Option (ClientRequest × D × Option C))) (service : Service (I.withBits X))
    (now : Batch I.Mode → N) (bits : Batch I.Mode → ℕ → C) (own : Batch I.Mode → ClientRequest → D) (served : D → Bool) (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ZeroKnowledgeBy simulator.byAsk service.later (fun batch => PMF.pure (now batch, batch.toldWithBits bits own served)) limits error
section
variable {S : ServiceSimulator I A B} (opens : S.Opens X C) (most : ℕ)
namespace ServiceSimulator.Opens
/-- It keeps its state at each batch, and opens slots from that. -/
abbrev Kept (S : ServiceSimulator I A B) (X : Type) : Type := S.State × List S.State × (ℕ → ℕ → Option X)
def planned (σ : Kept S X) : Openings S X C := (σ.1, σ.2.1.mapIdx fun turn state => opens state turn, σ.2.2)
def unseated : ServiceSimulator (I.withBits X) (A × (ℕ → Option C)) C where
  State := Kept S X
  start n := (S.start n).map fun x => (x.1, x.2.1, x.2.2, [], fun _ _ => none)
  query σ y := (S.query σ.1 y).map fun x => (x.1, x.2, σ.2)
  batch σ mode requests told := (S.batch σ.1 mode requests told.1).map fun made => (made.1, fun i => (made.2.1 i, none), made.2.2, σ.2.1 ++ [made.2.2], σ.2.2)
  part σ turn slot bits := (reveal most (planned opens σ) turn fun other => if other = slot then some bits else none).map fun τ => (τ.2.2 turn slot, τ.1, σ.2.1, τ.2.2)
end ServiceSimulator.Opens
def Opening.unseated (O : Opening S N D) : Opening (ServiceSimulator.Opens.unseated opens most) N D :=
  ⟨O.Mark, fun σ m n => (O.draft σ.1 m n).map fun z => (z.1, fun i u => (z.2.1 i u).map (Prod.map (·, none) id), z.2.2, σ.2.1 ++ [z.2.2], σ.2.2), fun σ m => (O.lay σ.1 m, σ.2)⟩
end
variable (seat : I.Package → Option ℕ)
/-- A shown request with its package and slot. -/
def seatShown (part : Option (I.withBits X).later.Part) : Option (ClientRequest × I.Package × ℕ) := (part.bind (·.getRight?)).bind fun own => (seat own.2.1).map (own.1, own.2.1, ·)
def withOpening (own : ClientRequest × I.Package × ℕ) (opening : Option (I.withBits X).later.Part) : Option (I.withBits X).later.Part := some (.inr (own.1, own.2.1, opening.bind (·.getLeft?)))
/-- At a showing it makes the package, and then opens its slot. -/
def ServiceSimulator.showingBits (U : ServiceSimulator (I.withBits X).later N (C ⊕ Option (ClientRequest × D))) : ServiceSimulator (I.withBits X).later N (C ⊕ Option (ClientRequest × D × Option C)) :=
  { U with part σ turn ask told := (U.part σ turn ask (told.map id (·.map fun t => (t.1, t.2.1)))).bind fun x =>
      (seatShown seat x.1).elim (.pure x) fun own => ((told.getRight?.bind id).bind (·.2.2)).elim (.pure x) fun bits => (U.part x.2 turn (.inl own.2.2) (.inl bits)).map fun y => (withOpening own y.1, y.2) }
/-- **The simulator**; an input that was asked keeps its answer. -/
def Opening.bitsSimulator [Inhabited I.Package] {S : ServiceSimulator I A B} (O : Opening S N D) (opens : S.Opens X C) (most : ℕ) :=
  ((Later.kept (O.unseated opens most)).simulator.showingBits seat).extend (Star.same _).remembering
end VerifiableInference
namespace FlashProve.Compiler.Later
open VerifiableInference Prob Posting Star OwnSlot Function ServiceSimulator.Opens
local notation "Batch" => VerifiableInference.Batch
variable {I : Interface} {A B N C D X : Type}
/-- The same opening, and values whose setting keeps the relation. -/
def Keeps {L σ : Type} (R : L → σ → σ → Prop) (a b : Option (Bytes → X × (σ → σ))) : Prop :=
  Option.Rel (fun f g => ∀ x, (f x).1 = (g x).1 ∧ ∀ l u v, R l u v → R l ((f x).2 u) ((g x).2 v)) a b
/-- Slots are opened alike before and after the clients' values are set. -/
def Fits {L σ : Type} (R : L → σ → σ → Prop) (opens : σ → ℕ → ℕ → C → Option (Bytes → X × (σ → σ))) : Prop := ∀ l u v, R l u v → ∀ k s c, Keeps R (opens u k s c) (opens v k s c)
theorem mapped {S S' : ServiceSimulator I A B} (f : S'.State → S.State) (start : ∀ n, S.start n = (S'.start n).map fun x => (x.1, x.2.1, f x.2.2)) (query : ∀ σ y, S.query (f σ) y = (S'.query σ y).map (Prod.map id f))
    (batch : ∀ σ m l a, S.batch (f σ) m l a = (S'.batch σ m l a).map fun x => (x.1, x.2.1, f x.2.2)) (part : ∀ σ k a b, S.part (f σ) k a b = (S'.part σ k a b).map (Prod.map id f)) {s leak limits ε} (zk : ZeroKnowledgeBy S s leak limits ε) :
    ZeroKnowledgeBy S' s leak limits ε := fun run => by
  have alike : Drawn.Alike (S.world leak run.batchCount) (S'.world leak run.batchCount) (fun σ τ => σ = (f τ.1, τ.2)) fun _ => True := by
    refine ⟨fun U G next => ?_, fun _ => rfl, ?_, ?_, ?_⟩
    · simp only [ServiceSimulator.world, start, PMF.bind_map, comp_def]; exact congrArg _ (funext fun _ => next _ _ _ _ rfl)
    · rintro _ τ y U G rfl next; simp only [ServiceSimulator.world, query, PMF.bind_map, comp_def]; exact congrArg _ (funext fun _ => next _ _ _ rfl)
    · rintro _ τ b U G - rfl next
      simp only [ServiceSimulator.world, batch, bind, pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, comp_def]
      exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => next _ _ _ rfl))
    · rintro _ τ i a U G rfl next
      simp only [ServiceSimulator.world]
      cases τ.2[i]?
      exacts [(PMF.pure_bind ..).trans ((next _ _ _ rfl).trans (PMF.pure_bind ..).symm), by simp only [part, PMF.bind_map, comp_def]; exact congrArg _ (funext fun _ => next _ _ _ rfl)]
  have e : (S.world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount = (S'.world leak run.batchCount).experiment run.scheduler run.adversary run.batchCount :=
    alike.start _ _ fun _ _ _ _ r => alike.steps (fun _ _ _ => trivial) _ _ _ _ _ r
  have := zk run; dsimp only at this ⊢; exact e ▸ this
section
variable [Inhabited I.Package] (S : ServiceSimulator I A B)
theorem kept_start (n) : (S.extend (same I).remembering).start n = (S.start n).map fun x => (x.1, x.2.1, ([], ()), x.2.2) := congrArg (PMF.bind _) (funext fun _ => PMF.pure_bind ..)
theorem kept_query (σ y) : (S.extend (same I).remembering).query σ y = (σ.1.1.lookup y).elim ((S.query σ.2 y).map fun x => (x.1, ((y, x.1) :: σ.1.1, ()), x.2)) fun d => .pure (d, σ) := by
  obtain ⟨⟨log, _⟩, σ⟩ := σ
  simp only [ServiceSimulator.extend, Extension.remembering]
  cases log.lookup y; exacts [(PMF.bind_bind ..).trans (congrArg (PMF.bind _) (funext fun _ => PMF.pure_bind ..)), PMF.pure_bind ..]
theorem kept_batch (σ m l a) : (S.extend (same I).remembering).batch σ m l a = (S.batch σ.2 m l a).map fun x => (x.1, fun j => (l.zipIdx.map fun r => (r.1, x.2.1 r.2))[j]?.elim default (·.2), σ.1, x.2.2) := congrArg (PMF.bind _) (funext fun _ => PMF.pure_bind ..)
theorem kept_part (σ k a b) : (S.extend (same I).remembering).part σ k a b = (S.part σ.2 k a b).map fun x => (x.1, σ.1, x.2) := congrArg (PMF.bind _) (funext fun _ => PMF.pure_bind ..)
end
variable {S : ServiceSimulator I A B} {opens : S.Opens X C} {most : ℕ}
theorem unseated_hides [Inhabited I.Package] {s leak limits ε} (zk : ZeroKnowledgeBy (simulator (fun _ => none) opens most) s leak limits ε) : ZeroKnowledgeBy ((unseated opens most).extend (same _).remembering).perAsk s leak limits ε := by
  refine mapped (S := simulator (fun _ => none) opens most) (S' := ((unseated opens most).extend (same _).remembering).perAsk) (Prod.map id (planned opens)) (fun n => ?_) (fun σ y => ?_) (fun σ m l a => ?_) (fun σ k a b => ?_) zk
  · refine (kept_start ..).trans (.trans ?_ (congrArg (PMF.map _) (kept_start ..)).symm); simp only [core, unseated, PMF.map_comp]; exact Eq.symm (PMF.map_comp ..)
  · refine (kept_query ..).trans (.trans ?_ (congrArg (PMF.map _) (kept_query ..)).symm)
    show (σ.1.1.lookup y).elim _ _ = _
    cases σ.1.1.lookup y; exacts [by simp only [core, unseated, Option.elim, PMF.map_comp]; exact Eq.symm (PMF.map_comp ..), Eq.symm (PMF.pure_map ..)]
  · refine (kept_batch ..).trans (.trans ?_ (congrArg (PMF.map _) (kept_batch ..)).symm)
    simp only [core, unseated, PMF.map_comp, PMF.map_bind, reveal]
    refine Eq.trans (congrArg (PMF.bind _) (funext fun y => Eq.trans (congrArg (PMF.map · (lawOf (drawList most 32))) (funext fun z => ?_)) (PMF.map_const ..))) (Eq.symm (PMF.map_comp ..))
    have (l : List ℕ) (τ : S.State) : l.foldl (fun τ _ => τ) τ = τ := by induction l <;> simp_all
    simp [uncovered, fresh, planned, this, List.mapIdx_concat]; rfl
  · refine (kept_part ..).trans (.trans ?_ (congrArg (PMF.map _) (kept_part ..)).symm); simp only [core, unseated, reveal, PMF.map_comp]; exact Eq.symm (PMF.map_comp ..)
variable {O : Opening S N D} {join} (g : Good O join)
def Good.unseated (fits : Fits g.Ahead opens) : Good (O.unseated opens most) fun m n c => (join m n c, fun _ => none) where
  inputs := g.inputs
  Ahead l σ τ := g.Ahead l σ.1 τ.1 ∧ List.Forall₂ (fun a b => ∃ l, g.Ahead l a b) σ.2.1 τ.2.1 ∧ σ.2.2 = τ.2.2
  start σ := ⟨g.start _, List.forall₂_same.2 fun _ _ => ⟨_, g.start _⟩, rfl⟩
  sealed l σ τ r := g.sealed l _ _ r.1
  query l σ τ y r n := (g.query l _ _ y r.1 n).map fun _ _ k => ⟨k.1, k.2, r.2⟩
  part := by
    rintro l ⟨σ, a, c⟩ ⟨τ, b, _⟩ k slot t ⟨r, v, ⟨⟩⟩
    simp only [ServiceSimulator.Opens.unseated, reveal, PMF.map_comp]
    refine (Over.refl _).map ?_
    rintro z _ rfl
    let told s := if s = slot then some t else none
    have new s : Option.Rel (fun x y => x.1 = y.1 ∧ ∀ l u v, g.Ahead l u v → g.Ahead l (x.2 u) (y.2 v)) (fresh (planned opens (σ, a, c)) k told z s) (fresh (planned opens (τ, b, c)) k told z s) := by
      simp only [fresh, planned, List.getElem?_mapIdx]
      split; swap; · exact .none
      obtain _ | bits := told s; · exact .none
      by_cases lt : k < a.length; swap; · rw [List.getElem?_eq_none (not_lt.1 lt), List.getElem?_eq_none (v.length_eq ▸ not_lt.1 lt)]; exact .none
      rw [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (v.length_eq ▸ lt)]
      obtain ⟨_, w⟩ := v.get lt (v.length_eq ▸ lt)
      have := fits _ _ _ w k s bits
      simp only [Option.map_some, Option.bind_some, List.get_eq_getElem] at this ⊢
      revert this; generalize opens (a[k]'lt) k s bits = p; generalize opens (b[k]'(v.length_eq ▸ lt)) k s bits = q
      rintro (e | _); exacts [.some (e _), .none]
    have one s : (fresh (planned opens (σ, a, c)) k told z s).map (·.1) = (fresh (planned opens (τ, b, c)) k told z s).map (·.1) := by
      have := new s; revert this; generalize fresh _ k told z s = p; generalize fresh _ k told z s = q; rintro (e | _); exacts [congrArg some e.1, rfl]
    have all : ∀ (L : List ℕ) u w, g.Ahead l u w → g.Ahead l (L.foldl (fun x s => (fresh (planned opens (σ, a, c)) k told z s).elim x (·.2 x)) u) (L.foldl (fun x s => (fresh (planned opens (τ, b, c)) k told z s).elim x (·.2 x)) w) := fun L => by
      induction L with
      | nil => exact fun _ _ => id
      | cons s L ih =>
        refine fun u w e => ih _ _ ?_
        dsimp only
        have := new s; revert this; generalize fresh _ k told z s = p; generalize fresh _ k told z s = q; rintro (e' | _); exacts [e'.2 _ _ _ e, e]
    have same : (uncovered most (planned opens (σ, a, c)) k told z).2.2 = (uncovered most (planned opens (τ, b, c)) k told z).2.2 := congrArg (update c k) (funext fun s => congrArg _ (one s))
    exact ⟨congrFun₂ same k slot, all _ _ _ r, v, same⟩
  batch := by
    rintro l ⟨σ, a, c⟩ ⟨τ, b, _⟩ m n x ⟨r, v, ⟨⟩⟩
    refine .of ((g.batch l σ τ m n x r).map (g := fun y => ((y.1.1, fun i u => (y.1.2.1 i u).map (Prod.map (·, none) id), y.1.2.2, b ++ [y.1.2.2], c), y.2.map (Prod.map (·, none) id))) fun p q k => ?_) rfl ?_
    · exact ⟨k.1, by have := congrArg (List.map (·, (none : Option X))) k.2.1; simp only [List.map_map] at this ⊢; exact this, by dsimp only; erw [List.map_map]; exact k.2.2, List.rel_append v (.cons ⟨_, k.2.2⟩ .nil), rfl⟩
    simp only [whole, Opening.unseated, PMF.bind_map, PMF.map_bind, comp_def, draws_seats, PMF.map_comp]; rfl
  lay l m l' σ τ r u := ⟨g.lay _ _ _ _ _ r.1 u, r.2⟩
  rare τ m n z u i x := let ⟨y, v, e⟩ := (PMF.mem_support_map_iff ..).1 u; e ▸ .map (g.rare _ _ _ y v _ _)
theorem Over.source {α β : Type} {a : PMF α} {b : PMF β} {R} (k : Over a b R) {y} (m : y ∈ b.support) : ∃ x ∈ a.support, R x y := by
  let E := {y | ∃ x ∈ a.support, R x y}
  have := k (a.support.indicator 1) (E.indicator 1) fun x y r => by by_cases c : x ∈ a.support; exacts [by rw [Set.indicator_of_mem c, Set.indicator_of_mem (show y ∈ E from ⟨x, c, r⟩)]; rfl, by rw [Set.indicator_of_notMem c]; exact zero_le]
  rw [← Ride.event_eq, ← Ride.event_eq, show eventProbability a a.support = 1 from (PMF.toOuterMeasure_apply_eq_one_iff ..).2 .rfl] at this
  exact (PMF.toOuterMeasure_apply_eq_one_iff b E).1 (le_antisymm (by rw [← (PMF.toOuterMeasure_apply_eq_one_iff b Set.univ).2 (Set.subset_univ _)]; exact MeasureTheory.measure_mono (Set.subset_univ _)) this) m
/-- A package has a slot only for a served request, and the slot is its number. -/
def Seats (O : Opening S N D) (seat : I.Package → Option ℕ) (passes : D → Bool) : Prop := ∀ τ m n, ∀ z ∈ (O.draft τ m n).support, ∀ i u, ∀ p ∈ (z.2.1 i u).support, ∀ s ∈ seat p.1, s = i ∧ passes u.2
include g in
theorem Good.seats {ask} {piece : I.Part → ℕ → Option X} {seat ok served} {bit : B → ℕ → C} (k : Bits.Sealed S ask piece seat ok served bit most) {passes : D → Bool} (fail : D) (no : passes fail = false)
    (numbered : ∀ m n l, ok (join m n l) ∧ ∀ s ∈ served (join m n l), ∃ d ∈ l[s]?, passes d) : Seats O seat passes := fun τ m n z u i t p v s w => by
  let x := List.replicate i (t.1, fail) ++ [t]
  obtain ⟨y, v'⟩ := (draws ((List.replicate i (t.1, fail)).zipIdx.map fun u => z.2.1 u.2 u.1)).support_nonempty
  have long : y.length = i := by simpa using draws_length v'
  obtain ⟨a, m', -, e, -⟩ := (g.batch [] τ τ m n x (g.start _)).source (y := (z, y ++ [p])) ((PMF.mem_support_bind_iff ..).2 ⟨z, u, (PMF.mem_support_map_iff ..).2 ⟨_, by
    rw [List.zipIdx_append, List.map_append, draws_append]
    exact (PMF.mem_support_bind_iff ..).2 ⟨y, v', (PMF.mem_support_map_iff ..).2 ⟨[p], (PMF.mem_support_bind_iff ..).2 ⟨p, by simpa using v, (PMF.mem_support_map_iff ..).2 ⟨[], (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩⟩, rfl⟩⟩, rfl⟩⟩)
  have e' : a.2.1 i = p.1 := by simpa [x, long, List.getElem?_append_right] using congrArg (·[i]?) e
  obtain ⟨d, at', yes⟩ := (numbered m n _).2 s (k.seats _ _ _ _ (numbered ..).1 a m' i s (e' ▸ w))
  obtain lt | rfl | lt := lt_trichotomy s i
  · obtain rfl : fail = d := by simpa [x, List.getElem?_append_left, lt] using at'
    cases no.symm.trans yes
  · obtain rfl : t.2 = d := by simpa [x] using at'
    exact ⟨rfl, yes⟩
  have := (List.getElem?_eq_some_iff.1 at').1; simp [x] at this; omega
theorem Seats.shown [Inhabited I.Package] {seat passes} (k : Seats O seat passes) : Seats (kept (O.unseated opens most)) (seat ·.1) passes := fun τ m n z u i t p v => by
  obtain ⟨y, u₁, u₂⟩ := (PMF.mem_support_bind_iff ..).1 u; obtain ⟨w, u₃, rfl⟩ := (PMF.mem_support_map_iff ..).1 u₂; cases (PMF.mem_support_pure_iff ..).1 u₃
  obtain ⟨y, u₄, rfl⟩ := (PMF.mem_support_map_iff ..).1 u₁; obtain ⟨p, v₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 v; obtain ⟨p, v₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 v₁
  exact k _ _ _ y u₄ i t p v₂

/-! ## A showing is two asks: the number, then the slot -/
section
variable (seat : I.Package → Option ℕ) (sched : ServiceView (I.withBits X).later → Option (Batch I.Mode))
def twice : Adversary (I.withBits X).later → ℕ → ServiceView (I.withBits X).later → Posting.Tree (I.withBits X).later (ServiceView (I.withBits X).later)
  | .stop, _, v | .nextBatch _, 0, v => .stop v
  | .query x next, n, v => .query x fun d => twice (next d) n { v with queryLog := v.queryLog ++ [(x, d)] }
  | .sample b next, n, v => .sample b fun d => twice (next d) n { v with randomSamples := v.randomSamples ++ [d.val] }
  | .nextBatch next, n + 1, v => (sched v).elim (.stop v) fun b => .nextBatch v b fun s => twice (next s) n { v with batches := v.batches ++ [s] }
  | .askPart i a next, n, v => .askPart i a fun p => (seatShown seat p).elim (twice (next p) n { v with parts := v.parts ++ [(i, a, p)] }) fun own =>
    .askPart i (.inl own.2.2) fun q => twice (next (withOpening own q)) n { v with parts := v.parts ++ [(i, a, withOpening own q)] }
variable {sched}
theorem twice_ok {P : Batch I.Mode → Prop} (fits : ∀ v, ∀ b ∈ sched v, P b) : ∀ D n v q p s, Adversary.Bounded D q p s → Tree.Batches (I := (I.withBits X).later) P (twice seat sched D n v) ∧ (twice seat sched D n v).erase.Bounded q (2 * p) s
  | .stop, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _ => ⟨trivial, trivial⟩
  | .query _ next, _, _, _, _, _, b => ⟨fun d => (twice_ok fits (next d) _ _ _ _ _ (b.2 d)).1, b.1, fun d => (twice_ok fits (next d) _ _ _ _ _ (b.2 d)).2⟩
  | .sample _ next, _, _, _, _, _, b => ⟨fun d => (twice_ok fits (next d) _ _ _ _ _ (b d)).1, fun d => (twice_ok fits (next d) _ _ _ _ _ (b d)).2⟩
  | .askPart i a next, n, v, q, p, s, b => by
    have k x w := twice_ok fits (next x) n w _ _ _ (b.2.2 x)
    have := b.1
    refine ⟨fun x => ?_, by omega, b.2.1, fun x => ?_⟩ <;> dsimp only <;> cases seatShown seat x
    exacts [(k ..).1, fun _ => (k ..).1, (k ..).2.mono le_rfl (by omega), ⟨by omega, b.2.1, fun _ => (k ..).2.mono le_rfl (by omega)⟩]
  | .nextBatch next, n + 1, v, _, _, _, b => by
    rw [twice]
    cases e : sched v
    exacts [⟨trivial, trivial⟩, ⟨⟨fits _ _ e, fun d => (twice_ok fits (next _) _ _ _ _ _ (b _)).1⟩, fun d => (twice_ok fits (next _) _ _ _ _ _ (b _)).2⟩]
variable (ask : I.Ask) (piece : I.Part → ℕ → Option X)
def dressed (seat : I.Package → Option ℕ) (held : Held I) (opened : List (ℕ → Option X)) : Held (I.withBits X) := held.zipWith (fun l o => l.map fun e => (e.1, e.2, (seat e.2).bind o)) opened
theorem twice_real (s : Service I) : ∀ D n v σ (held : Held I) opened, held.length = opened.length →
    (twice seat sched D n v).out (s.withBits ask piece fun _ => none).later.world n ((σ, opened), dressed (fun _ => none) held opened) = (s.withBits ask piece seat).later.world.steps sched D n v ((σ, opened), dressed seat held opened)
  | .stop, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _ => rfl
  | .query x next, _, _, _, _, _, l => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => twice_real s (next d) _ _ _ _ _ l)
  | .sample b next, _, _, _, _, _, l => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => twice_real s (next d) _ _ _ _ _ l)
  | .askPart i (.inl slot) next, n, v, σ, held, opened, l => by
    have e : seatShown (X := X) seat ((opened[i]?.bind (· slot)).map .inl) = none := by cases opened[i]?.bind (· slot) <;> rfl
    refine Eq.trans ?_ (twice_real s (next ((opened[i]?.bind (· slot)).map .inl)) n _ _ _ _ l)
    show ((seatShown seat _).elim _ _ : Posting.Tree _ _).out _ _ _ = _
    erw [e]; rfl
  | .askPart i (.inr j) next, n, v, σ, held, opened, l => by
    have look seat : (dressed seat held opened)[i]?.bind (·[j]?) = opened[i]?.bind fun o => (held[i]?.bind (·[j]?)).map fun e => (e.1, e.2, (seat e.2).bind o) := by
      simp only [dressed, List.getElem?_zipWith]; cases held[i]? <;> cases opened[i]? <;> simp
    refine Eq.trans ?_ (twice_real s (next (((dressed seat held opened)[i]?.bind (·[j]?)).map .inr)) n _ _ _ _ l)
    show ((seatShown seat (((dressed (fun _ => none) held opened)[i]?.bind (·[j]?)).map .inr)).elim (twice seat sched (next (((dressed (fun _ => none) held opened)[i]?.bind (·[j]?)).map .inr)) n { v with parts := v.parts ++ [(i, .inr j, ((dressed (fun _ => none) held opened)[i]?.bind (·[j]?)).map .inr)] }) _ : Posting.Tree _ _).out _ _ _ = _
    rw [look, look]
    cases e : opened[i]?; · rfl
    obtain _ | ⟨r, p⟩ := held[i]?.bind (·[j]?); · rfl
    simp only [Option.bind_some, Option.map_some, seatShown, Sum.getRight?_inr, Option.bind_none]
    obtain _ | slot := seat p; · rfl
    rename_i o
    have : withOpening (I := I) (r, p, slot) ((opened[i]?.bind (· slot)).map .inl) = some (.inr (r, p, o slot)) := by rw [e, Option.bind_some]; cases o slot <;> rfl
    exact this ▸ rfl
  | .nextBatch next, n + 1, v, σ, held, opened, l => by
    rw [twice, World.steps]
    obtain _ | b := sched v; · rfl
    refine ((Ride.assoc ..).trans ((Ride.assoc ..).trans (Ride.assoc ..))).trans (Eq.trans (congrArg _ (funext fun y => ?_)) ((Ride.assoc ..).trans ((Ride.assoc ..).trans (Ride.assoc ..))).symm)
    refine (Ride.assoc ..).trans (Eq.trans (congrArg _ (funext fun p => ?_)) (Ride.assoc ..).symm)
    have := fun x w => twice_real s (next x) n w p.2 (held ++ [(b.members.map (·.1)).zipIdx.map fun r => (r.1, y.2.1 r.2)]) (opened ++ [fun slot => p.1.bind (piece · slot)]) (by simp [l])
    simp only [dressed, List.zipWith_append l, List.zipWith_cons_cons, List.zipWith_nil_left, List.map_map] at this
    exact this _ _
end
section
variable [Inhabited I.Package] {S : ServiceSimulator (I.withBits X) A C} {O : Opening S N D} {seat : I.Package → Option ℕ} {passes : D → Bool} (k : Seats O (seat ·.1) passes)
  {now : Batch I.Mode → N} {bits : Batch I.Mode → ℕ → C} {own : Batch I.Mode → ClientRequest → D} {c : ℕ} {sched}
abbrev toldByAsk (bits : Batch I.Mode → ℕ → C) (own : Batch I.Mode → ClientRequest → D) (batch : Batch I.Mode) : ℕ ⊕ ℕ → C ⊕ Option (ClientRequest × D)
  | .inl ask => .inl (bits batch ask)
  | .inr number => .inr (batch.members[number]?.map fun member => (member.1, own batch member.1))
variable (seat passes own) in
def Sits (bs : List (Batch I.Mode)) (σ : O.late.State) : Prop :=
  (∀ f ∈ σ.2.1, ∀ i u, ∀ p ∈ (f i u).support, ∀ s ∈ seat p.1.1, s = i ∧ passes u.2) ∧ ∀ t i, ∀ p ∈ σ.2.2 (t, i), ∃ b ∈ bs[t]?, ∃ m ∈ b.members[i]?, ∀ s ∈ seat p.1, s = i ∧ passes (own b m.1)
theorem Sits.part {bs σ t b} (r : Sits seat passes own bs σ) (e : bs[t]? = some b) (a) : ∀ x ∈ (O.late.part σ t a (toldByAsk bits own b a)).support, Sits seat passes own bs x.2 ∧
    ∀ y ∈ seatShown seat x.1, ∃ m ∈ b.members[y.2.2]?, a = .inr y.2.2 ∧ passes (own b m.1) := fun x u => by
  obtain a | j := a
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact ⟨r, by cases y.1 <;> nofun⟩
  simp only [toldByAsk] at u
  rcases m : b.members[j]? with _ | z <;> rw [m] at u; · cases (PMF.mem_support_pure_iff ..).1 u; exact ⟨r, nofun⟩
  have fine {q p} (w : ∀ s ∈ seat p.1, s = j ∧ passes (own b z.1)) : ∀ y ∈ seatShown (X := X) seat (some (.inr (q, p))), ∃ m ∈ b.members[y.2.2]?, (.inr j : ℕ ⊕ ℕ) = .inr y.2.2 ∧ passes (own b m.1) := fun y v => by
    obtain ⟨s, v', rfl⟩ := Option.map_eq_some_iff.1 v; obtain ⟨rfl, w'⟩ := w s v'; exact ⟨z, m, rfl, w'⟩
  simp only [Opening.late, Option.map_some] at u
  rcases c : σ.2.2 (t, j) with _ | p <;> rw [c] at u; swap
  · cases (PMF.mem_support_pure_iff ..).1 u
    obtain ⟨_, e', _, m', w⟩ := r.2 t j p c; cases e.symm.trans e'; cases m.symm.trans m'
    exact ⟨r, fine w⟩
  rcases f : σ.2.1[t]? with _ | f' <;> rw [f] at u; · cases (PMF.mem_support_pure_iff ..).1 u; exact ⟨r, nofun⟩
  obtain ⟨p, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
  have w := r.1 f' (List.mem_of_getElem? f) j _ p v
  refine ⟨⟨r.1, fun t' i q n => ?_⟩, fine w⟩
  by_cases same : (t', i) = (t, j)
  · cases same; cases (update_self ..).symm.trans n; exact ⟨b, e, z, m, w⟩
  · exact r.2 t' i q ((update_of_ne same ..).symm.trans n)
include k
theorem twice_ideal : ∀ D n v (σ : O.simulator.State) (bs : List (Batch I.Mode)), Sits seat passes own bs σ.2 →
    (twice seat sched D n v).out (O.simulator.byAsk.world (fun b => PMF.pure (now b, toldByAsk bits own b)) c) n (σ, bs.map (toldByAsk bits own)) =
      ((O.simulator.showingBits seat).byAsk.world (fun b => PMF.pure (now b, b.toldWithBits bits own passes)) c).steps sched D n v (σ, bs.map (·.toldWithBits bits own passes))
  | .stop, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _ => rfl
  | .query x next, _, _, σ, _, r => (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans (ProofService.bind_congr_support _ fun d m => (twice_ideal (next _) _ _ _ _ (by
      replace m := Eq.mp (congrArg (d ∈ PMF.support ·) (kept_query O.late σ x)) m
      revert m; cases σ.1.1.lookup x <;> intro m
      · obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m; obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'; exact r
      · cases (PMF.mem_support_pure_iff ..).1 m; exact r)).symm)))
  | .sample _ next, _, _, _, _, r => congrArg (PMF.bind _) (funext fun _ => twice_ideal (next _) _ _ _ _ r)
  | .askPart t a next, n, v, σ, bs, r => by
    rw [twice, Tree.out, World.steps]
    cases e : bs[t]?
    · erw [part_none (by rw [List.getElem?_map, e]; rfl), part_none (by rw [List.getElem?_map, e]; rfl), pure_then, pure_then]; exact twice_ideal (next _) _ _ _ _ r
    rename_i b
    erw [part_some (by rw [List.getElem?_map, e]; rfl), part_some (by rw [List.getElem?_map, e]; rfl)]
    have less : (b.toldWithBits bits own passes a).map id (·.map fun t => (t.1, t.2.1)) = toldByAsk bits own b a := by cases a; exacts [rfl, congrArg Sum.inr (Option.map_map ..)]
    have step a {σ : O.simulator.State} (r : Sits seat passes own bs σ.2) x (m : x ∈ (O.simulator.part σ t a (toldByAsk bits own b a)).support) : Sits seat passes own bs x.2.2 ∧ ∀ y ∈ seatShown seat x.1, ∃ m ∈ b.members[y.2.2]?, a = .inr y.2.2 ∧ passes (own b m.1) := by
      obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 (Eq.mp (congrArg (x ∈ PMF.support ·) (kept_part O.late ..)) m); exact r.part e a y m'
    refine (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ?_))
    simp only [ServiceSimulator.byAsk, ServiceSimulator.showingBits, less]
    refine (PMF.bind_bind ..).trans (ProofService.bind_congr_support _ fun x m => ?_)
    obtain ⟨r', w⟩ := step a r x m
    simp only [comp]
    cases u : seatShown seat x.1; · exact (PMF.pure_bind ..).trans (twice_ideal (next _) _ _ _ _ r').symm
    rename_i y
    obtain ⟨z, m', rfl, yes⟩ := w y u
    simp only [Option.elim_some, VerifiableInference.Batch.toldWithBits, show b.members[y.2.2]? = some z from m', Option.map_some, Sum.getRight?_inr, Option.bind_some, id, yes, if_true, Tree.out]
    erw [part_some (by rw [List.getElem?_map, e]; rfl)]
    exact (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans (ProofService.bind_congr_support _ fun q m => twice_ideal (next _) _ _ _ _ (step (.inl y.2.2) r' q m).1)))
  | .nextBatch next, n + 1, v, σ, bs, r => by
    rw [twice, World.steps]
    obtain _ | b := sched v; · rfl
    erw [Option.elim_some, Tree.out, batch_eq rfl]; dsimp only; erw [batch_eq rfl]
    refine (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans (ProofService.bind_congr_support _ fun x m => Eq.symm ?_)))
    have := fun s w => twice_ideal (next s) n w x.2.2 (bs ++ [b]) (by
      obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 (Eq.mp (congrArg (x ∈ PMF.support ·) (kept_batch O.late ..)) m); obtain ⟨z, m'', rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
      exact ⟨List.forall_mem_append.2 ⟨r.1, List.forall_mem_singleton.2 (k _ _ _ z m'')⟩, fun t i p u => let ⟨y, e, w⟩ := r.2 t i p u; ⟨y, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, w⟩⟩)
    rw [List.map_append, List.map_append] at this
    exact this _ _
theorem shownWithBits {s : Service I} {ask} {piece : I.Part → ℕ → Option X} {limits : Limits I.Mode} {ε parts} (zk : ZeroKnowledgeLaterByAsk O.simulator (s.withBits ask piece fun _ => none) now bits own { limits with parts := 2 * parts } ε) :
    ZeroKnowledgeLaterWithBits ((O.simulator.showingBits seat).extend (same _).remembering) (s.withBits ask piece seat) now bits own passes { limits with parts } ε := Star.remembered (X := (O.simulator.showingBits seat).byAsk) fun run => by
  let root c p := twice seat run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p }
  replace zk : ZeroKnowledgeBy O.simulator.byAsk (s.withBits ask piece fun _ => none).later (fun b => PMF.pure (now b, toldByAsk bits own b)) { limits with parts := 2 * parts } ε :=
    Eq.mp (congrArg (ZeroKnowledgeBy _ _ · _ _) (funext fun b => congrArg (PMF.pure <| Prod.mk _ ·) (funext fun a => by cases a <;> rfl))) zk
  have near := viaTree (atNoValues.2 zk) root run.few fun c p => twice_ok seat run.fits _ _ _ _ _ _ (run.bounded c p)
  refine (congrArg₂ (statisticalDistance <| VerifiableInference.Prob ·) (Eq.symm ?_) (congrArg eventProbability (Eq.symm ?_))).trans_le near
  · refine ((Ride.assoc ..).trans (Ride.assoc ..)).trans (Eq.trans (congrArg (RandomizedOracleAlgorithm.bind _) (funext fun y => twice_real seat ask piece s _ _ _ _ [] [] rfl)) (Eq.symm ?_))
    exact (Ride.assoc ..).trans (Ride.assoc ..)
  · refine (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans (ProofService.bind_congr_support _ fun y m => (twice_ideal k _ _ _ _ [] ?_).symm)))
    obtain ⟨_, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 (Eq.mp (congrArg (y ∈ PMF.support ·) (kept_start O.late _)) m); obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
    exact ⟨nofun, nofun⟩
end
/-- **From all clients at once and without openings, to each at any later time with its opening**, for any number of asks. -/
theorem laterWithBits [Lifetime] [Inhabited I.Package] {ask} {piece : I.Part → ℕ → Option X} {seat ok served} {bit : B → ℕ → C} (k : Bits.Sealed S ask piece seat ok served bit most) (fits : Fits g.Ahead k.opens) {passes : D → Bool} (seats : Seats O seat passes)
    {s : Service I} {leak now} {check : Batch I.Mode → B} {own} {limits : Limits I.Mode} {ε} (zk : ZeroKnowledgeBy S s leak limits ε) (room : limits.batches ≤ limits.parts)
    (told : ∀ b : Batch I.Mode, limits.admits b.mode (b.members.map (·.1)) → b.members.length ≤ 2 ^ 32 ∧ leak (everyone b) = PMF.pure (join b.mode (now b) (b.members.map (own b ·.1)), check b))
    (few : limits.batches ≤ Lifetime.turns ∧ limits.queries ≤ 2 ^ 64) (parts) :
    ZeroKnowledgeLaterWithBits (O.bitsSimulator seat k.opens most) (s.withBits ask piece seat) now (fun b => bit (check b)) own passes { limits with parts }
      (ε + (limits.queries + limits.batches * (most + most) : ℕ) * ((limits.batches * (most + most) : ℕ) * (1 / 256 ^ 32)) + 1 / 2 ^ 192) :=
  let u : Bits.Sealed S ask piece (fun _ => none) (fun _ => True) (fun _ => []) bit most := { k with seats := fun _ _ _ _ _ _ _ _ => nofun }
  shownWithBits seats.shown (laterByAsk (g.unseated fits).kept rfl (unseated_hides (u.hides (fun _ _ _ => trivial) room zk (2 * parts)))
    (fun b a => (told b a).imp_right fun e => (congrArg (PMF.map _) e).trans ((PMF.pure_map ..).trans (by simp))) few)
end FlashProve.Compiler.Later
