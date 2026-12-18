-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/OnRequestReplay.lean: a world that shows a function of what another world shows. Its experiment is the image of an
experiment of the other world; the scheduler's view is read back by running the adversary again.
-/
import FaceProof.WrapSteps

set_option autoImplicit false
open scoped Classical
noncomputable section

namespace VerifiableInference
open FlashProve.Wrap

/-- A world over the hash, at a fixed hash function. -/
def World.at {I : Interface} (world : World RandomizedOracleAlgorithm I) (hash : Hash) : World PMF I where
  State := world.State
  start := world.start.run hash
  draw bound := (world.draw bound).run hash
  query state input := (world.query state input).run hash
  batch state batch := (world.batch state batch).run hash
  part state index ask := (world.part state index ask).run hash

theorem World.steps_at {I : Interface} (world : World RandomizedOracleAlgorithm I) (hash : Hash) (scheduler) (adversary : Adversary I) :
    ∀ n view state, (world.steps scheduler adversary n view state).run hash = (world.at hash).steps scheduler adversary n view state := by
  induction adversary with
  | stop => exact fun _ _ _ => rfl
  | query x next ih => exact fun n u σ => (rb hash _ _).trans (congrArg _ (funext fun s => ih _ _ _ _))
  | sample b next ih => exact fun n u σ => (rb hash _ _).trans (congrArg _ (funext fun s => ih _ _ _ _))
  | askPart i a next ih => exact fun n u σ => (rb hash _ _).trans (congrArg _ (funext fun s => ih _ _ _ _))
  | nextBatch next ih =>
    intro n u σ
    cases n with
    | zero => rfl
    | succ n =>
      rw [World.steps, World.steps]
      cases scheduler u with
      | none => rfl
      | some b => exact (rb hash _ _).trans (congrArg _ (funext fun s => ih _ _ _ _))

theorem World.experiment_at {I : Interface} (world : World RandomizedOracleAlgorithm I) (hash : Hash) (scheduler adversary) (n : ℕ) :
    (world.experiment scheduler adversary n).run hash = (world.at hash).experiment scheduler adversary n :=
  (rb hash _ _).trans (congrArg _ (funext fun _ => world.steps_at hash _ _ _ _ _))

/-- How the interface J shows what passes through I, with a relation between views that every step keeps. -/
structure Dress (I J : Interface) where
  mode : J.Mode → I.Mode
  published : I.Published → J.Published
  shown : Batch J.Mode → Shown I → Shown J
  ask : J.Ask → I.Ask
  part : J.Ask → Option I.Part → Option J.Part
  Rel : ServiceView I → ServiceView J → Prop
  some : ServiceView I → ServiceView J
  rel_some : ∀ u, Rel u (some u)
  first : ∀ c p, Rel { commitment := c, published := p } { commitment := c, published := published p }
  query : ∀ u v e, Rel u v → Rel { u with queryLog := u.queryLog ++ [e] } { v with queryLog := v.queryLog ++ [e] }
  sample : ∀ u v d, Rel u v → Rel { u with randomSamples := u.randomSamples ++ [d] } { v with randomSamples := v.randomSamples ++ [d] }
  batch : ∀ u v b s, Rel u v → Rel { u with batches := u.batches ++ [s] } { v with batches := v.batches ++ [shown b s] }
  asked : ∀ u v i a p, Rel u v → Rel { u with parts := u.parts ++ [(i, ask a, p)] } { v with parts := v.parts ++ [(i, a, part a p)] }

namespace Dress
variable {I J : Interface} (D : Dress I J) (scheduler : ServiceView J → Option (Batch J.Mode))

def batchOf (b : Batch J.Mode) : Batch I.Mode := ⟨D.mode b.mode, b.members⟩

def translate : Adversary J → ServiceView J → Adversary I
  | .stop, _ => .stop
  | .query x next, v => .query x fun d => translate (next d) { v with queryLog := v.queryLog ++ [(x, d)] }
  | .sample b next, v => .sample b fun d => translate (next d) { v with randomSamples := v.randomSamples ++ [d.val] }
  | .nextBatch next, v => .nextBatch fun s =>
      match scheduler v with
      | none => .stop
      | .some b => translate (next (D.shown b s)) { v with batches := v.batches ++ [D.shown b s] }
  | .askPart i a next, v => .askPart i (D.ask a) fun p => translate (next (D.part a p)) { v with parts := v.parts ++ [(i, a, D.part a p)] }

theorem translate_bounded (adversary : Adversary J) : ∀ v q p k, adversary.Bounded q p k → (D.translate scheduler adversary v).Bounded q p k := by
  induction adversary with
  | stop => exact fun _ _ _ _ _ => trivial
  | query x next ih => exact fun v q p k h => ⟨h.1, fun d => ih d _ _ _ _ (h.2 d)⟩
  | sample b next ih => exact fun v q p k h d => ih d _ _ _ _ (h d)
  | askPart i a next ih => exact fun v q p k h => ⟨h.1, h.2.1, fun d => ih _ _ _ _ _ (h.2.2 _)⟩
  | nextBatch next ih =>
    intro v q p k h
    rw [translate, Adversary.Bounded]
    intro s
    cases scheduler v with
    | none => trivial
    | some b => exact ih _ _ _ _ _ (h _)

def replay : Adversary J → ServiceView J → List (Shown I) → List (ℕ × I.Ask × Option I.Part) → QueryLog → List ℕ → ServiceView J
  | .query x next, v, bs, ps, e :: log, ds => replay (next e.2) { v with queryLog := v.queryLog ++ [(x, e.2)] } bs ps log ds
  | .sample b next, v, bs, ps, log, d :: ds =>
      replay (next (Fin.ofNat (b + 1) d)) { v with randomSamples := v.randomSamples ++ [d] } bs ps log ds
  | .nextBatch next, v, s :: bs, ps, log, ds =>
      match scheduler v with
      | none => v
      | .some b => replay (next (D.shown b s)) { v with batches := v.batches ++ [D.shown b s] } bs ps log ds
  | .askPart i a next, v, bs, p :: ps, log, ds =>
      replay (next (D.part a p.2.2)) { v with parts := v.parts ++ [(i, a, D.part a p.2.2)] } bs ps log ds
  | _, v, _, _, _, _ => v

variable (start : Commitment → J.Published → Adversary J)

def replayFrom (u : ServiceView I) :=
  D.replay scheduler (start u.commitment (D.published u.published)) { commitment := u.commitment, published := D.published u.published }

def back (u : ServiceView I) : ServiceView J :=
  let v := D.replayFrom scheduler start u u.batches u.parts u.queryLog u.randomSamples
  if D.Rel u v then v else D.some u

theorem rel_back (u : ServiceView I) : D.Rel u (D.back scheduler start u) := by
  unfold back
  dsimp only
  split
  · assumption
  · exact D.rel_some u

def InStep (adversary : Adversary J) (v : ServiceView J) (u : ServiceView I) : Prop :=
  (∀ bs ps log ds, D.replayFrom scheduler start u (u.batches ++ bs) (u.parts ++ ps) (u.queryLog ++ log) (u.randomSamples ++ ds) =
    D.replay scheduler adversary v bs ps log ds) ∧ D.Rel u v

variable {D scheduler start} {v : ServiceView J} {u : ServiceView I}

theorem InStep.back {adversary : Adversary J} (h : InStep D scheduler start adversary v u) : D.back scheduler start u = v := by
  have e := h.1 [] [] [] []
  have e' : D.replay scheduler adversary v [] [] [] [] = v := by cases adversary <;> rfl
  simp only [List.append_nil, e'] at e
  simp only [Dress.back, e, h.2, if_true]

theorem InStep.query {x next} (h : InStep D scheduler start (.query x next) v u) (d : Digest) :
    InStep D scheduler start (next d) { v with queryLog := v.queryLog ++ [(x, d)] } { u with queryLog := u.queryLog ++ [(x, d)] } := by
  refine ⟨fun bs ps log ds => ?_, D.query _ _ _ h.2⟩
  have e := h.1 bs ps ((x, d) :: log) ds
  rw [replay] at e
  rw [← e]
  simp only [List.append_assoc]
  rfl

theorem InStep.sample {b next} (h : InStep D scheduler start (.sample b next) v u) (d : Fin (b + 1)) :
    InStep D scheduler start (next d) { v with randomSamples := v.randomSamples ++ [d.val] }
      { u with randomSamples := u.randomSamples ++ [d.val] } := by
  refine ⟨fun bs ps log ds => ?_, D.sample _ _ _ h.2⟩
  have e := h.1 bs ps log (d.val :: ds)
  rw [replay, show Fin.ofNat (b + 1) d.val = d from Fin.ext (Nat.mod_eq_of_lt d.2)] at e
  rw [← e]
  simp only [List.append_assoc]
  rfl

theorem InStep.nextBatch {next} (h : InStep D scheduler start (.nextBatch next) v u) {b} (hb : scheduler v = .some b) (s : Shown I) :
    InStep D scheduler start (next (D.shown b s)) { v with batches := v.batches ++ [D.shown b s] } { u with batches := u.batches ++ [s] } := by
  refine ⟨fun bs ps log ds => ?_, D.batch _ _ _ _ h.2⟩
  have e := h.1 (s :: bs) ps log ds
  rw [replay, hb] at e
  refine Eq.trans ?_ e
  simp only [List.append_assoc]
  rfl

theorem InStep.askPart {i a next} (h : InStep D scheduler start (.askPart i a next) v u) (p : Option I.Part) :
    InStep D scheduler start (next (D.part a p)) { v with parts := v.parts ++ [(i, a, D.part a p)] }
      { u with parts := u.parts ++ [(i, D.ask a, p)] } := by
  refine ⟨fun bs ps log ds => ?_, D.asked _ _ _ _ _ h.2⟩
  have e := h.1 bs ((i, D.ask a, p) :: ps) log ds
  rw [replay] at e
  rw [← e]
  simp only [List.append_assoc]
  rfl

variable (D)

/-- The second world shows, through D, what the first does. -/
structure Shows (full : World PMF I) (cut : World PMF J) where
  state : full.State → cut.State
  start : full.start.map (fun s => (s.1, D.published s.2.1, state s.2.2)) = cut.start
  draw : ∀ b, full.draw b = cut.draw b
  query : ∀ σ x, (full.query σ x).map (fun s => (s.1, state s.2)) = cut.query (state σ) x
  batch : ∀ σ b, (full.batch σ (D.batchOf b)).map (fun s => (D.shown b s.1, state s.2)) = cut.batch (state σ) b
  part : ∀ σ i a, (full.part σ i (D.ask a)).map (fun s => (D.part a s.1, state s.2)) = cut.part (state σ) i a

/-- The run of the full game that a run of the cut game stands for. -/
def run {limits : Limits I.Mode} (r : Run J (limits.on D.mode)) : Run I limits where
  scheduler u := (r.scheduler (D.back r.scheduler r.adversary u)).map D.batchOf
  adversary c p := D.translate r.scheduler (r.adversary c (D.published p)) { commitment := c, published := D.published p }
  batchCount := r.batchCount
  fits u b hb := by
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.1 hb
    exact r.fits _ b' hb'
  bounded c p := D.translate_bounded _ _ _ _ _ _ (r.bounded _ _)
  few := r.few

variable {D} {full : World PMF I} {cut : World PMF J}

theorem Shows.steps (S : D.Shows full cut) (adversary : Adversary J) : ∀ n v u σ, InStep D scheduler start adversary v u →
    cut.steps scheduler adversary n v (S.state σ) =
      (full.steps (fun u => (scheduler (D.back scheduler start u)).map D.batchOf) (D.translate scheduler adversary v) n u σ).map
        (D.back scheduler start) := by
  induction adversary with
  | stop => exact fun _ _ _ _ h => (congrArg PMF.pure h.back.symm).trans (PMF.pure_map _ _).symm
  | query x next ih =>
    intro n v u σ h
    refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
    exact (bind_of_map' (S.query σ x) _).symm.trans (congrArg _ (funext fun s => ih _ _ _ _ _ (h.query _)))
  | sample b next ih =>
    intro n v u σ h
    refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
    exact congrArg₂ PMF.bind (S.draw b).symm (funext fun s => ih _ _ _ _ _ (h.sample _))
  | askPart i a next ih =>
    intro n v u σ h
    refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
    exact (bind_of_map' (S.part σ i a) _).symm.trans (congrArg _ (funext fun s => ih _ _ _ _ _ (h.askPart _)))
  | nextBatch next ih =>
    intro n v u σ h
    cases n with
    | zero =>
      rw [translate, World.steps, World.steps]
      exact (congrArg PMF.pure h.back.symm).trans (PMF.pure_map _ u).symm
    | succ n =>
      rw [translate, World.steps, World.steps, h.back]
      cases hb : scheduler v with
      | none => exact (congrArg PMF.pure h.back.symm).trans (PMF.pure_map _ _).symm
      | some b =>
        refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
        exact (bind_of_map' (S.batch σ b) _).symm.trans (congrArg _ (funext fun s => ih _ _ _ _ _ (h.nextBatch hb _)))

theorem Shows.experiment (S : D.Shows full cut) {limits : Limits I.Mode} (r : Run J (limits.on D.mode)) :
    cut.experiment r.scheduler r.adversary r.batchCount =
      (full.experiment (D.run r).scheduler (D.run r).adversary r.batchCount).map (D.back r.scheduler r.adversary) := by
  refine Eq.trans ?_ (PMF.map_bind _ _ _).symm
  exact (bind_of_map' S.start _).symm.trans (congrArg _ (funext fun s => S.steps _ _ _ _ _ ⟨fun _ _ _ _ => rfl, D.first _ _⟩))

end Dress
end VerifiableInference
