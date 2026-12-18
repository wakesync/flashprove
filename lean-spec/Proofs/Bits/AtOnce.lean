-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bits.Asking

/-! Zero knowledge carries over to the service with bits. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Bits
open Statements Proofs.Late Proofs.Wrapper
open FlashProve (Posting.Tree)
open FlashProve.Compiler (Ride.assoc)
open FlashProve.Compiler.Later (part_some part_none)
variable {I : Interface} {A : Type}

section
variable [Inhabited I.Package] (Taken : I.Mode → ClientRequest → Prop) (sched : ServiceView I.withBits → Option (Batch I.Mode))

def onceTree : Adversary I.withBits → ℕ → ServiceView I.withBits → ℕ → Posting.Tree (srcI I.withBits) (ServiceView I.withBits)
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x k, n, v, t => .query x fun d => onceTree (k d) n { v with trace := v.trace ++ [(x, d)] } t
  | .sample b k, n, v, t => .sample b fun d => onceTree (k d) n { v with randomSamples := v.randomSamples ++ [d.val] } t
  | .ask b a k, n, v, t => .askPart b a fun p => onceTree (k p) n { v with asks := v.asks ++ [(b, a, p)] } t
  | .nextBatch k, n + 1, v, t => (sched v).elim (.stop v) fun b => .nextBatch v (srcB b) fun y => slots (J := srcI I.withBits) id id t (wants Taken b) fun got =>
      let s : Shown I.withBits := (b.mode, y.2.1, b.corrupted.zipIdx.map fun m => (m.1, y.2.2[m.2]?.elim default (·.2.1), got.getD m.2 none))
      onceTree (k s) n { v with batches := v.batches ++ [s] } (t + 1)

variable {sched} {admits : I.Mode → List ClientRequest → Prop} (fits : ∀ v, ∀ b ∈ sched v, admits b.mode (b.members.map (·.1)))

include fits in
theorem once_ok {most} (short : ∀ b : Batch I.Mode, admits b.mode (b.members.map (·.1)) → b.members.length ≤ most) (D : Adversary I.withBits) : ∀ n v t q p, D.Bounded q p t →
    Ok (fun b => admits b.mode ((b.members.map (·.1)).map pageRequest)) (·.trace) (onceTree Taken sched D n v t) v.trace q (p + n * most) t := by
  induction D with
  | stop => intros; rfl
  | query x next ih => exact fun n v t q p b => ⟨b.1, fun d => ih d _ _ _ _ _ (b.2 d)⟩
  | sample x next ih => exact fun n v t q p b d => ih d _ _ _ _ _ (b d)
  | ask i what next ih =>
    intro n v t q p b
    have := b.1
    exact ⟨by omega, b.2.1, fun d => (ih _ _ { v with asks := _ } _ _ _ (b.2.2 _)).mono (by omega)⟩
  | nextBatch next ih =>
    rintro (_ | n) v t q p b
    · rfl
    rw [onceTree, Nat.succ_mul, ← add_assoc]
    cases e : sched v with
    | none => rfl
    | some x =>
      have ad := fits _ _ e
      refine ⟨rfl, (congrArg (admits x.mode) (srcB_requests x)).mpr ad, fun y => (slots_ok (p := p + n * most) (Nat.lt_succ_self _) _ _ fun got => ?_).mono
        (Nat.add_le_add_left ((wants_le ..).trans (by simpa using short _ ad)) _)⟩
      exact ih _ n { v with batches := _ } _ _ _ (b _)

theorem once_real (Z : Service I) (what listed) (D : Adversary I.withBits) : ∀ n v (σ : Z.State) (kept : List (List Bytes)),
    ((Z.withBits Taken what listed).world.steps sched D n v (σ, kept)).toSrc =
      (onceTree Taken sched D n v kept.length).out (unseated Z what listed).world n (σ, kept.map fun l (s : ℕ) => l[s]?) := by
  induction D with
  | stop => intros; rfl
  | query x next ih => exact fun n v σ l => congrArg (VerifiableInference.RandomizedOracleAlgorithm.query x) (funext fun d => ih d ..)
  | sample x next ih => exact fun n v σ l => congrArg (VerifiableInference.RandomizedOracleAlgorithm.sample x) (funext fun d => ih d ..)
  | ask i a next ih =>
    intro n v σ l
    have : (l.map fun l (s : ℕ) => l[s]?)[i]?.bind (· a) = l[i]?.bind (·[a]?) := by rw [List.getElem?_map]; cases l[i]? <;> rfl
    refine (ih ..).trans ?_
    rw [← this]; rfl
  | nextBatch next ih =>
    rintro (_ | n) v σ l
    · rfl
    rw [onceTree, World.steps]
    obtain _ | b := sched v; · rfl
    refine (congrArg _ ((bind_assoc ..).trans (bind_assoc ..))).trans ((RandomizedAlgorithm.toSrc_bind ..).trans (Eq.trans ?_ ((Ride.assoc ..).trans (Ride.assoc ..)).symm))
    refine congr (congrArg (fun z => (Z.batch σ b.mode z).toSrc.bind) (srcB_requests b).symm) (funext fun y => ?_)
    refine (congrArg _ (bind_assoc ..)).trans ((RandomizedAlgorithm.toSrc_bind ..).trans (Eq.trans ?_ (Ride.assoc ..).symm))
    refine congr (congrArg (fun z => (Z.ask y.2.2 z what).toSrc.bind) (List.length_map ..).symm) (funext fun a => ?_)
    have step := fun s => ih s n { v with batches := v.batches ++ [s] } a.2 (l ++ [a.1.elim [] listed])
    rw [List.length_append, List.map_append, List.map_singleton, ← opened_eq] at step
    refine (step _).trans (Eq.symm (Eq.trans (slots_real (T := unseated Z what listed) (u := ((a.1.elim [] listed)[·]?)) (fun i => ?_) _ _) ?_))
    · refine congrArg (fun z => VerifiableInference.RandomizedOracleAlgorithm.done (z, _)) ?_
      dsimp only; rw [← List.length_map (fun l (s : ℕ) => l[s]?), List.getElem?_concat_length]; exact congrFun (opened_eq ..) i
    have : (b.corrupted.zipIdx.map fun m => (m.1, (((srcB b).members.zipIdx.filter (·.1.2)).map fun m => (m.1.1, y.2.1 m.2, (none : Option Bytes)))[m.2]?.elim default (·.2.1),
        ((wants Taken b).map (·.bind ((a.1.elim [] listed)[·]?))).getD m.2 none)) = (marks b).map fun m => (m.1.1, y.2.1 m.2, handed Taken b (a.1.elim [] listed) m.2) := by
      rw [wants_handed Taken rfl rfl, corrupted_marks, show (srcB b).members.zipIdx.filter (·.1.2) = (marks b).map (Prod.map (Prod.map srcRequest id) id) by
        simp [srcB, marks, List.zipIdx_map, List.filter_map, Function.comp_def, Prod.map_def]]
      refine List.ext_getElem (by simp) fun j u w => ?_
      rw [List.length_map] at w; simp [w]
    refine congrArg (fun z => (onceTree Taken sched (next (b.mode, y.1, z)) n { v with batches := v.batches ++ [(b.mode, y.1, z)] } _).out _ _ _) (Eq.trans ?_ (this.trans ?_))
    · rfl
    · rfl

variable (U : VerifiableInference.ServiceSimulator (srcI I.withBits) (A × (ℕ → Option (Option ℕ))) (Option ℕ)) (pos : A → List ℕ)

@[reducible] def onceSim : ServiceSimulator I.withBits (A × List (Option ℕ)) (Option ℕ) where
  State := ℕ × U.State
  start count := (U.start count).map fun x => (x.1, x.2.1, 0, x.2.2)
  query σ y := (U.query σ.2 y).map fun x => (x.1, σ.1, x.2)
  batch σ mode requests told := (U.batch σ.2 mode (requests.map srcRequest) (told.1, fun _ => none)).bind fun x =>
    (reveal (J := srcI I.withBits) id (U.part · σ.1) (wanted Taken mode requests (pos told.1) told.2) x.2.2).map fun y => (x.1, fun j => ((x.2.1 j).1, y.1.getD j none), σ.1 + 1, y.2)
  ask σ k a told := (U.part σ.2 k a told).map fun x => (x.1, σ.1, x.2)

variable {U pos}
include fits in
theorem once_ideal {leak : Batch I.Mode → PMF (A × List ℕ)} (places : Places leak admits pos) (c) (D : Adversary I.withBits) : ∀ n v (σ : U.State) (kept : List (ℕ → Option ℕ)),
    ((onceSim Taken U pos).perAsk.world (leakBySlot Taken leak) c).steps sched D n v ((kept.length, σ), kept) =
      (onceTree Taken sched D n v kept.length).out (U.perAsk.world (fun b => (leak (pageBatch b)).map fun t => ((t.1, fun _ => none), fun s => t.2[s]?)) c) n (σ, kept) := by
  induction D with
  | stop => intros; rfl
  | query x next ih =>
    intro n v σ kept
    refine ((PMF.bind_map ..).trans (PMF.bind_map ..)).trans (Eq.trans ?_ (PMF.bind_map ..).symm)
    exact congrArg (PMF.bind _) (funext fun _ => ih ..)
  | sample x next ih => exact fun n v σ kept => congrArg (PMF.bind _) (funext fun _ => ih ..)
  | ask i a next ih =>
    intro n v σ kept
    rw [onceTree, World.steps, FlashProve.Posting.Tree.out]
    cases e : kept[i]?
    · erw [part_none e]
      conv_lhs => enter [1]; simp only [ServiceSimulator.world, e]
      exact (PMF.pure_bind ..).trans (Eq.symm ((PMF.pure_bind ..).trans (ih ..).symm))
    · erw [part_some e]
      conv_lhs => enter [1]; simp only [ServiceSimulator.world, e]
      refine ((PMF.bind_map ..).trans (PMF.bind_map ..)).trans (Eq.trans ?_ (PMF.bind_map ..).symm)
      exact congrArg (PMF.bind _) (funext fun _ => ih ..)
  | nextBatch next ih =>
    rintro (_ | n) v σ kept
    · rfl
    rw [onceTree, World.steps]
    cases u : sched v with
    | none => rfl
    | some b =>
      refine ((PMF.bind_bind ..).trans (PMF.bind_map ..)).trans (Eq.trans ?_ ((PMF.bind_bind ..).trans (PMF.bind_map ..)).symm)
      rw [page_srcB]
      refine bind_congr_support fun t m => ?_
      refine ((PMF.bind_bind ..).trans (PMF.bind_bind ..)).trans (Eq.trans ?_ (PMF.bind_bind ..).symm)
      refine congr (congrArg (fun z => (U.batch σ b.mode z _).bind) (srcB_corrupted b).symm) (funext fun y => (PMF.bind_map ..).trans (Eq.trans ?_ (PMF.pure_bind ..).symm))
      dsimp only
      rw [(places b (fits _ _ u)).2 t m, ← wanted_fst Taken b t.2]
      refine Eq.symm ((slots_ideal (X := U.perAsk) (part := (U.part · kept.length)) (List.getElem?_concat_length ..) _ _ _ fun i d w s => congrArg (U.part s _ i) (wanted_bits Taken w)).trans
        (congrArg (PMF.bind _) (funext fun z => Eq.symm ((PMF.pure_bind ..).trans ?_))))
      have step := fun s => ih s n { v with batches := v.batches ++ [s] } z.2 (kept ++ [fun s => t.2[s]?])
      rw [List.length_append] at step
      refine (step _).trans ?_
      have : (b.corrupted.zipIdx.map fun m => (m.1, (y.2.1 m.2).1, z.1.getD m.2 none)) =
          b.corrupted.zipIdx.map fun m => (m.1, (((srcB b).corrupted.zipIdx.map fun m => (m.1, y.2.1 m.2))[m.2]?.elim default (·.2.1)), z.1.getD m.2 none) :=
        List.map_congr_left fun m w => by have := List.snd_lt_of_mem_zipIdx w; simp [srcB_corrupted, List.getElem?_zipIdx, List.getElem?_eq_getElem (show m.2 < b.corrupted.length from this)]
      exact congrArg (fun z => (onceTree Taken sched (next (b.mode, y.1, z)) n { v with batches := v.batches ++ [(b.mode, y.1, z)] } _).out _ _ _) this
end

theorem hides (package : I.Package) {S : ServiceSimulator I A (List ℕ)} {what listed} (h : PageSlots S what listed) (Taken : I.Mode → ClientRequest → Prop) (pos : A → List ℕ) :
    ∃ S' : ServiceSimulator I.withBits (A × List (Option ℕ)) (Option ℕ), ∀ {Z leak} {limits : Limits I.Mode} {ε}, ZeroKnowledgeBy S Z leak limits ε →
      Places leak limits.admits pos → limits.batches ≤ limits.asks → ∀ asks,
      ZeroKnowledgeBy S'.perAsk (Z.withBits Taken what listed) (leakBySlot Taken leak) { limits with asks } (ε + price limits.queries limits.batches) := by
  letI : Inhabited I.Package := ⟨package⟩
  obtain ⟨k⟩ := h
  let U := (VerifiableInference.ServiceSimulator.Opens.core (fun _ => none) k.opens (2 ^ 24)).extend (FlashProve.Compiler.Star.same _).remembering
  refine ⟨onceSim Taken U pos, fun {Z leak limits ε} zk places room asks run => ?_⟩
  have z : VerifiableInference.ZeroKnowledgeBy (I := srcI I.withBits) U.perAsk (unseated Z what listed) (fun b => (leak (pageBatch b)).map fun t => ((t.1, fun _ => none), fun s => t.2[s]?))
      { srcLimits limits with parts := asks + run.batchCount * 2 ^ 32 } (ε + price limits.queries limits.batches) := k.hides (fun _ _ _ => trivial) room (src_hides zk) _
  let root c p := onceTree Taken run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p } 0
  have close := trees z (·.trace) root (fun c p => once_ok Taken (admits := limits.admits) run.fits (fun b a => (places b a).1) _ _ { commitment := c, published := p } _ _ _ (run.bounded c p)) run.few
  have r : ((Z.withBits Taken what listed).world.experiment run.scheduler run.adversary run.batchCount).toSrc = play (unseated Z what listed).world root run.batchCount := by
    refine (congrArg _ (bind_assoc ..)).trans ((RandomizedAlgorithm.toSrc_bind ..).trans (Eq.trans ?_ (Ride.assoc ..).symm))
    exact congrArg (VerifiableInference.RandomizedOracleAlgorithm.bind _) (funext fun y => once_real Taken Z what listed _ _ _ _ [])
  have i : ((onceSim Taken U pos).perAsk.world (leakBySlot Taken leak) run.batchCount).experiment run.scheduler run.adversary run.batchCount =
      play (VerifiableInference.ServiceSimulator.world (I := srcI I.withBits) U.perAsk (fun b => (leak (pageBatch b)).map fun t => ((t.1, fun _ => none), fun s => t.2[s]?)) run.batchCount) root run.batchCount := by
    refine ((PMF.bind_map ..).trans (PMF.bind_map ..)).trans (Eq.trans ?_ (PMF.bind_map ..).symm)
    exact congrArg (PMF.bind _) (funext fun y => once_ideal Taken (admits := limits.admits) run.fits places _ _ _ _ _ [])
  rw [← r, ← i, funext (prob_toSrc _)] at close
  exact ⟨close.1, never_iff.2 close.2⟩

end Proofs.Bits
