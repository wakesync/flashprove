-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Statements.Watching
import Proofs.Wrapper.Congruence

/-! A verifier that is given one proof at a time, as an adversary of a service that bit checks some batches at once. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Steps
open Statements Proofs.Wrapper
variable {I : Interface} {Key X W Proof : Type}

theorem run_steps {State : Type} (h : Hash) (prove : State → X → W → RandomizedAlgorithm (Proof × State)) (Z : InstanceView Key X Proof → Option (X × W))
    (V : InstanceVerifier X Proof) : ∀ k v s,
    (V.steps (m := RandomizedAlgorithm) (.sample · .done) (fun s q => .query q fun a => .done (a, s)) prove Z k v s).run h =
      V.steps (fun _ => PMF.uniformOfFintype _) (fun s q => PMF.pure (h q, s)) (fun s x u => (prove s x u).run h) Z k v s := by
  induction V with
  | stop => intro k v s; simp only [InstanceVerifier.steps]; rfl
  | query q next ih => intro k v s; simp only [InstanceVerifier.steps, RandomizedAlgorithm.run_bind, ih]; rfl
  | sample b next ih => intro k v s; simp only [InstanceVerifier.steps, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run, PMF.bind_pure, ih]; rfl
  | requestProof next ih =>
    rintro (_ | k) v s <;> simp only [InstanceVerifier.steps]
    · rfl
    rcases Z v with _ | ⟨x, u⟩
    · rfl
    simp only [RandomizedAlgorithm.run_bind, ih]; rfl

variable (key : Commitment → I.Published → Key) (asked : Shown I → X) (proof : Shown I → Option I.Answer → Proof) (bitChecked : X → Bool) [Inhabited I.Ask]

/-- The arguments count the batches so far and those left. -/
def asAdversary : InstanceVerifier X Proof → ℕ → ℕ → Adversary I
  | .stop, _, _ => .stop
  | .query q next, j, k => .query q fun a => asAdversary (next a) j k
  | .sample b next, j, k => .sample b fun a => asAdversary (next a) j k
  | .requestProof _, _, 0 => .stop
  | .requestProof next, j, k + 1 => .nextBatch fun s =>
    if bitChecked (asked s) then .ask j default fun e => asAdversary (next (asked s) (proof s e)) (j + 1) k
    else asAdversary (next (asked s) (proof s none)) (j + 1) k

theorem bound_asAdversary (V : InstanceVerifier X Proof) : ∀ n j k, V.QueryBound n → (asAdversary asked proof bitChecked V j k).Bounded n k j := by
  induction V with
  | stop => intros; trivial
  | query q next ih => exact fun _ _ _ b => ⟨b.1, fun a => ih a _ _ _ (b.2 a)⟩
  | sample q next ih => exact fun _ _ _ b a => ih a _ _ _ (b a)
  | requestProof next ih =>
    rintro n j (_ | k) b
    · trivial
    intro s; dsimp only
    split
    · exact ⟨k.succ_pos, j.lt_succ_self, fun e => ih _ _ _ _ _ (b ..)⟩
    · exact bounded_mono _ le_rfl k.le_succ (ih _ _ _ _ _ (b ..))

def seenView (v : ServiceView I) : InstanceView Key X Proof :=
  ⟨key v.commitment v.published, v.batches.zipIdx.map fun s => (asked s.1, proof s.1 ((v.asks.lookup s.2).bind (·.2))), v.trace, v.randomSamples⟩

variable (batchOf : X → Batch I.Mode) (Z : InstanceView Key X Proof → Option (X × W))

def scheduler (v : ServiceView I) : Option (Batch I.Mode) := (Z (seenView key asked proof v)).map fun x => batchOf x.1

/-- A batch with its bit check, if there is one. -/
def turn (U : World PMF I) (s : U.State) (B : Batch I.Mode) (j : ℕ) : PMF (Shown I × Option I.Answer × U.State) :=
  (U.batch s B).bind fun a => if bitChecked (asked a.1) then (U.ask a.2 j default).map fun e => (a.1, e.1, e.2) else PMF.pure (a.1, none, a.2)

theorem lookup_none {β : Type} {l : List (ℕ × β)} {j} (lt : ∀ a ∈ l, a.1 < j) : l.lookup j = none :=
  List.lookup_eq_none_iff.2 fun a m => by simpa using (lt a m).ne'

theorem seenView_plain (v : ServiceView I) (lt : ∀ a ∈ v.asks, a.1 < v.batches.length) (s) :
    seenView key asked proof { v with batches := v.batches ++ [s] } =
      { seenView key asked proof v with proofs := (seenView key asked proof v).proofs ++ [(asked s, proof s none)] } := by
  simp [seenView, List.zipIdx_append, lookup_none lt]

theorem seenView_bitCheck (v : ServiceView I) (lt : ∀ a ∈ v.asks, a.1 < v.batches.length) (s a e) :
    seenView key asked proof { v with batches := v.batches ++ [s], asks := v.asks ++ [(v.batches.length, a, e)] } =
      { seenView key asked proof v with proofs := (seenView key asked proof v).proofs ++ [(asked s, proof s e)] } := by
  simp only [seenView, List.zipIdx_append, List.map_append, List.lookup_append, InstanceView.mk.injEq, true_and, and_true]
  congr 1
  · refine List.map_congr_left fun a m => ?_
    have : a.2 ≠ v.batches.length := by simpa using (List.snd_lt_of_mem_zipIdx m).ne
    simp [List.lookup, beq_false_of_ne this]
  · simp [lookup_none lt]

theorem steps_world {State : Type} (U : World PMF I) {answer : State → BitString → PMF (Digest × State)} {prove : State → X → W → PMF (Proof × State)}
    (Near : ℕ → U.State → State → Prop) (draw : U.draw = fun _ => PMF.uniformOfFintype _)
    (query : ∀ j s t q, Near j s t → Lift (fun a b => a.1 = b.1 ∧ Near j a.2 b.2) (U.query s q) (answer t q))
    (batch : ∀ j s t v x u, Z v = some (x, u) → Near j s t →
      Lift (fun a b => asked a.1 = x ∧ proof a.1 (if bitChecked x then a.2.1 else none) = b.1 ∧ Near (j + 1) a.2.2 b.2) (turn asked bitChecked U s (batchOf x) j) (prove t x u))
    (V : InstanceVerifier X Proof) : ∀ k (v : ServiceView I) s t, (∀ a ∈ v.asks, a.1 < v.batches.length) → Near v.batches.length s t →
      (U.steps (scheduler key asked proof batchOf Z) (asAdversary asked proof bitChecked V v.batches.length k) k v s).map (seenView key asked proof) =
      V.steps (fun _ => PMF.uniformOfFintype _) answer prove Z k (seenView key asked proof v) t := by
  induction V with
  | stop => intro k v s t _ _; simp only [asAdversary, World.steps, InstanceVerifier.steps]; exact PMF.pure_map ..
  | query q next ih =>
    intro k v s t lt near; simp only [asAdversary, World.steps, InstanceVerifier.steps, bind_is, PMF.map_bind]
    refine query _ s t q near _ _ _ ?_
    rintro ⟨a, s⟩ ⟨_, t⟩ ⟨⟨⟩, near⟩
    exact ih _ _ { v with trace := v.trace ++ [(q, a)] } _ _ lt near
  | sample b next ih =>
    intro k v s t lt near; simp only [asAdversary, World.steps, InstanceVerifier.steps, bind_is, PMF.map_bind, draw]
    exact congrArg _ (funext fun a => ih _ _ { v with randomSamples := v.randomSamples ++ [a.val] } _ _ lt near)
  | requestProof next ih =>
    rintro (_ | k) v s t lt near <;> simp only [asAdversary, World.steps, InstanceVerifier.steps]
    · exact PMF.pure_map ..
    rw [scheduler]
    rcases e : Z (seenView key asked proof v) with _ | ⟨x, u⟩
    · exact PMF.pure_map ..
    simp only [Option.map_some, bind_is, PMF.map_bind]
    refine .trans ?_ (batch _ s t _ x u e near _ (fun a =>
      (U.steps (scheduler key asked proof batchOf Z) (asAdversary asked proof bitChecked
        (next (asked a.1) (proof a.1 (if bitChecked (asked a.1) then a.2.1 else none))) (v.batches.length + 1) k) k
        { v with batches := v.batches ++ [a.1], asks := if bitChecked (asked a.1) then v.asks ++ [(v.batches.length, default, a.2.1)] else v.asks }
        a.2.2).map (seenView key asked proof)) _ ?_)
    · rw [turn, PMF.bind_bind]
      refine congrArg _ (funext fun a => ?_)
      by_cases c : bitChecked (asked a.1) <;> simp only [c, if_true, if_false, Bool.false_eq_true]
      · simp only [World.steps, bind_is, PMF.map_bind, PMF.bind_map, Function.comp_def, c, if_true]
      · simp only [PMF.pure_bind, c, if_false, Bool.false_eq_true]
    clear e near
    rintro ⟨a, e, s⟩ ⟨π, t⟩ ⟨rfl, rfl, near⟩
    have len : (v.batches ++ [a]).length = v.batches.length + 1 := by simp
    by_cases c : bitChecked (asked a) <;> simp only [c, if_true, if_false, Bool.false_eq_true]
    · rw [← seenView_bitCheck key asked proof v lt _ default, ← len]
      refine ih _ _ k { v with batches := v.batches ++ [a], asks := v.asks ++ [(v.batches.length, default, e)] } s t (fun y m => ?_) (len ▸ near)
      obtain m | m := List.mem_append.1 m
      · exact len ▸ (lt y m).trans (Nat.lt_succ_self _)
      · rw [List.mem_singleton.1 m]; exact len ▸ Nat.lt_succ_self _
    · rw [← seenView_plain key asked proof v lt, ← len]
      exact ih _ _ k { v with batches := v.batches ++ [a] } s t (fun y m => len ▸ (lt y m).trans (Nat.lt_succ_self _)) (len ▸ near)

end Proofs.Steps
