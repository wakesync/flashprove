-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunLoop.lean: a watcher and an environment as a run of a service, where a number is drawn ahead of each request. After KL/KeyedHides. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.KeyedHides
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.AsRun.Proof
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (AdvVerifier)
open CommitAndProve.Preprocessing (Argument Simulator idealLoop)
open Keyed.Proof.Hides (Coupled served)
/-- As Hides.Reads, with a draw. -/
structure Reads (I : Interface) (X Pf : Type) where
  bound : X → ℕ
  batch : X → ℕ → VerifiableInference.Batch I.Mode
  ask : X → ℕ → Option I.Ask
  proof : List (X × Pf) → Shown I → Option I.Part → Pf
section
variable {I : Interface} {IVK X Pf : Type} (D : Reads I X Pf) (Z : CommitAndProve.View 256 IVK X Pf → Option X)
def adversary : AdvVerifier 256 X Pf → CommitAndProve.View 256 IVK X Pf → Adversary I
  | .halt, _ => .stop
  | .query q k, v => .query q fun r => adversary (k r) { v with trace := v.trace ++ [(q, r)] }
  | .sample m k, v => .sample m fun r => adversary (k r) { v with coins := v.coins ++ [r.val] }
  | .request k, v => match Z v with
    | none => .stop
    | some x => .sample (D.bound x) fun r => .nextBatch fun shown => match D.ask x r with
      | none => adversary (k x (D.proof v.sessions shown none)) (served v x (D.proof v.sessions shown none))
      | some a => .askPart v.sessions.length a fun p => adversary (k x (D.proof v.sessions shown p)) (served v x (D.proof v.sessions shown p))
def replay : AdvVerifier 256 X Pf → CommitAndProve.View 256 IVK X Pf → List (Shown I) → List (ℕ × I.Ask × Option I.Part) → QueryLog → List ℕ → CommitAndProve.View 256 IVK X Pf
  | .halt, v, _, _, _, _ => v
  | .query _ _, v, _, _, [], _ => v
  | .query q k, v, b, p, e :: l, c => replay (k e.2) { v with trace := v.trace ++ [(q, e.2)] } b p l c
  | .sample _ _, v, _, _, _, [] => v
  | .sample _ k, v, b, p, l, r :: c => replay (k (Fin.ofNat _ r)) { v with coins := v.coins ++ [r] } b p l c
  | .request _, v, [], _, _, _ => v
  | .request _, v, _ :: _, _, _, [] => v
  | .request k, v, shown :: b, p, l, r :: c => match Z v with
    | none => v
    | some x => match D.ask x r, p with
      | none, p => replay (k x (D.proof v.sessions shown none)) (served v x (D.proof v.sessions shown none)) b p l c
      | some _, [] => v
      | some _, e :: p => replay (k x (D.proof v.sessions shown e.2.2)) (served v x (D.proof v.sessions shown e.2.2)) b p l c
theorem bounded {turns : ℕ} (few : ∀ v x, Z v = some x → v.sessions.length < turns) (V : AdvVerifier 256 X Pf) :
    ∀ (v : CommitAndProve.View 256 IVK X Pf) t q p, V.QueryBound t → t ≤ q → turns ≤ p + v.sessions.length → (adversary D Z V v).Bounded q p v.sessions.length := by
  induction V with
  | halt => intros; trivial
  | query x k ih =>
    intro v t q p b le le'
    cases t with
    | zero => exact b.elim
    | succ t => exact ⟨by omega, fun r => ih r { v with trace := v.trace ++ [(x, r)] } t _ _ (b r) (by omega) le'⟩
  | sample m k ih => exact fun v t q p b le le' r => ih r { v with coins := v.coins ++ [r.val] } t q p (b r) le le'
  | request k ih =>
    intro v t q p b le le'
    have next : ∀ x π p, turns ≤ p + (v.sessions.length + 1) → (adversary D Z (k x π) (served v x π)).Bounded q p (v.sessions.length + 1) := fun x π p le' => by
      have := ih x π (served v x π) t q p (by cases t <;> exact b x π) le (by simpa using le')
      simpa using this
    rw [adversary]
    cases chosen : Z v with
    | none => trivial
    | some x =>
      have := few v x chosen
      intro r shown
      cases D.ask x r with
      | none => exact next _ _ _ (by omega)
      | some a => exact ⟨by omega, by omega, fun _ => next _ _ _ (by omega)⟩
/-- One request in a world: the draw, the batch, and the part if one is asked. -/
def turn (W : World PMF I) (number : ℕ) (x : X) (w : W.State) : PMF ((Shown I × Option I.Part × ℕ) × W.State) :=
  (PMF.uniformOfFintype (Fin (D.bound x + 1))).bind fun r => (W.batch w (D.batch x r)).bind fun made => match D.ask x r with
    | none => PMF.pure ((made.1, none, r), made.2)
    | some a => (W.part made.2 number a).map fun p => ((made.1, p.1, r), p.2)
/-- The batch at the last draw. -/
def Reads.next (x : X) (coins : List ℕ) : VerifiableInference.Batch I.Mode := D.batch x (min (coins.getLastD 0) (D.bound x))
end
variable {I : Interface} {Key Model Safeguards Request Told : Type} {A : Argument 256 Key Model Safeguards Request} (D : Reads I (Key × Request) A.Proof) (Z : A.Environment)
/-- **The argument's loop is an image of the service's steps**, if each move is coupled. -/
theorem loop_eq (W : World PMF I) (S : Simulator A Told) (shown : Key × Request → Told) (Rel : List ((Key × Request) × A.Proof) → W.State → S.State → Prop) {turns : ℕ}
    (few : ∀ v x, Z v = some x → v.sessions.length < turns) (draw : ∀ m, W.draw m = PMF.uniformOfFintype _)
    (query : ∀ ss w s q, Rel ss w s → Coupled (W.query w q) (S.answer s q) fun a b => a.1 = b.1 ∧ Rel ss a.2 b.2)
    (prove : ∀ v w s x, Z v = some x → Rel v.sessions w s → Coupled (turn D W v.sessions.length x w) (S.prove s x (shown x))
      fun a b => b.1 = D.proof v.sessions a.1.1 ((D.ask x a.1.2.2).bind fun _ => a.1.2.1) ∧ Rel (v.sessions ++ [(x, b.1)]) a.2 b.2)
    (F : ServiceView I → A.View) (V : AdvVerifier 256 (Key × Request) A.Proof) : ∀ (v : A.View) (u : ServiceView I) n w s, v.sessions.length + n = turns → Rel v.sessions w s →
      (∀ b p l c, F ⟨u.commitment, u.published, u.batches ++ b, u.parts ++ p, u.queryLog ++ l, u.randomSamples ++ c⟩ = replay D Z V v b p l c) →
      (W.steps (fun u => (Z (F u)).map (D.next · u.randomSamples)) (adversary D Z V v) n u w).map F = idealLoop A S shown Z V v s := by
  induction V with
  | halt =>
    intro v u n w s _ _ back
    have : F u = v := by simpa [replay] using back [] [] [] []
    exact (PMF.pure_map ..).trans (by rw [this]; rfl)
  | query q k ih =>
    intro v u n w s count rel back
    refine (PMF.map_bind ..).trans (query _ w s q rel _ _ _ ?_)
    rintro ⟨r, w⟩ ⟨_, s⟩ ⟨rfl, rel⟩
    refine ih r { v with trace := v.trace ++ [(q, r)] } { u with queryLog := u.queryLog ++ [(q, r)] } n w s count rel fun b p l c => ?_
    simpa [replay] using back b p ((q, r) :: l) c
  | sample m k ih =>
    intro v u n w s count rel back
    refine (PMF.map_bind ..).trans ?_
    rw [draw]
    refine congrArg _ (funext fun r => ?_)
    refine ih r { v with coins := v.coins ++ [r.val] } { u with randomSamples := u.randomSamples ++ [r.val] } n w s count rel fun b p l c => ?_
    simpa [replay] using back b p l (r.val :: c)
  | request k ih =>
    intro v u n w s count rel back
    cases chosen : Z v with
    | none =>
      have now : F u = v := by simpa [replay] using back [] [] [] []
      simp only [adversary, idealLoop, chosen]
      exact (PMF.pure_map ..).trans (by rw [now])
    | some x =>
      have lt := few v x chosen
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have now r : F { u with randomSamples := u.randomSamples ++ [r] } = v := by simpa [replay] using back [] [] [] [r]
      have at' (r : Fin (D.bound x + 1)) : D.next x (u.randomSamples ++ [r.val]) = D.batch x r := by simp [Reads.next, Nat.lt_succ_iff.1 r.2]
      have step := prove v w s x chosen rel A.View (fun a => (W.steps (fun u => (Z (F u)).map (D.next · u.randomSamples))
        (let π := D.proof v.sessions a.1.1 ((D.ask x a.1.2.2).bind fun _ => a.1.2.1); adversary D Z (k x π) (served v x π)) n
          { u with batches := u.batches ++ [a.1.1], parts := u.parts ++ (D.ask x a.1.2.2).elim [] fun q => [(v.sessions.length, q, a.1.2.1)], randomSamples := u.randomSamples ++ [a.1.2.2] } a.2).map F)
        (fun out => idealLoop A S shown Z (k x out.1) (served v x out.1) out.2) (by
          rintro ⟨⟨sh, part, r⟩, w⟩ ⟨_, s⟩ ⟨rfl, rel⟩
          refine ih _ _ _ _ n w s (by simp; omega) rel fun b p l c => ?_
          cases asked : D.ask x r with
          | none => simpa [replay, chosen, asked] using back (sh :: b) p l (r :: c)
          | some a => simpa [replay, chosen, asked] using back (sh :: b) ((v.sessions.length, a, part) :: p) l (r :: c))
      simp only [adversary, idealLoop, World.steps, chosen, draw, bind, now, Option.map_some, at']
      refine Eq.trans ?_ step
      simp only [turn, PMF.bind_bind, PMF.map_bind]
      refine congrArg _ (funext fun r => congrArg _ (funext fun made => ?_))
      cases asked : D.ask x r with
      | none => simp only [asked, PMF.pure_bind, Option.elim_none, List.append_nil, Option.bind_none]
      | some a => simp only [asked, World.steps, bind, PMF.bind_map, PMF.map_bind, Function.comp_def, Option.elim_some, Option.bind_some]
end KL.Keyed.AsRun.Proof
