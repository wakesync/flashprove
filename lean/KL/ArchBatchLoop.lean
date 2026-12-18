-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchLoop.lean: a watcher and an environment as a run of a service, where each turn asks a list of parts. After KL/KeyedHides. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Copyright (c) 2026 Quang Dao; Apache-2.0) for a part. -/
import KL.KeyedHides
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches.Loop
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (AdvVerifier)
open CommitAndProve.Preprocessing (Argument Simulator idealLoop)
open Keyed.Proof.Hides (Coupled served)
/-- As Hides.Reads, with any number of asks. -/
structure Reads (I : Interface) (X Pf : Type) where
  batch : X → VerifiableInference.Batch I.Mode
  asks : X → List I.Ask
  proof : List (X × Pf) → X → Shown I → List (Option I.Part) → Pf
section
variable {I : Interface} {IVK X Pf : Type} (D : Reads I X Pf) (Z : CommitAndProve.View 256 IVK X Pf → Option X)
def askAll (number : ℕ) : List I.Ask → (List (Option I.Part) → Adversary I) → Adversary I
  | [], k => k []
  | a :: rest, k => .askPart number a fun p => askAll number rest fun ps => k (p :: ps)
def adversary : AdvVerifier 256 X Pf → CommitAndProve.View 256 IVK X Pf → Adversary I
  | .halt, _ => .stop
  | .query q k, v => .query q fun r => adversary (k r) { v with trace := v.trace ++ [(q, r)] }
  | .sample m k, v => .sample m fun r => adversary (k r) { v with coins := v.coins ++ [r.val] }
  | .request k, v => match Z v with
    | none => .stop
    | some x => .nextBatch fun shown => askAll v.sessions.length (D.asks x) fun ps => adversary (k x (D.proof v.sessions x shown ps)) (served v x (D.proof v.sessions x shown ps))
def replay : AdvVerifier 256 X Pf → CommitAndProve.View 256 IVK X Pf → List (Shown I) → List (ℕ × I.Ask × Option I.Part) → QueryLog → List ℕ → CommitAndProve.View 256 IVK X Pf
  | .halt, v, _, _, _, _ => v
  | .query _ _, v, _, _, [], _ => v
  | .query q k, v, b, p, e :: l, c => replay (k e.2) { v with trace := v.trace ++ [(q, e.2)] } b p l c
  | .sample _ _, v, _, _, _, [] => v
  | .sample _ k, v, b, p, l, r :: c => replay (k (Fin.ofNat _ r)) { v with coins := v.coins ++ [r] } b p l c
  | .request _, v, [], _, _, _ => v
  | .request k, v, shown :: b, p, l, c => match Z v with
    | none => v
    | some x => let π := D.proof v.sessions x shown ((p.take (D.asks x).length).map (·.2.2)); replay (k x π) (served v x π) b (p.drop (D.asks x).length) l c
theorem askAll_bounded {number q p s} (lt : number < s) : ∀ (l : List I.Ask) (k : List (Option I.Part) → Adversary I), (∀ ps, (k ps).Bounded q p s) → (askAll number l k).Bounded q (p + l.length) s
  | [], _, b => b _
  | _ :: rest, _, b => ⟨Nat.succ_pos _, lt, fun _ => askAll_bounded lt rest _ fun _ => b _⟩
theorem bounded {turns each : ℕ} (few : ∀ v x, Z v = some x → v.sessions.length < turns ∧ (D.asks x).length ≤ each) (V : AdvVerifier 256 X Pf) :
    ∀ (v : CommitAndProve.View 256 IVK X Pf) t q p, V.QueryBound t → t ≤ q → turns * each ≤ p + v.sessions.length * each → (adversary D Z V v).Bounded q p v.sessions.length := by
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
    rw [adversary]
    cases chosen : Z v with
    | none => trivial
    | some x =>
      obtain ⟨lt, short⟩ := few v x chosen
      have := Nat.mul_le_mul_right each (Nat.succ_le_of_lt lt); rw [Nat.succ_mul] at this
      intro shown
      rw [← Nat.sub_add_cancel (show (D.asks x).length ≤ p by omega)]
      refine askAll_bounded (Nat.lt_succ_self _) _ _ fun ps => ?_
      have := ih x (D.proof v.sessions x shown ps) (served v x (D.proof v.sessions x shown ps)) t q (p - (D.asks x).length) (by cases t <;> exact b x _) le (by simp only [List.length_append, List.length_singleton, Nat.succ_mul]; omega)
      simpa using this
/-- The asks of one turn in a world. -/
def parts (W : World PMF I) (number : ℕ) : List I.Ask → W.State → PMF (List (Option I.Part) × W.State)
  | [], w => .pure ([], w)
  | a :: rest, w => (W.part w number a).bind fun p => (parts W number rest p.2).map fun ps => (p.1 :: ps.1, ps.2)
/-- One request in a world: the batch, and the parts that are asked. -/
def turn (W : World PMF I) (number : ℕ) (x : X) (w : W.State) : PMF ((Shown I × List (Option I.Part)) × W.State) :=
  (W.batch w (D.batch x)).bind fun made => (parts W number (D.asks x) made.2).map fun ps => ((made.1, ps.1), ps.2)
theorem askAll_steps (W : World PMF I) (sched number n) : ∀ (l : List I.Ask) (k : List (Option I.Part) → Adversary I) (u : ServiceView I) w,
    W.steps sched (askAll number l k) n u w = (parts W number l w).bind fun y => W.steps sched (k y.1) n { u with parts := u.parts ++ (l.zip y.1).map (number, ·) } y.2
  | [], k, u, w => by simp [askAll, parts]
  | a :: rest, k, u, w => by
    simp only [askAll, parts, World.steps, bind, PMF.bind_bind, PMF.bind_map, askAll_steps W sched number n rest, Function.comp_def, List.zip_cons_cons, List.map_cons, List.append_assoc, List.singleton_append]
end
variable {I : Interface} {Key Model Safeguards Request Told : Type} {A : Argument 256 Key Model Safeguards Request} (D : Reads I (Key × Request) A.Proof) (Z : A.Environment)
/-- **The argument's loop is an image of the service's steps**, if each move is coupled. -/
theorem loop_eq (W : World PMF I) (S : Simulator A Told) (shown : Key × Request → Told) (Rel : List ((Key × Request) × A.Proof) → W.State → S.State → Prop) {turns : ℕ}
    (few : ∀ v x, Z v = some x → v.sessions.length < turns) (draw : ∀ m, W.draw m = PMF.uniformOfFintype _)
    (query : ∀ ss w s q, Rel ss w s → Coupled (W.query w q) (S.answer s q) fun a b => a.1 = b.1 ∧ Rel ss a.2 b.2)
    (prove : ∀ v w s x, Z v = some x → Rel v.sessions w s → Coupled (turn D W v.sessions.length x w) (S.prove s x (shown x))
      fun a b => (a.1.2.length = (D.asks x).length ∧ b.1 = D.proof v.sessions x a.1.1 a.1.2) ∧ Rel (v.sessions ++ [(x, b.1)]) a.2 b.2)
    (F : ServiceView I → A.View) (V : AdvVerifier 256 (Key × Request) A.Proof) : ∀ (v : A.View) (u : ServiceView I) n w s, v.sessions.length + n = turns → Rel v.sessions w s →
      (∀ b p l c, F ⟨u.commitment, u.published, u.batches ++ b, u.parts ++ p, u.queryLog ++ l, u.randomSamples ++ c⟩ = replay D Z V v b p l c) →
      (W.steps (fun u => (Z (F u)).map D.batch) (adversary D Z V v) n u w).map F = idealLoop A S shown Z V v s := by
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
    have now : F u = v := by simpa [replay] using back [] [] [] []
    cases chosen : Z v with
    | none =>
      simp only [adversary, idealLoop, chosen]
      exact (PMF.pure_map ..).trans (by rw [now])
    | some x =>
      have lt := few v x chosen
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have step := prove v w s x chosen rel A.View (fun a => (W.steps (fun u => (Z (F u)).map D.batch)
        (let π := D.proof v.sessions x a.1.1 a.1.2; adversary D Z (k x π) (served v x π)) n
          { u with batches := u.batches ++ [a.1.1], parts := u.parts ++ ((D.asks x).zip a.1.2).map (v.sessions.length, ·) } a.2).map F)
        (fun out => idealLoop A S shown Z (k x out.1) (served v x out.1) out.2) (by
          rintro ⟨⟨sh, ps⟩, w⟩ ⟨_, s⟩ ⟨⟨long, rfl⟩, rel⟩
          refine ih _ _ _ _ n w s (by simp; omega) rel fun b p l c => ?_
          have e : (((D.asks x).zip ps).map (v.sessions.length, ·)).length = (D.asks x).length := by simp [show ps.length = _ from long]
          have := back (sh :: b) (((D.asks x).zip ps).map (v.sessions.length, ·) ++ p) l c
          simp only [replay, chosen, List.take_left' e, List.drop_left' e, List.map_map, Function.comp_def] at this
          rw [show ((D.asks x).zip ps).map (fun y => y.2) = ps from List.map_snd_zip (le_of_eq long)] at this
          simpa using this)
      simp only [adversary, idealLoop, World.steps, chosen, bind, now, Option.map_some, askAll_steps]
      refine Eq.trans ?_ step
      simp only [turn, PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
/-- Laws with the same image are coupled along it. -/
theorem coupled_of_map {α β γ : Type} {p : PMF α} {q : PMF β} {f : α → γ} {g : β → γ} (e : p.map f = q.map g) : Coupled p q fun a b => f a = g b := fun δ F G same => by
  obtain ⟨b₀, -⟩ := q.support_nonempty
  let H (c : γ) : PMF δ := if k : ∃ b, g b = c then G k.choose else G b₀
  have u a (m : a ∈ p.support) : F a = H (f a) := by
    obtain ⟨b, -, y⟩ := (PMF.mem_support_map_iff ..).1 (e ▸ (PMF.mem_support_map_iff ..).2 ⟨a, m, rfl⟩ : f a ∈ (q.map g).support)
    have k : ∃ b, g b = f a := ⟨b, y⟩
    exact (same _ _ k.choose_spec.symm).trans (by simp only [H, dif_pos k])
  have v b (m : b ∈ q.support) : G b = H (g b) := by
    obtain ⟨a, n, y⟩ := (PMF.mem_support_map_iff ..).1 (e.symm ▸ (PMF.mem_support_map_iff ..).2 ⟨b, m, rfl⟩ : g b ∈ (p.map f).support)
    exact (same _ _ y).symm.trans (y ▸ u a n)
  rw [ProofService.bind_congr_support _ u, ProofService.bind_congr_support _ v]
  exact (PMF.bind_map p f H).symm.trans (e ▸ PMF.bind_map q g H)
end KL.Keyed.InBatches.Loop
