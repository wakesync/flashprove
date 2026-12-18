-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsLoop.lean: a verifier that watches proofs which were written anew from public things is a verifier that writes them anew itself. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.KeyedCore
import VerifiableInference.HashModelCorrespondence
noncomputable section
namespace CommitAndProve.Preprocessing.Wrap
open VerifiableInference
abbrev Det := DeterministicOracleAlgorithm
variable {α β X X' Pf Pf' IVK IVK' : Type}
def alg : Det α → OracleAlgorithm 256 α
  | .done a => .pure a
  | .query q k => .query q fun r => alg (k r)
def Few : Det α → ℕ → Prop
  | .done _, _ => True
  | .query _ _, 0 => False
  | .query _ k, n + 1 => ∀ r, Few (k r) n
/-- Run by one who answers the oracle. -/
def on {St : Type} (answer : St → RandomOracleDomain → PMF (Digest 256 × St)) : Det α → St → PMF (α × Trace 256 × St)
  | .done a, s => .pure (a, [], s)
  | .query q k, s => (answer s q).bind fun o => (on answer (k o.1) o.2).map fun r => (r.1, (q, o.1) :: r.2.1, r.2.2)
def watch : Det α → (α → AdvVerifier 256 X Pf) → AdvVerifier 256 X Pf
  | .done a, k => k a
  | .query q next, k => .query q fun r => watch (next r) k
def reread : Det α → Trace 256 → Option (α × Trace 256)
  | .done a, tr => some (a, tr)
  | .query _ _, [] => none
  | .query _ k, e :: tr => reread (k e.2) tr
structure World (X Pf : Type) where
  State : Type
  answer : State → RandomOracleDomain → PMF (Digest 256 × State)
  prove : State → X → PMF (Pf × State)
def loop (W : World X Pf) (Z : View 256 IVK X Pf → Option X) : AdvVerifier 256 X Pf → View 256 IVK X Pf → W.State → PMF (View 256 IVK X Pf)
  | .halt, v, _ => .pure v
  | .query q k, v, s => (W.answer s q).bind fun o => loop W Z (k o.1) { v with trace := v.trace ++ [(q, o.1)] } o.2
  | .sample m k, v, s => (PMF.uniformOfFintype (Fin (m + 1))).bind fun r => loop W Z (k r) { v with coins := v.coins ++ [r.val] } s
  | .request k, v, s => match Z v with
    | none => .pure v
    | some x => (W.prove s x).bind fun o => loop W Z (k x o.1) { v with sessions := v.sessions ++ [(x, o.1)] } o.2
theorem run_alg (f) : ∀ d : Det α, (alg d).run f = .pure (d.evaluate f)
  | .done _ => rfl
  | .query _ k => run_alg f (k _)
theorem on_fixed {St : Type} (f : Oracle 256) : ∀ (d : Det α) (s : St), ∃ tr, on (fun s q => .pure (f q, s)) d s = .pure (d.evaluate f, tr, s)
  | .done _, _ => ⟨_, rfl⟩
  | .query q k, s => let ⟨_, e⟩ := on_fixed f (k (f q)) s; ⟨_, by rw [on, PMF.pure_bind, e, PMF.pure_map]; rfl⟩
theorem reread_on {St : Type} {answer} : ∀ (d : Det α) (s : St), ∀ r ∈ (on answer d s).support, ∀ tr, reread d (r.2.1 ++ tr) = some (r.1, tr)
  | .done _, _, _, m, _ => by cases (PMF.mem_support_pure_iff ..).1 m; rfl
  | .query _ k, _, _, m, tr => by
    obtain ⟨o, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨r, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    exact reread_on (k o.1) _ r m' tr
theorem loop_watch (W : World X Pf) (Z : View 256 IVK X Pf → Option X) (k) : ∀ (d : Det α) v s,
    loop W Z (watch d k) v s = (on W.answer d s).bind fun r => loop W Z (k r.1) { v with trace := v.trace ++ r.2.1 } r.2.2
  | .done _, _, _ => by simp [watch, on]
  | .query _ next, _, _ => by simp only [watch, on, loop, loop_watch W Z k, PMF.bind_bind, PMF.bind_map, Function.comp_def, List.append_assoc, List.singleton_append]
theorem bound_mono : ∀ (V : AdvVerifier 256 X Pf) {a b}, V.QueryBound a → a ≤ b → V.QueryBound b
  | .halt, _, b, _, _ => by cases b <;> trivial
  | .query _ _, 0, _, h, _ => h.elim
  | .query _ k, _ + 1, 0, _, le => by omega
  | .query _ k, _ + 1, _ + 1, h, le => fun r => bound_mono (k r) (h r) (by omega)
  | .sample _ k, a, b, h, le => by cases a <;> cases b <;> exact fun r => bound_mono (k r) (h r) le
  | .request k, a, b, h, le => by cases a <;> cases b <;> exact fun x π => bound_mono (k x π) (h x π) le
theorem watch_bound {k : α → AdvVerifier 256 X Pf} {t} (h : ∀ a, (k a).QueryBound t) : ∀ (d : Det α) n, Few d n → (watch d k).QueryBound (t + n)
  | .done _, _, _ => bound_mono _ (h _) (Nat.le_add_right ..)
  | .query _ _, 0, few => few.elim
  | .query _ next, n + 1, few => fun r => watch_bound h (next r) n (few r)
theorem bind_same {p : PMF α} {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b; refine tsum_congr fun a => ?_
  by_cases m : a ∈ p.support
  · rw [h a m]
  · rw [(p.apply_eq_zero_iff a).2 m, zero_mul, zero_mul]

variable (down : X → X') (paste : X' → Pf → Det Pf')
/-- The verifier that rewrites each proof itself, so many times at most. -/
def compile : AdvVerifier 256 X' Pf' → ℕ → AdvVerifier 256 X Pf
  | .halt, _ => .halt
  | .query q k, n => .query q fun r => compile (k r) n
  | .sample m k, n => .sample m fun r => compile (k r) n
  | .request _, 0 => .request fun _ _ => .halt
  | .request k, n + 1 => .request fun x π => watch (paste (down x) π) fun π' => compile (k (down x) π') n
/-- What the watching verifier has seen, read off the rest of that one's view. -/
def replay : AdvVerifier 256 X' Pf' → View 256 IVK' X' Pf' → List (X × Pf) → Trace 256 → List ℕ → View 256 IVK' X' Pf'
  | .query q k, u, ss, e :: tr, cs => replay (k e.2) { u with trace := u.trace ++ [(q, e.2)] } ss tr cs
  | .sample m k, u, ss, tr, c :: cs => if h : c < m + 1 then replay (k ⟨c, h⟩) { u with coins := u.coins ++ [c] } ss tr cs else u
  | .request k, u, y :: ss, tr, cs => match reread (paste (down y.1) y.2) tr with
    | some r => replay (k (down y.1) r.1) { u with sessions := u.sessions ++ [(down y.1, r.1)] } ss r.2 cs
    | none => u
  | _, u, _, _, _ => u
theorem bound_halt (t) : (AdvVerifier.halt : AdvVerifier 256 X Pf).QueryBound t := by cases t <;> trivial
theorem bound_sample {m t} {k : _ → AdvVerifier 256 X Pf} : (AdvVerifier.sample m k).QueryBound t ↔ ∀ r, (k r).QueryBound t := by cases t <;> rfl
theorem bound_request {t} {k : _ → _ → AdvVerifier 256 X Pf} : (AdvVerifier.request k).QueryBound t ↔ ∀ x π, (k x π).QueryBound t := by cases t <;> rfl
theorem compile_bound {each} (few : ∀ x π, Few (paste x π) each) (V : AdvVerifier 256 X' Pf') : ∀ n t, V.QueryBound t → (compile down paste V n).QueryBound (t + n * each) := by
  induction V with
  | halt => exact fun _ _ _ => bound_halt _
  | query q k ih =>
    rintro n (_ | t) h; exact h.elim
    rw [Nat.add_right_comm]; exact fun r => ih r n t (h r)
  | sample m k ih => exact fun n t h => bound_sample.2 fun r => ih r n t (bound_sample.1 h r)
  | request k ih =>
    rintro (_ | n) t h; exact bound_request.2 fun _ _ => bound_halt _
    rw [Nat.succ_mul, ← Nat.add_assoc]
    exact bound_request.2 fun x π => watch_bound (fun π' => ih _ π' n t (bound_request.1 h _ _)) _ each (few ..)
variable {down paste} {W : World X Pf} {W' : World X' Pf'} (ψ : W.State → W'.State) {up : X' → X} (same : ∀ x, down (up x) = x) {back : View 256 IVK X Pf → View 256 IVK' X' Pf'}
  {Z : View 256 IVK X Pf → Option X} {Z' : View 256 IVK' X' Pf' → Option X'} {turns : ℕ} {start : IVK'} {Rel : View 256 IVK X Pf → View 256 IVK' X' Pf' → Prop}
  (answer : ∀ s q, W'.answer (ψ s) q = (W.answer s q).map fun o => (o.1, ψ o.2))
  (prove : ∀ s x, W'.prove (ψ s) x = (W.prove s (up x)).bind fun o => (on W.answer (paste x o.1) o.2).map fun r => (r.1, ψ r.2.2))
  (few : ∀ u x, Z' u = some x → u.sessions.length < turns)
  (asks : ∀ v, (back v).ivk = start → (back v).sessions.map (·.1) = v.sessions.map (down ·.1) → Z v = (Z' (back v)).map up)
  (asked : ∀ v u e, Rel v u → Rel { v with trace := v.trace ++ [e] } { u with trace := u.trace ++ [e] }) (drawn : ∀ v u c, Rel v u → Rel { v with coins := v.coins ++ [c] } { u with coins := u.coins ++ [c] })
  (served : ∀ v u x π s, ∀ r ∈ (on W.answer (paste x π) s).support, Rel v u → Rel { v with sessions := v.sessions ++ [(up x, π)], trace := v.trace ++ r.2.1 } { u with sessions := u.sessions ++ [(x, r.1)] })
include same answer prove few asks asked drawn served in
theorem loop_eq (V : AdvVerifier 256 X' Pf') : ∀ n u v s, turns ≤ n + u.sessions.length → u.ivk = start → u.sessions.map (·.1) = v.sessions.map (down ·.1) → Rel v u →
    (∀ ss tr cs, back ⟨v.ivk, v.sessions ++ ss, v.trace ++ tr, v.coins ++ cs⟩ = replay down paste V u ss tr cs) →
    loop W' Z' V u (ψ s) = (loop W Z (compile down paste V n) v s).map back ∧ ∀ w ∈ (loop W Z (compile down paste V n) v s).support, Rel w (back w) := by
  have now {V u} {v : View 256 IVK X Pf} (h : ∀ ss tr cs, back ⟨v.ivk, v.sessions ++ ss, v.trace ++ tr, v.coins ++ cs⟩ = replay down paste V u ss tr cs) : back v = u := by
    have := h [] [] []; simp only [List.append_nil] at this; exact this.trans (by cases V <;> rfl)
  have stop {u v} (e : back v = u) (r : Rel v u) : PMF.pure u = (PMF.pure v).map back ∧ ∀ w ∈ (PMF.pure v).support, Rel w (back w) :=
    ⟨by rw [PMF.pure_map, e], fun w m => by cases (PMF.mem_support_pure_iff ..).1 m; exact e ▸ r⟩
  have both {γ} (p : PMF γ) {f : γ → PMF _} {g : γ → PMF _} (h : ∀ a ∈ p.support, f a = (g a).map back ∧ ∀ w ∈ (g a).support, Rel w (back w)) :
      p.bind f = (p.bind g).map back ∧ ∀ w ∈ (p.bind g).support, Rel w (back w) :=
    ⟨by rw [PMF.map_bind]; exact bind_same fun a m => (h a m).1, fun w m => let ⟨a, x, y⟩ := (PMF.mem_support_bind_iff ..).1 m; (h a x).2 w y⟩
  induction V with
  | halt => exact fun _ _ _ _ _ _ _ r h => stop (now h) r
  | query q k ih =>
    intro n u v s le i e r h
    simp only [compile, loop, answer, PMF.bind_map, Function.comp_def]
    exact both _ fun o _ => ih _ _ _ _ _ le i e (asked _ _ _ r) fun ss tr cs => by rw [List.append_assoc]; exact h ..
  | sample m k ih =>
    intro n u v s le i e r h
    simp only [compile, loop]
    exact both _ fun o _ => ih _ _ _ _ _ le i e (drawn _ _ _ r) fun ss tr cs => by rw [List.append_assoc]; exact (h ..).trans (dif_pos o.2)
  | request k ih =>
    intro n u v s le i e r h
    have b := now h; have z := asks v (b ▸ i) (b ▸ e); rw [b] at z
    cases c : Z' u with
    | none => rw [c] at z; cases n <;> simp only [compile, loop, c, z, Option.map_none] <;> exact stop b r
    | some x =>
      obtain _ | n := n; · have := few u x c; omega
      rw [c] at z; simp only [compile, loop, c, z, Option.map_some, prove, same, loop_watch, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      refine both _ fun o _ => both _ fun y m => ih _ _ _ _ _ _ (by simp; omega) i (by simp [e, same]) (served _ _ _ _ _ y m r) fun ss tr cs => ?_
      rw [List.append_assoc, List.append_assoc]; refine (h ..).trans ?_
      simp only [List.singleton_append, replay, same, reread_on _ _ y m]
end CommitAndProve.Preprocessing.Wrap
