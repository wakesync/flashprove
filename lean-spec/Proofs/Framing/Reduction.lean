-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keys.Costs
import Proofs.Picked.Several

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Framing
open Statements Proofs.Games

theorem det_bound {α β : Type} {k : α → DeterministicAlgorithm β} {m : ℕ} (after : ∀ x, (k x).toRandomized.QueryBound m) :
    ∀ {A : DeterministicAlgorithm α} {n}, A.toRandomized.QueryBound n → (A >>= k).toRandomized.QueryBound (m + n) := by
  have mono : ∀ (B : DeterministicAlgorithm β) a b, B.toRandomized.QueryBound a → B.toRandomized.QueryBound (a + b) := by
    intro B
    induction B with
    | done => intros; trivial
    | query i next ih => rintro (_ | a) b few; exacts [few.elim, Nat.add_right_comm a 1 b ▸ fun d => ih d a b (few d)]
  intro A
  induction A with
  | done x => exact fun _ => mono _ _ _ (after x)
  | query i next ih => rintro (_ | n) few; exacts [few.elim, fun d => ih d (few d)]

theorem all_in_turn {α : Type} : ∀ {n} (each : Fin n → DeterministicAlgorithm α) {q : Fin n → ℕ}, (∀ i, (each i).toRandomized.QueryBound (q i)) →
    ∃ A : DeterministicAlgorithm (Fin n → α), A.toRandomized.QueryBound (∑ i, q i) ∧ ∀ h i, A.evaluate h i = (each i).evaluate h
  | 0, _, _, _ => ⟨.done Fin.elim0, trivial, fun _ i => i.elim0⟩
  | n + 1, each, q, few => by
    obtain ⟨A, short, result⟩ := all_in_turn (each ·.succ) (few ·.succ)
    refine ⟨each 0 >>= fun a => A >>= fun b => .done (Fin.cons a b), ?_, fun h i => ?_⟩
    · rw [show ∑ i, q i = 0 + ∑ i : Fin n, q i.succ + q 0 by rw [Fin.sum_univ_succ]; omega]
      exact det_bound (fun _ => det_bound (m := 0) (fun _ => by exact trivial) short) (few 0)
    · simp only [DeterministicAlgorithm.evaluate_bind]
      exact Fin.cases rfl (result h) i

section
variable {M R M' R' : Type}

def before {α : Type} (k : α → AdaptiveAdversary M R) : DeterministicAlgorithm α → AdaptiveAdversary M R
  | .done x => k x
  | .query i next => .query i fun d => before k (next d)

theorem play_before {α : Type} (h) (reply : M → R) (k : α → _) (A) : play h reply (before k A) = play h reply (k (A.evaluate h)) := by
  induction A with
  | done => rfl
  | query i next ih => exact ih _

theorem bound_more {a : AdaptiveAdversary M R} : ∀ {n n' k}, n ≤ n' → a.Bound n k → a.Bound n' k := by
  induction a with
  | stop => intros; trivial
  | query i next ih => exact fun le b => ⟨b.1.trans_le le, fun d => ih d (by omega) (b.2 d)⟩
  | sample n next ih => exact fun le b d => ih d le (b d)
  | send m next ih => exact fun le b => ⟨b.1, fun r => ih _ le (b.2 _)⟩

theorem before_bound {α : Type} {k : α → AdaptiveAdversary M R} {n c} (b : ∀ x q, (k x).Bound (n + q) c) {A} :
    ∀ {q}, A.toRandomized.QueryBound q → (before k A).Bound (n + q) c := by
  induction A with
  | done x => exact fun _ => b x _
  | query i next ih => rintro (_ | q) few; exacts [few.elim, ⟨Nat.succ_pos _, fun d => ih d (few d)⟩]

/-- The adversary may first run an algorithm whose result translates the messages. -/
theorem rare_after {C X : Type} {reply : Hash → C → M → R} {reply' : Hash → C → M' → R'} {bad bad' ε} (rare : RareMany reply' bad' ε) {A : DeterministicAlgorithm X} {q}
    (few : A.toRandomized.QueryBound q) (f : X → M → M') (g : X → M → R' → R) (same : ∀ h c m, reply h c m = g (A.evaluate h) m (reply' h c (f (A.evaluate h) m)))
    (le : ∀ h c log m, (bad : Hash → C → Trace → M → Prop) h c log m → bad' h c log (f (A.evaluate h) m)) : RareMany reply bad fun n k => ε (n + q) k := by
  intro n n' k State committer bc adversary ba
  refine le_trans ?_ ((rare n (n' + q) k State committer bc (fun s => before (fun a => translate (f a) (g a) (adversary s)) A)
    fun s => before_bound (fun _ _ => bound_more (Nat.le_add_right ..) (bound_translate _ _ (ba s))) few).trans_eq (by rw [← Nat.add_assoc]))
  refine MeasureTheory.lintegral_mono fun h => outer_bind_le _ fun x => ?_
  rw [play_before, play_translate h (same h _), PMF.bind_map]
  refine outer_bind_le _ fun o => ?_
  simp only [Function.comp, PMF.toOuterMeasure_pure_apply]
  split
  · next c =>
    obtain ⟨m, i, b⟩ := c
    rw [if_pos]; exact ⟨_, List.mem_map_of_mem i, le _ _ _ _ b⟩
  · exact bot_le
end

theorem bind_mono {α β γ : Type} {p : PMF α} {f : α → PMF β} {g : α → PMF γ} {s t} (le : ∀ a, (f a).toOuterMeasure s ≤ (g a).toOuterMeasure t) :
    (p.bind f).toOuterMeasure s ≤ (p.bind g).toOuterMeasure t := by
  simp only [PMF.toOuterMeasure_bind_apply]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (le a)

/-- A verifier that makes its files by hashing is sound, as the adversary can make them too. -/
theorem sound_after {Files Own X : Type} {test : Files → _} {P E E' ε} (sound : Picked.SoundUnderLists test P E E' ε)
    {A : DeterministicAlgorithm X} {q} (few : A.toRandomized.QueryBound q) {check : Own → DeterministicAlgorithm Bool} {O : Own → HolographicProtocol}
    {e : ∀ o, Commitment → Trace → Option (O o).Weights} {e' : ∀ o, Commitment → Trace → Option (O o).Safeguard}
    (right : X → ∀ o, (O o).BatchLayout → Bool) (bring : X → ∀ o, (O o).BatchLayout → Σ F, (P F).BatchLayout)
    (refused : ∀ h o p, right (A.evaluate h) o p = false → (check o).evaluate h = false ∨ ∀ C C' x y f evidence,
      ((O o).verify C x y (p, f)).evaluate h = false ∧ ((O o).readOpenings (C, C') (p, f) evidence false).evaluate h = fun _ => none)
    (same : ∀ h o p, right (A.evaluate h) o p = true → (check o).evaluate h = (test (bring (A.evaluate h) o p).1).evaluate h ∧ ∀ C C' x y f evidence,
      ((O o).verify C x y (p, f)).evaluate h = ((P _).verify C x y ((bring (A.evaluate h) o p).2, f)).evaluate h ∧
      ((O o).readOpenings (C, C') (p, f) evidence false).evaluate h = ((P _).readOpenings (C, C') ((bring (A.evaluate h) o p).2, f) evidence false).evaluate h)
    (good : ∀ a o p, right a o p = true → ∀ C Q, ∀ w ∈ E (bring a o p).1 C Q, ∀ x y, (P _).ValidOutput w x y → ∃ w' ∈ e o C Q, (O o).ValidOutput w' x y ∧
      ∀ C', ∀ g ∈ E' _ C' Q, ∃ g' ∈ e' o C' Q, (P _).bits (bring a o p).2 w g x y = (O o).bits p w' g' x y) :
    Picked.SoundUnderLists check O e e' fun l n k => ε l (n + q) k := fun Y told l short => by
  let f a (m : Picked.Offer O) : Picked.Offer P := ⟨(bring a m.1 m.2.2.1.1).1, m.2.1, ((bring a m.1 m.2.2.1.1).2, m.2.2.1.2), m.2.2.2⟩
  let g a (m : Picked.Offer O) (r : List (List Token) × Bool) := bif right a m.1 m.2.2.1.1 then r else ([], false)
  have replies h C m : Picked.replyAt check O h C m = g (A.evaluate h) m (Picked.replyAt test P h C (f (A.evaluate h) m)) := by
    obtain ⟨o, r, ⟨p, files⟩, b⟩ := m
    simp only [f, g, Picked.replyAt, promptsAt]
    cases yes : right (A.evaluate h) o p
    · obtain no | no := refused h o p yes
      · rw [no]; rfl
      rw [cond_false, (no C _ [] [] files _).2, List.filter_eq_nil_iff.2 fun x _ => by rw [(no C C x _ files []).1]; nofun]
      cases (check o).evaluate h <;> rfl
    · rw [(same h o p yes).1, ((same h o p yes).2 C _ [] [] files _).2, List.filter_congr fun x _ => ((same h o p yes).2 C C x _ files []).1]
      rfl
  refine rare_after (sound Y told l short) few f g (fun h c => replies h c.1) fun h c Q m => mt fun all x accepted => ?_
  rw [replies] at accepted ⊢
  cases yes : right (A.evaluate h) m.1 m.2.2.1.1 <;> simp only [g, yes, cond_true, cond_false] at accepted ⊢
  · cases accepted
  obtain ⟨w, found, valid, rest⟩ := all x accepted
  obtain ⟨w', found, valid, more⟩ := good _ _ _ yes _ _ w found _ _ valid
  refine ⟨w', found, valid, fun names => ?_⟩
  obtain ⟨s, found, read⟩ := rest names
  obtain ⟨s', found, eq⟩ := more _ s found
  exact ⟨s', found, fun u v => (read u v).trans eq⟩

/-- Binding passes to files whose openings are openings under other files. -/
theorem binds_via {Files Own : Type} {S R : Files → Type} {S' R' : Own → Type} {test : Files → _}
    {commit : ∀ F, S F → R F → DeterministicAlgorithm Commitment} {E ε} (binds : BindsForAnyVerifierDescription test commit E ε)
    {check : Own → DeterministicAlgorithm Bool}
    {commit' : ∀ o, S' o → R' o → DeterministicAlgorithm Commitment} {e : ∀ o, Commitment → Trace → Option (S' o)}
    (bring : ∀ o s r, ∃ y : Σ F, S F × R F, ∀ h, (check o).evaluate h = true → (test y.1).evaluate h = true ∧
      (commit y.1 y.2.1 y.2.2).evaluate h = (commit' o s r).evaluate h ∧ ∀ C Q, E y.1 C Q = some y.2.1 → e o C Q = some s) :
    BindsForAnyVerifierDescription check commit' e ε := by
  intro n n' State committer opener short bounded
  choose f k using bring
  have bound := binds n n' State committer (fun s => opener s >>= fun x => pure (f x.1 x.2.1 x.2.2)) short
    fun s => Keys.bound_before (bounded s) fun _ => Keys.bound_pure _ _
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) bound
  simp only [RandomizedAlgorithm.run_bind]
  refine bind_mono fun ⟨⟨C, s⟩, Q⟩ => ?_
  simp only [RandomizedAlgorithm.run_bind, PMF.bind_bind, DeterministicAlgorithm.run_toRandomized, RandomizedAlgorithm.run_pure, PMF.pure_bind]
  refine bind_mono fun ⟨o, s, r⟩ => ?_
  simp only [PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  rename_i won
  obtain ⟨a, b, c⟩ := k o s r h won.1
  exact (if_pos ⟨a, b.trans won.2.1, mt (c C Q) won.2.2⟩).ge

end Proofs.Framing
