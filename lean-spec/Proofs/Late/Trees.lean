-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import KL.LaterGives
import KL.LaterMore

/-! In the implementation's terms: zero knowledge against decision trees. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Late
open VerifiableInference FlashProve FlashProve.Compiler FlashProve.Compiler.Later FlashProve.Posting
local notation "Batch" => VerifiableInference.Batch
variable {J : Interface} {Out A B N C : Type}

/-- The tree keeps the limits, and its results hold its query log. -/
def Ok (P : Batch J.Mode → Prop) (log : Out → QueryLog) : Posting.Tree J Out → QueryLog → ℕ → ℕ → ℕ → Prop
  | .stop o, l, _, _, _ => log o = l
  | .query x k, l, q, p, s => 0 < q ∧ ∀ d, Ok P log (k d) (l ++ [(x, d)]) (q - 1) p s
  | .sample _ k, l, q, p, s => ∀ d, Ok P log (k d) l q p s
  | .nextBatch o b k, l, q, p, s => log o = l ∧ P b ∧ ∀ y, Ok P log (k y) l q p (s + 1)
  | .askPart i _ k, l, q, p, s => 0 < p ∧ i < s ∧ ∀ y, Ok P log (k y) l q (p - 1) s

variable {P : Batch J.Mode → Prop} {log : Out → QueryLog}

theorem Ok.mono {t : Posting.Tree J Out} : ∀ {l q p p' s}, Ok P log t l q p s → p ≤ p' → Ok P log t l q p' s := by
  induction t with
  | stop => exact fun h _ => h
  | query x k ih => exact fun h le => ⟨h.1, fun d => ih d (h.2 d) le⟩
  | sample b k ih => exact fun h le d => ih d (h d) le
  | nextBatch o b k ih => exact fun h le => ⟨h.1, h.2.1, fun d => ih d (h.2.2 d) le⟩
  | askPart i a k ih => exact fun h le => ⟨h.1.trans_le le, h.2.1, fun d => ih d (h.2.2 d) (Nat.sub_le_sub_right le 1)⟩

theorem Ok.limits {t : Posting.Tree J Out} : ∀ {l q p s}, Ok P log t l q p s → t.Batches P ∧ t.erase.Bounded q p s := by
  induction t with
  | stop => exact fun _ => ⟨trivial, trivial⟩
  | query x k ih => exact fun h => ⟨fun d => (ih d (h.2 d)).1, h.1, fun d => (ih d (h.2 d)).2⟩
  | sample b k ih => exact fun h => ⟨fun d => (ih d (h d)).1, fun d => (ih d (h d)).2⟩
  | nextBatch o b k ih => exact fun h => ⟨⟨h.2.1, fun d => (ih d (h.2.2 d)).1⟩, fun d => (ih d (h.2.2 d)).2⟩
  | askPart i a k ih => exact fun h => ⟨fun d => (ih d (h.2.2 d)).1, h.1, h.2.1, fun d => (ih d (h.2.2 d)).2⟩

theorem mem_bind {α β : Type} {a : PMF α} {f : α → PMF β} {y} : y ∈ (a >>= f).support ↔ ∃ x ∈ a.support, y ∈ (f x).support :=
  PMF.mem_support_bind_iff ..

theorem Ok.logged (W : World PMF J) {root : Commitment → J.Published → Posting.Tree J Out} {o} (t : Posting.Tree J Out) :
    ∀ {n u σ q p s}, InStep root u t → Ok P log t u.queryLog q p s → o ∈ (t.out W n σ).support →
      ∃ w ∈ (W.steps (scheduler root) t.erase n u σ).support, log o = w.queryLog := by
  have stop {u : ServiceView J} {x} (h : log x = u.queryLog) (m : o ∈ (PMF.pure x).support) :
      ∃ w ∈ (PMF.pure u).support, log o = w.queryLog := ⟨u, by simp, (PMF.mem_support_pure_iff ..).1 m ▸ h⟩
  induction t with
  | stop => exact fun _ => stop
  | query x k ih =>
    intro n u σ q p s t h m
    obtain ⟨y, a, m⟩ := mem_bind.1 m
    obtain ⟨w, b, e⟩ := ih y.1 (t.query _) (h.2 _) m
    exact ⟨w, mem_bind.2 ⟨y, a, b⟩, e⟩
  | sample x k ih =>
    intro n u σ q p s t h m
    obtain ⟨y, a, m⟩ := mem_bind.1 m
    obtain ⟨w, b, e⟩ := ih y (t.sample _) (h _) m
    exact ⟨w, mem_bind.2 ⟨y, a, b⟩, e⟩
  | askPart i x k ih =>
    intro n u σ q p s t h m
    obtain ⟨y, a, m⟩ := mem_bind.1 m
    obtain ⟨w, b, e⟩ := ih y.1 (t.part _) (h.2.2 _) m
    exact ⟨w, mem_bind.2 ⟨y, a, b⟩, e⟩
  | nextBatch x c k ih =>
    rintro (_ | n) u σ q p s t h m
    · exact stop h.1 m
    obtain ⟨y, a, m⟩ := mem_bind.1 m
    obtain ⟨w, b, e⟩ := ih y.1 (t.batch _) (h.2.2 _) m
    rw [Posting.Tree.erase, World.steps, show scheduler root u = some c from congrArg Prod.snd (t [] [] [] [])]
    exact ⟨w, mem_bind.2 ⟨y, a, b⟩, e⟩

def play {m : Type → Type} [Monad m] (W : World m J) (root : Commitment → J.Published → Posting.Tree J Out) (n : ℕ) : m Out :=
  W.start >>= fun y => (root y.1 y.2.1).out W n y.2.2

theorem never_iff {α : Type} {a : PMF α} {Q : α → Prop} : a.toOuterMeasure {x | ¬ Q x} = 0 ↔ ∀ x ∈ a.support, Q x := by
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  exact forall₂_congr fun _ _ => not_not

variable {X : ServiceSimulator J A B} {T : Service J} {leak : Batch J.Mode → PMF (A × B)} {limits : Limits J.Mode} {ε : ℝ≥0∞}

theorem trees (zk : ZeroKnowledgeBy X T leak limits ε) (log : Out → QueryLog) (root : Commitment → J.Published → Posting.Tree J Out)
    (ok : ∀ c p, Ok (fun b => limits.admits b.mode (b.members.map (·.1))) log (root c p) [] limits.queries limits.parts 0) {n} (few : n ≤ limits.batches) :
    statisticalDistance (VerifiableInference.Prob (play T.world root n)) (eventProbability (play (X.world leak n) root n)) ≤ ε ∧
      ∀ o ∈ (play (X.world leak n) root n).support, (log o).Consistent := by
  obtain ⟨near, consistent⟩ := zk ⟨scheduler root, fun c p => (root c p).erase, n,
    fun v b m => Posting.Tree.replay_batch _ (ok _ _).limits.1 _ _ _ _ b m, fun c p => (ok c p).limits.2, few⟩
  refine ⟨?_, fun o m => ?_⟩
  · exact (congrArg₂ (statisticalDistance <| VerifiableInference.Prob ·) (Extending.experiment_back T.world root n).symm
      (congrArg eventProbability (Extending.experiment_back (X.world leak n) root n).symm)).trans_le (near_map (back root) near)
  obtain ⟨y, a, m⟩ := mem_bind.1 m
  obtain ⟨w, b, e⟩ := Ok.logged (X.world leak n) (root := root) (u := { commitment := y.1, published := y.2.1 }) _ (fun _ _ _ _ => rfl) (ok _ _) m
  exact e ▸ never_iff.1 consistent w (mem_bind.2 ⟨y, a, b⟩)

end Proofs.Late
