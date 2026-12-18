-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Texts that are sound for all values of the words give sound schedules without them. -/
import Direct.BlindIop
import Direct.Join
noncomputable section
namespace Readable
open KL Function FlashProve FlashProve.Compiler Direct
variable {B : Start} {P : Program} {X : Given} {share : ℕ} {w : Values}
def Given.Old (X : Given) : Prop := ∀ i ∈ X.shown ++ X.words.map (·.1), ¬Numbered i ∧ i ≠ wordsNumber
theorem Program.Worded.enforces [S : Setting] {Q : Program} {cfg z G result goal} (h : P.Worded B) (old : X.Old) (b : Q.Begun X cfg z G)
    (out : ∀ i ∈ result, i ∉ resting P.steps) (k : @P.Enforces (S.withWords share w) result goal) : P.blinded.Enforces result goal :=
  enforces_blinded k h.tidy h.blind (fun i m => old i (List.mem_append.2 (m.imp (b.given.2.2.1.le ·) fun ⟨_, u, e⟩ => List.mem_map.2 ⟨_, b.given.2.2.2.1.le u, e⟩))) checks_read out
/-- Messages, oracles, picks and the arrays at the start don't rest on the words. -/
theorem Program.Worded.off (h : P.Worded B) {i} (m : (∃ x ∈ P.steps, (¬x matches .define ..) ∧ i ∈ x.writes) ∨ ¬Numbered i ∧ i ≠ wordsNumber) : i ∉ resting P.steps :=
  m.elim (fun ⟨x, a, b, c⟩ => (if_pos (by cases x <;> first | rfl | exact absurd rfl b)).mp (h.blind.steps x a) i (List.mem_append_right _ c))
    fun m v => (h.tidy.rests v).2.elim m.2 m.1
section
variable {G : Ground prime} {σ : KL.Leaves (ZMod prime)}
theorem Stacked.words {O tail s} (h : Stacked G σ O tail s) (ne : ∀ i ∈ [O.f, O.ans, O.z, s], i ≠ wordsNumber) : Stacked G (update σ wordsNumber w) O tail s := by
  simp only [List.forall_mem_cons] at ne
  constructor <;> simp only [update_of_ne ne.1, update_of_ne ne.2.1, update_of_ne ne.2.2.1, update_of_ne ne.2.2.2.1]; exacts [h.1, h.2]
theorem Indexing.words {x} (h : Indexing G σ x) : Indexing G (update σ wordsNumber w) x := h
end
namespace Key
variable {K : Key} {N : Labels} {H : Hiding} {A : Asides} (h : K.Worded) (old : X.Old) (bound : X.Bound)
include h old bound
/-- **The commit proof of a class.** The words may be any function of the start. -/
theorem Worded.onceSound {R : Values → Prop} : let J := K.blinded; let C := J.weights; let P := C.commit; let T := (J.thin N A).pair.side false
    P.Starts P X (T.cfg false) (T.start false) → P.Opens → P.Bare → J.OnceScoped N H A false false → C.Sized → (H.once false false).last = [] →
    (A.once false).rule.names = [] → (∀ G σ, R (σ wts) → (A.once false).rule.Holds G σ 0 0) →
    (∀ [S : Setting] G, P.Begun X (T.cfg false) (T.start false) G → ∃ w, @K.weights.commit.Enforces (S.withWords share w) [P.result.1, P.result.2, copyRows] fun out _ =>
      C.Ties (S.start wts) out[0]! out[1]! out[2]! ∧ R (S.start wts)) → J.OnceSound N H A false false :=
  fun start opens bare form sized last plain rule sound => Key.onceSound (R := R) bound start opens bare form sized last plain rule fun G b => let ⟨_, k⟩ := sound G b
    by simp only [true_imp_iff]; exact h.1.enforces old b (fun i m => h.1.blind.roots i (by simp [Menu.read] at m ⊢; tauto)) k
/-- **Its batch.** -/
theorem Worded.batchSound : let J := K.listing.blinded; let T := (J.thin N A).pair
    J.batch.Starts J.batch X T.config T.begin → J.batch.Opens → J.batch.Bare → J.BatchScoped N H A → (∀ t, H.batch.watch t = []) → A.batch.rule.names = [] →
    (∀ [S : Setting] G clients, J.batch.Begun X T.config T.begin G → Holders T.config clients → ∃ w result aim, (∀ i ∈ result, i ∉ resting K.batch.steps) ∧
      @K.listing.batch.Enforces (S.withWords share w) result aim ∧ ∀ σ ρ, (∀ i ∈ T.begin.ids, σ i = S.start i) → Reached J.batch.script result aim σ ρ →
        Gives G T.config clients H.batch.last J.batch.checks (J.batchGoal N A) σ ρ) → J.BatchSound N H A :=
  fun start opens bare form none plain sound => Key.batchSound bound start opens bare form none plain fun G clients b many =>
    let ⟨_, _, _, out, k, e⟩ := sound G clients b many; ⟨_, _, h.2.2.enforces old b out k, e⟩
end Key
end Readable
