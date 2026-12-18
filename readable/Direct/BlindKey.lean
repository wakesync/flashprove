-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The key of a class, without what rests on the words, is in form. -/
import Direct.BlindIop
import Direct.RecordedKey
noncomputable section
namespace Readable
open KL List Direct Menu
variable {B : Start} {P : Program} {K : Key}
namespace Direct
theorem Finished.blinded {p marks} (h : Finished p (B.for p) P marks) (some : p.share ≠ 0) (old : B.Old) (test : P.Tested)
    (seen : ∀ i, .leaf i ∈ marks → i ∈ Menu.read P) : P.Worded B ∧ Finished { p with share := 0 } B P.blinded marks := by
  rw [show B.for p = B.worded by simp [Start.for, shownWords, Start.worded, some]] at h
  have b := h.tidy.1.blind old (fun _ _ m => mem_append_left _ (mem_append_right _ (mem_filterMap.2 ⟨_, m, rfl⟩))) test.2.1
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 test.1
  exact ⟨⟨h.tidy.1, b, by simpa [e, some] using h.ruled.2⟩, { h with
    tidy := ⟨b.tidy h.tidy.1 checks_read, fun i m => h.tidy.2 i (Program.written_blinded.subset m)⟩, plays_counted := Program.counted_blinded h.plays_counted
    seen i := ⟨fun m => b.visible ((h.seen i).1 m) (seen i m), fun m => Program.tied_blinded ((h.seen i).2 m) (b.roots _ (.head _))⟩
    ruled := ⟨fun _ _ _ _ m => h.ruled.1 _ _ _ _ (mem_of_mem_filter m), fun c m => by obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m; rfl⟩ }⟩
/-- The text x is y and the test. -/
def Blinds (x y : Text) : Prop := x = ⟨y.parameters, y.run >>= blind⟩ ∧ y.parameters.share ≠ 0 ∧ y.parameters.delegates
theorem Blinds.gives {x y c passes} (h : Blinds x y) (e : x.Gives c passes P) : y.Gives c passes P ∧ P.Tested := by
  have k {p m} (e : Text.expand ⟨p, m >>= blind⟩ c = .ok P) : Text.expand ⟨p, m⟩ c = .ok P ∧ P.Tested := by
    simp only [Text.expand, EStateM.run] at e ⊢
    split at e <;> (try split at e) <;> cases e
    have run := ‹_ = EStateM.Result.ok _ _›; ran [blind] at run; obtain ⟨_, _, a, b, c, d, f, rfl, rfl⟩ := run
    exact ⟨by rw [a]; exact if_pos ‹_›, b, c, d, f⟩
  obtain ⟨rfl, -⟩ := h
  exact ⟨e.imp (.imp_left (k · |>.1)) (k · |>.1), e.elim (k ·.1 |>.2) (k · |>.2)⟩
def _root_.Readable.Inputs.Classed (x : Inputs) : Prop := ∀ T, x.texts = .ok T → (∃ y, Blinds T.modelProof y ∧ OnceTwinned y T.modelFrame) ∧
  (OnceTwinned T.guardProof T.guardFrame ∧ T.guardProof.parameters.delegates ∧ T.guardProof.parameters.share = 0) ∧
  ∃ y, Blinds T.batch y ∧ BatchTwinned y T.modelFrame.copy T.guardFrame.copy
/-- **A class's programs are in form.** -/
theorem _root_.Readable.Inputs.Classed.tidy {x : Inputs} {passes} (h : x.Classed) (e : key x passes = .ok K) : let J := K.blinded
    K.Worded ∧ J.Tidy ∧ J.listing.Tidy ∧ J.batch.index.isSome ∧ (∀ P ∈ [J.batch, J.weights.commit, J.weights.link, J.safeguard.commit, J.safeguard.link], P.Kept) ∧
    ∀ C ∈ [J.weights, J.safeguard], C.commit.kinds = [] ∧ C.link.kinds = [] ∧ C.commit.index.isSome := by
  obtain ⟨T, o⟩ := key_opened e; obtain ⟨⟨y, a, a'⟩, b, z, c, c'⟩ := h T o.texts
  obtain ⟨e₁, t₁⟩ := a.gives o.weights.1; obtain ⟨e₂, t₂⟩ := c.gives o.batch
  obtain ⟨p, u, d⟩ : ∃ p : Parameters, Finished p ((onceStart T.modelFrame p.delegates).for p) K.weights.commit [.tied _, .leaf _] ∧ p.salted ∧ p.share ≠ 0 ∧ p.delegates := by
    obtain ⟨e, -⟩ | e := e₁ <;> exact ⟨_, OnceTwinned.finished (by exact a') e _ id, a'.1.2.1, a.2⟩
  obtain ⟨q, v, d'⟩ : ∃ p : Parameters, (Finished p ((batchStart T.modelFrame.copy T.guardFrame.copy p.delegates K.batch).for p) K.batch [] ∧ OwnsAll p K.batch) ∧ p.share ≠ 0 ∧ p.delegates := by
    obtain ⟨e, -⟩ | e := e₂ <;> exact ⟨_, BatchTwinned.finished (by exact c') e, c.2⟩
  obtain ⟨u₁, u₃⟩ := u.blinded d.2.1 (by simp [Start.Old, d, points, Numbered, wordsNumber, indexZ]) t₁ (by simp [Menu.read])
  obtain ⟨v₁, v₃⟩ := v.1.blinded d'.1 (by simp [Start.Old, d', points, Numbered, wordsNumber, indexZ]) t₂ nofun
  have w := o.weights.2.elim (committed_of (C := K.blinded.weights) u₃ ⟨d.1, rfl⟩ (link_twinned _) rfl rfl ·.1 (by rw [o.is]; exact ⟨rfl, rfl⟩))
    (committed_of u₃ ⟨d.1, rfl⟩ (by exact link_twinned _) rfl rfl · (by rw [o.is]; exact ⟨rfl, rfl⟩))
  have g : let C := K.blinded.safeguard; C.Tidy ∧ C.commit.Kept ∧ C.link.Kept ∧ C.commit.kinds = [] ∧ C.link.kinds = [] ∧ C.commit.index.isSome = T.guardProof.parameters.delegates := by
    obtain ⟨⟨e, -⟩ | e, ⟨e', -⟩ | e'⟩ := o.safeguard <;> exact (committed_tidy (C := K.safeguard) (f := T.guardFrame) (by exact b.1) (by exact link_twinned _) (by rfl) e e' (by rw [o.is]; exact ⟨rfl, rfl⟩) (by exact ⟨b.2.2, rfl⟩) :)
  have k := key_of w.1 g.1 v₃ v.2 rfl (by rw [o.is]; simp [Key.blinded, Frame.copy, Frame.committed])
  have s₁ : K.weights.start = onceStart T.modelFrame p.delegates := by rw [Committed.start, points_eq, u.index, o.is]; rfl
  have s₂ : K.start = batchStart T.modelFrame.copy T.guardFrame.copy q.delegates K.batch := by rw [Key.start, points_eq, v.1.index, o.is]; rfl
  exact ⟨⟨s₁ ▸ u₁, s₂ ▸ v₁, s₂ ▸ tidy_listing ⟨v₁.tidy, v.1.tidy.2⟩, { v₁.blind with }, v₁.words⟩, by simp [w, g, k, b, d, d']⟩
theorem _root_.Readable.Inputs.Classed.recorded {x : Inputs} {passes} (h : x.Classed) (e : key x passes = .ok K) :
    ∀ P ∈ [K.batch, K.weights.commit, K.weights.link, K.safeguard.commit, K.safeguard.link], P.Recorded := by
  obtain ⟨T, o⟩ := key_opened e; obtain ⟨⟨y, a, a'⟩, b, z, c, c'⟩ := h T o.texts
  have once {y f c P} (a : OnceTwinned y f) (e : y.Gives c passes P) : P.Recorded := by
    obtain ⟨e, -⟩ | e := e <;> exact OnceTwinned.recorded (f := f) (by exact a) e
  have : K.batch.Recorded := by obtain ⟨e, -⟩ | e := (c.gives o.batch).1 <;> exact BatchTwinned.recorded (by exact c') e
  simp [this, once a' (a.gives o.weights.1).1, once (link_twinned _) o.weights.2, once b.1 o.safeguard.1, once (link_twinned _) o.safeguard.2]
end Direct
end Readable
