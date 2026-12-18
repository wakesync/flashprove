-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.RoomsProvider

/-! Facts about the implementation's batch prover alone. -/

namespace Proofs.Batch
open KL KL.Guarded Function FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal

/-- What checked files and plans give of a kernel whose public string is fed. -/
structure Ready (S : Guarded p128) (H : PairPlans) : Prop where
  passes : S.passes
  settled : S.Settled
  fed : S.Fed
  plans : H.passes S.toPair
  slots : 0 < S.slots
  hopes : ∃ certs tails, H.hopeful S.toPair certs tails ∧ Tailed S.toGround certs ∧ up tails.count < 1

theorem dropped_never {α : Type} (cfg) (G : Ground p128) (ω rand) (result : _ → _ → α) (as : List Act) :
    ∀ ms z σ ρ, (prover cfg G ω rand result (fun _ _ _ => False) as ms z σ ρ).dropped = 1 := by
  induction as with
  | nil => intros; simp [prover, Iop.Prover.dropped]
  | cons a as ih =>
    intro ms z σ ρ
    cases a with
    | next keep _ =>
      rcases ms with _ | ⟨m, ms⟩
      · simp only [prover, ih]
      · cases m <;> simp only [prover, Iop.Prover.dropped, ih, Compiler.mean, mul_one, PMF.tsum_coe]
    | _ => simp only [prover, ih]

variable {S : Guarded p128} {H : PairPlans} (r : Ready S H) {W : S.Witnesses} {x : S.Secrets} {mode : S.Mode} {requests}
  (hd : W.model.branch x.1 < S.batch.rules.length) (met : S.Met H W x mode requests)
include r hd met

/-- The verifier accepts an honest attempt, unless it is a first attempt that is dropped. -/
theorem Ready.accepts {drawn index index'} (ind : S.Indexed H x drawn index index') (tape second) :
    (S.proofBatch mode second index index').Accepts (¬second) (fun _ => S.Served H W mode x tape (System.texts requests))
      (S.attemptBoth H W false mode x drawn tape (System.texts requests) index index' second) (S.copies H x drawn) := by
  have := r.fed
  obtain ⟨fin, e, done, last, -⟩ := final_of r.passes r.plans second hd
  obtain ⟨c, -, words⟩ := both_core (W := W) (texts := System.texts requests) (rand := tapeLeaf tape) (mode := mode) r.passes second ind
  have none := (((of_decide_eq_true r.plans).2.2.2.2.2.2 _ hd).2 second).1
  have drop {σ} {K A : Prop} (h : S.hoped (H.plan true second (W.model.branch x.1)) σ → K) (a : K → A) : ¬second ∧ ¬K ∨ A := by
    by_cases k : K
    exacts [.inr (a k), .inl ⟨fun s => k (h fun d hd => absurd (none s ▸ hd) List.not_mem_nil), k⟩]
  cases second <;> exact Eq.mp (congrArg (Iop.Verifier.Accepts (Name := ℕ) _ _ · _ _) (congrArg (verifier _ _ _ _ _ · _) (both_visible r.passes)))
    (c.accepts (r.settled.1.2 mode) e done (last ▸ (Pair.ran r.passes _).2.1) words
      ((ends_at r.passes r.plans r.settled hd tape _ met ind).mono fun z σ ρ h => drop h fun k => ⟨k.1, k.2⟩))

/-- A plan's mask reads only public arrays, the bit check's own and random ones. Otherwise the plan could not
use the mask's definition, every mask would pass, and the first attempt could never be kept. -/
theorem Ready.maskReads : ∀ i ∈ ids (H.plan true false (W.model.branch x.1)).maskBody,
    i ∈ S.config.book.base ++ S.config.own ∨ ∃ slot shape, .own i (.random slot shape) ∈ (H.plan true false (W.model.branch x.1)).acts := by
  have := r.fed
  by_contra bad
  obtain ⟨certs, tails, ok, far, small⟩ := r.hopes
  obtain ⟨drawn⟩ : Nonempty (S.Both H) := inferInstance
  obtain ⟨index, index', ind⟩ : ∃ a b, S.Indexed H x drawn a b := ⟨_, _, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  have never (tape : S.Reel H) : 1 ≤ (S.attemptBoth H W true mode x drawn tape (System.texts requests) index index' false).dropped := by
    refine (dropped_never ..).ge.trans (CpEnds.dropped ?_)
    obtain ⟨fin, e, -, last, all, -⟩ := final_of r.passes r.plans false hd
    have final : fin.z.final S.config := last ▸ (Pair.ran r.passes false).2.1
    obtain ⟨c, t, -⟩ := both_core (W := W) (texts := System.texts requests) (rand := tapeLeaf tape) (mode := mode) r.passes false ind
    obtain ⟨-, -, made, hopes⟩ := Mind.cp_run_below e
    refine (c.ends (r.settled.1.2 mode) e (List.Subset.refl _) (t _ _ _)).mono ?_
    rintro _ σ ρ ⟨rfl, old, c, t⟩ (hoped : S.hoped _ σ)
    have low := Pair.low r.passes (i := wts) (by decide)
    have hw : σ wts = x.1.1 := old _ (List.mem_append_left _ low.1)
    have owed := (met.2.2.2 0 r.slots).2
    generalize S.reading mode 0 _ = mine at owed
    have pass (m) : (fin.z.checks.filter (!·.shared S.config)).all (·.check (withOwn S.config (visible fin.z σ) (update mine mask m)) ρ) := by
      refine List.all_eq_true.2 fun k hk => ?_
      obtain ⟨hk, apart⟩ := List.mem_filter.1 hk
      rw [cp_visible_sees.check final hk]
      generalize hμ : update mine mask _ = μ
      have n : fin.CpNear S.config σ (withOwn S.config σ μ) := fun _ hi => if_neg hi.2
      have at' {i} (a : i ∈ S.config.own) (b : i ≠ mask) (τ) : withOwn S.config σ μ i = withOwn S.config τ mine i := by
        rw [withOwn, withOwn, if_pos a, if_pos a, ← hμ, update_of_ne b]
      refine (t.holds n ⟨fun d hd => ?_, fun P sub a => ?_, fun _ reads _ _ => (bad fun i hi => ?_).elim⟩).1 k (all k hk)
      · exact (d.congr fun i hi => if_neg (hopes d hd i hi)).2 (hoped d (Plan.cp_mem_hopes.2 hd))
      · refine (P.congr fun i hi => ?_).2 (owed.sub sub)
        by_cases y : i ∈ S.config.own
        · rw [if_pos (List.mem_append_right _ y), at' y (a i hi y).2]
        · exact (System.cp_beside_at (b := true) (c.near n).sure.based ((if_neg low.2).trans hw) y).trans (if_neg y).symm
      · exact (reads i hi).2.imp_right fun ⟨s, shape, v⟩ => ⟨s, shape, ((made _).1 v).resolve_left (by simp [PairPlans.begin])⟩
    have masked : H.view.masked S.config fin.z S.maskShape := last ▸ (of_decide_eq_true r.plans).2.2.2.1
    have e := (View.mask_eq (b := 0) masked final List.mem_cons_self (pass _)).symm.trans
      (View.mask_eq (b := 1) masked final List.mem_cons_self (pass _))
    have e := congrFun (congrArg (readLeaf (p := p128) S.maskShape) e) S.maskShape
    rw [readLeaf_writeLeaf, readLeaf_writeLeaf] at e
    have corner : In S.maskShape S.maskShape := List.forall₂_refl _
    exact zero_ne_one (α := ZMod p128) ((if_pos corner).symm.trans (e.trans (if_pos corner)))
  have := tails.tails.mean (p := p128) (f := fun _ => 1) true (W.model.branch x.1) fun tape =>
    (never tape).trans (S.hazard_at H W r.passes r.plans ok r.settled far hd met tape ind)
  simp only [mul_one, PMF.tsum_coe] at this
  exact (this.trans (up_mono le_self_add)).not_gt small

end Proofs.Batch
