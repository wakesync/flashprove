-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceAnyRoots
import Proofs.MasterPicked.Still
import Proofs.Picked.Later

/-! The implementation's `anyFilesUnderRoots` says that some equality files tie a secret to the master commitment. The page says
that the files that were sent do. The implementation's proofs show this too, so they are repeated here with that conclusion. -/

noncomputable section
open scoped ENNReal Classical
set_option maxRecDepth 20000
set_option backward.defeqAttrib.useBackward true
namespace Proofs.MasterPicked
open KL KL.Final KL.Klv KL.Main KL.Bridge KL.Bond FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
variable {X α β γ : Type} {g : Bool} {ε ε' : ℕ → ℝ≥0∞}

/-- `OfTheTold`, by given equality files or none. -/
def ToldBy (told : Stacks) (picked : Picked) (secret : Rows) : Option (Bonded g) → Prop
  | none => let T := picked.files.schedules
    ∃ rows ∈ told (Tie.halfAt T g) (reading T picked.files.layout g) none, secret = clip (if g then T.pair.bare else T.model.shape) rows
  | some bond => let plan := bond.plan.setup
    (reading plan.schedules plan.layout g = reading picked.files.schedules picked.files.layout g ∧
      (g → bond.plan.part = picked.part)) ∧
    ∃ rows ∈ told bond.half bond.layout bond.said,
      if g then bond.root.Guards plan.schedules plan.layout rows secret else bond.root.Weighs plan.schedules plan.layout rows secret

/-- An output that passes the test is rarely bad for its query log. -/
def Sure (test : X → Test) (good : X → QueryLog → Prop) (ε : ℕ → ℝ≥0∞) : Prop := ∀ q (a : Alg X), a.QueryBound q →
  Prob (a.withQueryLog.bind fun x => (test x.1).asExperimentStep.bind fun ok => .done (x, ok)) {z | z.2 = true ∧ ¬good z.1.1 z.1.2} ≤ ε q

theorem sure_told {W : Picked → Type} {e : ∀ p, Reader (W p)} {value : ∀ p, W p → Rows} (under : ∀ p c l, ∀ w ∈ e p c l, let T := p.files.schedules
      Tie.Under T p.files.layout p.part g c l ∧ ∃ x ∈ Bond.rowsOf (Tie.halfAt T g) c l, value p w = clip (if g then T.pair.bare else T.model.shape) x)
    (master own : X → Commitment) (sent : X → Option (BondedOnce g × Bond.Given × Tag × Bytes)) :
    Sure (fun x => comparesAnyOnce g (master x) (own x) (sent x))
      (fun x l => ∀ told ∈ rowsUnder (master x) l, ∀ p, ∀ v ∈ e p (own x) l, ToldBy told p (value p v) ((sent x).map (·.1.1))) errorOfABond := fun q a ha => by
  have same {c l} : ∀ told ∈ rowsUnder c l, ∀ p, ∀ v ∈ e p c l, ToldBy (g := g) told p (value p v) none := by
    rintro _ ⟨⟩ p v m; exact let ⟨u, x, k, z⟩ := under p c l v m; ⟨x, (if_pos ⟨u.1, nofun⟩).trans k, z⟩
  rcases isEmpty_or_nonempty (BondedOnce g × Bond.Given × Tag × Bytes) with _ | ⟨⟨some⟩⟩
  · refine le_trans (MeasureTheory.lintegral_mono (g := 0) fun h => ?_) (MeasureTheory.lintegral_zero.trans_le zero_le)
    simp only [ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done]
    refine (ManyProofsKit.ep_bind_zero fun ⟨x, l⟩ => ManyProofsKit.ep_pure_zero fun ⟨ok, no⟩ => no ?_).le
    dsimp only at ok ⊢
    generalize sent x = f, master x = c, own x = c' at ok ⊢
    cases f; swap; · exact isEmptyElim ‹BondedOnce g × Bond.Given × Tag × Bytes›
    cases of_decide_eq_true ok; exact same
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (Once.Bonds.bonds q 0 _ (a.bind fun x => let f := (sent x).getD some
    .done (order g (master x, own x), f.2.1.1, f.2.1.2.1, (f.1, f.2.1.2.2.1, f.2.2), f.2.1.2.2.2)) (ManyProofsKit.qb_bind (n := 0) ha fun _ => trivial) .done fun _ => trivial)
  simp only [bind, pure, ManyProofsKit.log_map, ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done, PMF.bind_bind]
  refine ep_bind_le fun ⟨x, l⟩ => ManyProofsKit.ep_pure_le fun bad => ?_
  obtain ⟨ok, no⟩ := bad
  dsimp only at ok no ⊢
  generalize sent x = f, master x = c, own x = c' at ok no ⊢
  rcases f with _ | ⟨⟨b, formed⟩, ⟨p, o, π, ev⟩, stamp⟩; · cases of_decide_eq_true ok; exact absurd same no
  simp only [comparesAnyOnce, Bond.passes, evaluate_bind, evaluate_pure, through_evaluate_bind, DeterministicOracleAlgorithm.evaluate, Bool.and_eq_true] at ok
  have z : π.1.safeguardCommitment = (order g (c, c')).2 := by
    have := ok.2.1
    simp only [Bonded.bitCheckOnce, BitCheck.underRule, evaluate_underRule, Paths.bitCheckOnce, evaluate_bind, evaluate_pure, decide_eq_true_eq] at this; exact this.2
  simp only [Option.getD_some, through_evaluate_bind, ok.1]
  refine ⟨(congrArg (fun d => (b.bitCheckOnce.check (_, d) p o (π, stamp)).evaluate h) z).trans ok.2.1, _, rfl, ?_⟩
  rintro ⟨_, ⟨⟩, _, ⟨⟩, k⟩; refine no ?_
  obtain ⟨⟨told, mine⟩, x, mx, y, my, eq⟩ := k _ (if_pos z) ok.2.2
  rintro _ ⟨⟩ p v m
  obtain ⟨u, x', k, z⟩ := under p _ _ v m
  obtain ⟨f, r, said⟩ := (show Tie.Under b.plan.files.schedules b.plan.files.layout b.plan.part g c' l by cases g <;> exact mine).one u
  obtain ⟨⟨s1, s2, s3, -⟩, s4⟩ := Layout.bytes_apart r
  rw [← Cards.Rooted.rows_same f s1 s2 s3] at k
  have fits := (Final.Proof.bonded b).2.2
  refine ⟨⟨by cases g <;> exact r, said⟩, ?_⟩
  cases g
  · obtain rfl : x = x' := Option.mem_unique mx k
    obtain ⟨t, all, word⟩ := of_decide_eq_true fits
    replace eq : Equal b.root.pairs (value p v) y := (congrArg₂ (Equal b.root.pairs)
      (z.trans (rows_clip (h := p.files.schedules.model) (Cards.Rooted.rows_same f s1 s2 s3 ▸ k))).symm (rows_clip my)).mp eq
    exact ⟨y, (if_pos told).trans my, t, fun d => carries_ok eq (each all rfl d), fun n => congrArg ZMod.val (terms_ok eq (word.resolve_left n) ok_zero)⟩
  · obtain rfl : y = x' := Option.mem_unique my k
    obtain ⟨t, all⟩ := of_decide_eq_true fits
    rw [show b.schedules.pair.bare = p.files.schedules.pair.bare from
      congrArg₂ ([·, ·]) (congrArg₂ (fun (C : Code) t => C.len - t - 1) s1 s3) (congrArg₂ (· - · - 1) s2 (asked_inj s4).2)] at eq
    replace eq : Equal b.root.pairs x (value p v) := z ▸ eq
    exact ⟨x, (if_pos told).trans mx, t, all.length_eq, fun d => let ⟨p, q⟩ := each all ⟨rfl, rfl⟩ d; (carries_ok eq.swap p).tensors q⟩

theorem Sure.late {ρ₀ ρ₁ : Type} {test : α × β → Test} {good} (sure : Sure test good ε) (told : α → Ids) {a : Alg α} {b : α → Alg β} {m n}
    (ha : a.QueryBound m) (hb : ∀ x, (b x).QueryBound n) {g₀ : Alg ρ₀} (k₀ : Hash → α × β × QueryLog × QueryLog → PMF ρ₀)
    (run : ∀ h, g₀.run h = ((stages a b).run h).bind (k₀ h)) (f : α → β → γ) (k₁ : γ × QueryLog → Alg ρ₁) {E₀ E₁}
    (covers : ∀ h x y l l', rowsUnder (told x).1 l = rowsUnder (told x).1 l' → rowsUnder (told x).2 l = rowsUnder (told x).2 l' →
      ((test (x, y)).evaluate h = true → good (x, y) l') → eventProbability (k₀ h (x, y, l, l')) E₀ ≤ eventProbability ((k₁ (f x y, l')).run h) E₁) :
    Prob g₀ E₀ ≤ Prob ((a.bind fun x => (b x).bind fun y => .done (f x y)).withQueryLog.bind k₁) E₁ + ε (m + n) + 4 * collisionError (m + n) := by
  have less (q) : collisionErrorAt 52 q ≤ 4 * collisionError q := by
    rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]; gcongr; norm_num
  refine (union (stages a b) _ (fun h z => (k₁ (f z.1 z.2.1, z.2.2.2)).run h)
    (fun h z => (((z.1, z.2.1), z.2.2.2), (test (z.1, z.2.1)).evaluate h))
    run (fun h => ?_) (fun h => ?_) fun h z p s => ?_).trans
    (add_le_add (add_le_add le_rfl (sure _ (a.bind fun x => (b x).bind fun y => .done (x, y))
      (ManyProofsKit.qb_bind ha fun x => ManyProofsKit.qb_bind (n := 0) (hb x) fun _ => trivial)))
      ((rows_stay told ha hb).trans (less _)))
  · rw [ManyProofsKit.run_bind, run_joint, PMF.bind_map]; rfl
  · simp only [ManyProofsKit.run_bind, run_joint, PMF.bind_map, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done]; rfl
  · exact covers h _ _ _ _ (not_not.1 s).1 (not_not.1 s).2 fun ok => not_not.1 fun no => p ⟨ok, no⟩

theorem weights_under (p : Picked) (c l) : ∀ w ∈ Proofs.Picked.looseWeights p c l, let T := p.files.schedules
    Tie.Under T p.files.layout p.part false c l ∧ ∃ x ∈ Bond.rowsOf (Tie.halfAt T false) c l, w.1 = clip (if false then T.pair.bare else T.model.shape) x :=
  fun w m => let ⟨u, m⟩ := Option.ite_none_right_eq_some.1 m; ⟨u.plain, (reads p.files.schedules { p.files.meaning with Format := ⊤ } p.files.kernel.bareKinds id).1 c l w m⟩

end Proofs.MasterPicked
