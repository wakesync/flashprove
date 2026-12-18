-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Framing.After
import Proofs.Joint.Behind

/-! Turns after an algorithm of the page and the implementation's first step. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Framing
open Statements Proofs.Keys
open Proofs.Joint Proofs.Prover
open VerifiableInference (Recast)
open FlashProve.Compiler.Joint (ownFace)
variable {I : Interface} {X A B : Type} {limits : Limits I.Mode} {first : RandomizedAlgorithm X} {Z : X → Service I}

/-- The algorithm may run under the work rule. -/
theorem near_first {first' : RandomizedAlgorithm X} (near : ∀ h, ruledHash h = h → first.run h = first'.run h) {sim : ServiceSimulator (I.also X) A B} {leak} {limits : Limits I.Mode} {ε}
    (zk : ZeroKnowledgeBy sim (Service.after first' none Z) leak limits ε) : ZeroKnowledgeBy sim (Service.after first none Z) leak limits (ε + 1 / 2 ^ 250) := fun run => by
  refine ⟨distance_trans (distance_le.2 fun E => ?_) (zk run).1, (zk run).2⟩
  have same h (e : FlashProve.Compiler.endRule.on h = h) : real (Service.after first none Z) run h = real (Service.after first' none Z) run h := by
    rw [after_real, after_real, near h e]
  simp only [← prob_toSrc]
  exact ⟨FlashProve.Compiler.endRule_rare.prob (fun h e => by simpa only [RandomizedAlgorithm.run_toSrc] using same h e) E,
    FlashProve.Compiler.endRule_rare.prob (fun h e => by simpa only [RandomizedAlgorithm.run_toSrc] using (same h e).symm) E⟩

def ruledFirst (first : RandomizedAlgorithm X) : RandomizedAlgorithm X := .ofSrc (first.toSrc.underRule FlashProve.Compiler.endRule)

theorem run_ruledFirst (first : RandomizedAlgorithm X) (h) : (ruledFirst first).run h = first.run (ruledHash h) := by
  rw [← RandomizedAlgorithm.run_toSrc, ruledFirst, RandomizedAlgorithm.toSrc_ofSrc, run_endRuled, RandomizedAlgorithm.run_toSrc]

variable {Mode M Mode' A B B' Y : Type} (R : Y → Adds Mode' B M B') {back : Mode' → M} (same : ∀ y, (R y).back = back) (π : Y → X)

/-- As Joint.behind, and the start shows the result of the algorithm. -/
def above' : Adds Mode' (B × Y) M (B' × X) := Recast.behind (I := ownFace Mode' B ℕ) R back newPart same fun y p => (p, π y)

def readAbove (read : B' → A × (Mode → Setups)) (p : B' × X) : (A × X) × (Mode → Setups) := (((read p.1).1, p.2), (read p.1).2)

variable {R same π}

theorem fine_above {a} (k : ∀ y, Fine (R y) a) : Fine (above' R same π) a :=
  ⟨⟨rfl, fun z => (k z.1).plain.packages z.2, fun z => (k z.1).plain.idle z.2⟩, Recast.Asks.behind fun y => (k y).asks, fun z => (k z.1).blind z.2⟩

theorem keeps_above {t u t' u'} (k : ∀ y, Keeps (R y) t u t' u') : Keeps (above' R same π) t u t' u' := ⟨fun z => (k z.1).takes z.2, fun z => (k z.1).tells z.2⟩

theorem starts_above {τ : Turns Mode M} {score admits h} {Z : X → Service (turnFace Mode A)} {both : VerifiableInference.RandomizedOracleAlgorithm Y} {s : Y → Src Mode' B} {read} {e : X → Y}
    (back : ∀ x, π (e x) = x) (law : both.run (ruledHash h) = (first.run h).map e) (k : ∀ x, Starts τ score (Z x) (s (e x)) admits h (R (e x)) read) :
    Starts (A := A × X) τ score (Service.after first none Z) (Z' := VerifiableInference.Service.after (I := ownFace Mode' B ℕ) both s) admits h (above' R same π) (readAbove read) := by
  unfold Starts
  erw [show (Service.after first none Z).start.run h = _ from after_start first Z h]
  simp only [VerifiableInference.Service.after, run_bind', law, PMF.bind_map, run_done]
  refine (Coupled.refl (R := Eq) fun _ _ => rfl).bind ?_
  rintro x - _ - rfl
  refine Coupled.map (k x) fun a _ b _ ⟨u, v, w⟩ => ?_
  have start : ((above' R same π).start b.1 (b.2.1, e x)).evaluate (ruledHash h) = ⟨e x, ((R (e x)).start b.1 b.2.1).evaluate (ruledHash h)⟩ := by
    simp only [above', Recast.behind, Src.evaluate_bind, Src.evaluate_pure]
  dsimp only [Function.comp]
  erw [start]
  obtain ⟨Q, sim, begun⟩ := w.along (Z'' := VerifiableInference.Service.after (I := ownFace Mode' B ℕ) both s) (⟨e x, ·⟩) (fun _ _ _ => rfl) fun _ _ => rfl
  refine ⟨u, Prod.ext v (back x).symm, fun log a' c => ∃ a, a' = ⟨x, a⟩ ∧ Q log a c, ⟨?_, ?_⟩, _, rfl, begun⟩
  · rintro log _ c m l ⟨a, rfl, r⟩ ok
    erw [RandomizedAlgorithm.run_bind, ← PMF.bind_pure (VerifiableInference.RandomizedOracleAlgorithm.run ..)]
    exact (sim.batch log a c m l r ok).bind fun u _ v _ ⟨file, packages, next⟩ => Coupled.pure ⟨file, packages, _, rfl, next⟩
  · rintro before m z after _ c ⟨a, rfl, r⟩
    obtain ⟨y, u, v⟩ := sim.bitCheck _ _ _ _ _ _ r
    refine ⟨y, ?_, v⟩
    show (Z x).ask a _ _ >>= _ = _
    rw [u]; rfl

end Proofs.Framing
