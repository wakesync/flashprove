-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.SaysEveryFull
import Proofs.Extra.LabelChecks
import Proofs.Goals.ExtraLabelsShared

/-! Labels that agree at one hash function are made alike at all. -/

set_option maxRecDepth 20000
noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Extra.Labels
open Statements Proofs.Front Proofs.Core Proofs.Core.Honest Proofs.Picked Proofs.Framing
open KL.Bridge KL.Klv KL.Final

/-- The four labels of the commitments, as they are made. -/
def madeOf (y : Picked) (h : Hash) : Bytes × Bytes × Bytes × Bytes := let T := y.setup.schedules
  let U := T.framed ((onceFraming T false).evaluate h, (onceFraming T true).evaluate h)
  ((modelFraming T y.setup.layout y.modelPart).evaluate h, (guardFraming T y.setup.layout y.part).evaluate h, (firstUnder y.texts U 0 128).evaluate h, (firstUnder y.texts U 1 128).evaluate h)

theorem under_congr {s s' T T' part z} (a : ∀ r ∈ rolesOf part, s r = s' r) (b : KL.Bridge.drawnKinds T.kinds (programsOf T part) = KL.Bridge.drawnKinds T'.kinds (programsOf T' part))
    (c : tapesAt T part = tapesAt T' part) (d : keyedAt T part = keyedAt T' part) : firstUnder s T part z = firstUnder s' T' part z := by
  unfold firstUnder Tie.firstDigest Tie.firstText Tie.filesAt Tie.reelsAt
  rw [List.map_inj_left.2 a, b, c, d]

section
variable {x y : Picked} {H : HashCore.Game.Log} (inj : Inj H) (u : Holds x H) (v : Holds y H) (h : Hash)
include inj u v

theorem read_same (g) (e : (Tie.halfAt x.files.schedules g).frame = (Tie.halfAt y.files.schedules g).frame) : reading x.setup.schedules x.setup.layout g = reading y.setup.schedules y.setup.layout g := by
  have := Tie.Names.only inj (u.known (some (g, none))).2 (show Tie.Names H (reading y.files.schedules _ g) _ by rw [e]; exact (v.known (some (g, none))).2)
  cases g <;> exact this

theorem first_made (g : Bool) (e : (Tie.halfAt x.files.schedules g).frame = (Tie.halfAt y.files.schedules g).frame) (e' : (Tie.halfAt x.files.schedules g).bound = (Tie.halfAt y.files.schedules g).bound) :
    let f (y : Picked) := let T := y.setup.schedules; firstUnder y.texts (T.framed ((onceFraming T false).evaluate h, (onceFraming T true).evaluate h)) g.toNat 128
    f x = f y := by
  have k := Proof.oneHalf inj (i := Proof.sourced x) (j := Proof.sourced y) (g := g) (l := false) (u.known _) (v.known _) (congrArg₂ (· ++ ·) e' e)
  have z := (u.known (some (g, some false))).2.1.only inj (v.known (some (g, some false))).2.1 (by cases g <;> exact e')
  have once : onceFraming x.setup.schedules g = onceFraming y.setup.schedules g := by
    have own (y : Picked) : onceFraming y.setup.schedules g = onceFraming y.files.schedules g := by cases g <;> rfl
    rw [own, own]; unfold onceFraming; rw [show Tie.halfAt x.files.schedules g = Tie.halfAt y.files.schedules g by cases g <;> exact k.1]
  refine under_congr z.1 (by cases g <;> exact z.2.1) (by cases g <;> exact z.2.2.1) ?_
  cases g <;> exact congrArg (fun a : VerifiableInference.DeterministicOracleAlgorithm Bytes => [a.evaluate h].filter (· ≠ [])) once

theorem made_same (some : (x.part.isSome ∧ x.modelPart.isSome) ∧ y.part.isSome ∧ y.modelPart.isSome) :
    (x.frame = y.frame → (madeOf x h).1 = (madeOf y h).1 ∧ (x.oneTime = y.oneTime → (madeOf x h).2.2.1 = (madeOf y h).2.2.1)) ∧
    (x.safeguardFrame = y.safeguardFrame → (madeOf x h).2.1 = (madeOf y h).2.1 ∧ (x.safeguardOneTime = y.safeguardOneTime → (madeOf x h).2.2.2 = (madeOf y h).2.2.2)) := by
  obtain ⟨a, p⟩ := Option.isSome_iff_exists.1 some.1.1; obtain ⟨b, q⟩ := Option.isSome_iff_exists.1 some.1.2
  obtain ⟨a', p'⟩ := Option.isSome_iff_exists.1 some.2.1; obtain ⟨b', q'⟩ := Option.isSome_iff_exists.1 some.2.2
  refine ⟨fun e => ⟨?_, fun e' => congrArg (·.evaluate h) (first_made inj u v h false e e')⟩, fun e => ⟨?_, fun e' => congrArg (·.evaluate h) (first_made inj u v h true e e')⟩⟩
  · have r := read_same inj u v false e
    have s := u.model _ q
    rw [e] at s
    simp only [madeOf, q, q', text_only inj s (v.model _ q'), framing_congr r]
  · have s := u.part _ p
    rw [e] at s
    simp only [madeOf, guardFraming, p, p', text_only inj s (v.part _ p'), read_same inj u v true e]
end

theorem maker (pp : SeparatedParameters flashProveChecker flashProveTranslator) : ∃ A : DeterministicAlgorithm DomainSeparators,
    (A.toRandomized.QueryBound (2 ^ 12) ∧ ∀ hash, ({ pp with separators := A.evaluate hash } : SeparatedParameters _ flashProveTranslator).separatorsPass.evaluate hash = true) ∧
    ∃ y : Picked, (y.part.isSome ∧ y.modelPart.isSome) ∧
      (y.frame, y.safeguardFrame, y.oneTime, y.safeguardOneTime) = (pp.separators.label, pp.separators.label', pp.separators.proofLabel, pp.separators.proofLabel') ∧
      (checkSeparators pp.description pp.separators 0 = pure false ∨ (checkSeparators pp.description pp.separators 0).toSrc = Once.tie y) ∧
      ∀ h, let z := A.evaluate h; (z.label, z.label', z.proofLabel, z.proofLabel') = madeOf y h := by
  obtain ⟨V, c, n⟩ := chosen_of pp
  have alike := checked pp
  obtain ⟨-, -, ⟨-, yes, -⟩, -⟩ := check_gives pp.passes
  replace yes := (of_decide_eq_true yes).2.2
  obtain ⟨⟨spec, par, ⟨version, last, raw, data⟩, passes⟩, labels⟩ := pp
  obtain rfl : V.last = last := c.is.1
  have read := Is.read c.is
  obtain ⟨key, -, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 yes 0 (List.mem_finRange _))
  obtain ⟨text, has, k⟩ := (Option.any_eq_true ..).1 (of_decide_eq_true k).2
  replace has : (raw 0).statement = some text := has
  obtain ⟨A, e⟩ := toSrc_onto (roomsRead read alike).onceSealing
  have result h : (A >>= fun b => pure (framingOfSeal V b)).evaluate h = framingOfSeal V ((roomsRead read alike).onceSealing.evaluate h) := by
    rw [DeterministicAlgorithm.evaluate_bind, ← e, DeterministicAlgorithm.evaluate_toSrc]; rfl
  refine ⟨A >>= fun b => pure (framingOfSeal V b), ⟨?_, fun h => ?_⟩, pickedOf read labels 0, ⟨?_, ?_⟩, rfl, ?_, fun h => ?_⟩
  · have : (A >>= fun b => pure (framingOfSeal V b)).toRandomized = A.toRandomized >>= fun b => pure (framingOfSeal V b) := by
      clear e result
      induction A with
      | done => rfl
      | query i n ih => exact congrArg (RandomizedAlgorithm.query i) (funext ih)
    rw [this]
    refine Keys.bound_before (Keys.bound_mono (m := 138 + 65 * (V.last + 1)) ?_ (by have := V.few; omega)) fun _ => Keys.bound_pure _ _
    rw [← RandomizedAlgorithm.queryBound_toSrc, DeterministicAlgorithm.toSrc_toRandomized, e]
    exact sealing_count (roomsRead read alike)
  · unfold SeparatedParameters.separatorsPass
    dsimp only at n ⊢
    rw [n, result]
    exact pass_of read _ c (sealed_ties read alike h)
  · rw [show (pickedOf read labels 0).part = _ from part_eq (read 0).1, show (pickedOf read labels 0).statement = _ from has]; rfl
  · rw [show (pickedOf read labels 0).modelPart = _ from modelPart_eq (read 0).1, show (pickedOf read labels 0).statement = _ from has]; rfl
  · exact (check_src read labels c 0).imp_right fun ⟨j, z, e⟩ => by cases (Fin.ext z : j = 0); exact e
  · rw [result]
    simp only [framingOfSeal, Rooms.Read.onceSealing, Statements.Src.evaluate_bind, Statements.Src.evaluate_pure]; rfl

theorem _root_.Proved.separatorsCanAgree : delta% Statements.Goal.separatorsCanAgree := by
  choose A fine y some own src made using maker
  refine ⟨A, fine, ?_⟩
  rintro pp pp' ⟨h₀, u, v, inj⟩ h
  obtain ⟨H, inj, p, q⟩ := log_of inj
  dsimp only at u v p q
  obtain e | e := src pp; · exact absurd u (by erw [e]; nofun)
  obtain e' | e' := src pp'; · exact absurd v (by erw [e']; nofun)
  rw [← DeterministicAlgorithm.evaluate_toSrc] at u v
  erw [e] at u p; erw [e'] at v q
  have k := made_same inj (holds p u) (holds q v) h ⟨some pp, some pp'⟩
  have a := own pp; have b := own pp'
  simp only [Prod.mk.injEq] at a b
  rw [← made pp h, ← made pp' h, a.1, a.2.1, a.2.2.1, a.2.2.2, b.1, b.2.1, b.2.2.1, b.2.2.2] at k
  exact k

end Proofs.Extra.Labels
