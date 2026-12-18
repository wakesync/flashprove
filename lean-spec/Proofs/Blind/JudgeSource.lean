-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Kernel
import Proofs.Blind.Steps
import Proofs.Judges.Source

/-! A judge's provers in the implementation, simulated from any other tables for the same plans. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical Proofs.Blind.Kernel
namespace Proofs.Blind.OfJudge
open KL KL.Klv KL.Final KL.Spun FlashProve FlashProve.Compiler VerifiableInference Proofs.Judges.Source Proofs.Prover Proofs.Blind.Sharp

/-- Sharp.spun_plain, from less. -/
theorem plain_of {S : Spun HashCore.F128.p128} {H W₀ W certs tails trees} (first) (yes : S.passes) (one : S.Settled) (h : S.Planned H W certs tails) (m₀ : S.Meets H W₀)
    (big : S.forest ≤ trees) (k q parts x) :
    Both ((S.dressed H W₀ first trees).simulator ·) ((S.dressed H W first trees).service x) (S.tells W x) ⟨W.admits, k, q, parts⟩ (S.leakError H (up tails.count) k) := by
  have rare W m := S.seldom H W S.bareKinds id id first yes h.plans one m h.hopes h.overflow
  have form W m := (laidHides first trees yes h.plans m (rare W m) (sizes := S.toPair.sizes) h.sizes.1 ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩ big).2
  exact both_of_joint (spun_joint yes h.plans m₀ h.meets (rare _ m₀) (rare _ h.meets) h.sizes.1 big) (form _ m₀) (form _ h.meets) rfl rfl k q parts x trivial

section
variable (judge : Final.Judge)
abbrev making := judge.outer.make.asExperimentStep
abbrev ruledMaking := (judge.outer.make.underRule endRule).asExperimentStep
abbrev sealAt (m : Stamps) := judge.kernel.sealingAt (judge.stamped m) judge.schedules.describe.length judge.schedules.indexFrame
abbrev indexAt (m : Stamps) := judge.kernel.indexingAt (judge.stamped m) judge.schedules.describe.length judge.schedules.indexFrame ()
abbrev moreAt (m : Stamps) := Proofs.Keyed.pasting judge.outer judge.kernel.hasIndex m
variable (X : Scrolls) (W₀ : judge.kernel.Witnesses)
abbrev plainSim := (eachAdds (.refl (Unit × Tag)) (sealAt judge) (indexAt judge) (moreAt judge) noStamps).simulator (.after (making judge) fun m T => (side judge X W₀ (judge.stamped m)).simulator T)
abbrev linkSim (budget : LinkBudget) := (eachLinked (.refl (Unit × Tag)) (sealAt judge) (indexAt judge) (moreAt judge) noStamps).simulator
  (.after (making judge) fun m T => ((side judge X W₀ (judge.stamped m)).linkingSimulator (renewals judge X W₀ (judge.stamped m)) T).within budget)
theorem law (h) : (ruledMaking judge).run h = PMF.pure (judge.outer.make.evaluate (Statements.ruledHash h)) :=
  plain_law (S := Unit) (fun _ => judge.outer.make) (fun _ _ => ()) (fun _ => moreAt judge) () h
end

variable {judge : Final.Judge} {X : Scrolls} {W₀ W : judge.kernel.Witnesses} (ok : judge.Planned X)
  (m₀ : judge.kernel.Meets (X.plans judge.schedules.pair) W₀) (m : judge.kernel.Meets (X.plans judge.schedules.pair) W)
  (formed : judge.FormedOnce)
include formed

theorem cheap (y c l) : (moreAt judge y c l).asExperimentStep.QueryBound (2 ^ 49) := pasting_cheap ((Judge.Proof.cheapOnce formed).2 y) c l

theorem short : Begins (making judge) (ruledMaking judge) (0 + 2 ^ 44) :=
  (plain_short (S := Unit) (make := fun _ => judge.outer.make) (stamped := fun _ _ => ()) (more := fun _ => moreAt judge) (fun _ => (Judge.Proof.cheapOnce formed).1) (fun _ => cheap formed) ()).1

theorem few (y) : ((sealAt judge y).recast (indexAt judge y) (.refl (Unit × Tag)) ℕ).Asks (2 ^ 53) (5 * 2 ^ 47 + 4) :=
  have c := Judge.Proof.cheapAt formed (judge.stamped y)
  asks_mono (Paths.Sealing.asks c.1 c.2) (by norm_num)

include ok m₀ m

attribute [local irreducible] ZeroKnowledgeBy Both
theorem service_cross {n : ℕ} (le : n ≤ X.serves judge.schedules.pair) (q parts x) :
    ZeroKnowledgeBy (I := (shownProofs Unit).also Stamps) (plainSim judge X W₀)
      (.after (I := shownProofs Unit) (ruledMaking judge) fun y => (((side judge X W (judge.stamped y)).service x).recast (adds (sealAt judge y) (indexAt judge y) (.refl _) (moreAt judge y))).underRule endRule)
      (judge.kernel.tells W x) ⟨W.admits, n, q, parts⟩ (keyedBound 0 n (q + 0) (tier judge.schedules.pair)) := by
  have h := plans_honest ok
  obtain ⟨-, small, guess, u, v, start, batch⟩ := honest_plain (S := judge.kernel) h rfl rfl rfl
  have big : judge.kernel.forest ≤ 2 ^ 26 := (Nat.add_le_add_right (Nat.add_le_add u v) 2).trans (by norm_num)
  let H := X.plans judge.schedules.pair
  have bound q : judge.kernel.leakError H (up X.tails.count) n q ≤ linkBound 0 n q (tier judge.schedules.pair) :=
    leak_linked (System.overload_zero (H := H.toPlans) n le) v start small guess u batch q
  have z y := plain_of (S := under judge y) ((), someTag) (under_ok y formed.1).1 (under_ok y formed.1).2.1 (planned_under y ok m formed.1) (planned_under y ok m₀ formed.1).meets big n
    (q + n * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49)) parts x
  exact Both.addsAfter (named := .refl (Unit × Tag)) (leak := fun b => judge.kernel.tells W x ⟨b.mode.1, b.members⟩) (admits' := (W.admits ·.1)) _ _ _ _ (fun _ _ _ => id) (fun _ _ _ => rfl)
    (short formed) (few formed) (cheap formed) fun y => same% ((z (judge.stamped y)).mono bound)

theorem renewals_cross {budget : LinkBudget} (more : honestLinks judge.schedules X)
    (room : budget.links * Scrolls.reads judge.schedules.pair ≤ X.spare judge.schedules.pair) (each : budget.batches ≤ X.serves judge.schedules.pair) (k q parts x) :
    ZeroKnowledgeBy (I := (shownTurns Unit).also Stamps) (linkSim judge X W₀ budget)
      (.after (I := shownTurns Unit) (ruledMaking judge) fun y => ((((side judge X W (judge.stamped y)).linkingService (renewals judge X W (judge.stamped y)) x).within budget).recast
        (addsLinked (sealAt judge y) (indexAt judge y) (.refl _) (moreAt judge y))).underRule endRule) (leakWithLinks (judge.kernel.tells W x))
      (Limits.withLinks ⟨W.admits, k, q, parts⟩) (keyedBound budget.links k (q + 0) (tier judge.schedules.pair)) := by
  have h := plans_honest ok
  obtain ⟨-, -, -, u, v, -⟩ := honest_plain (S := judge.kernel) h rfl rfl rfl
  have big : judge.kernel.forest ≤ 2 ^ 26 := (Nat.add_le_add_right (Nat.add_le_add u v) 2).trans (by norm_num)
  obtain ⟨⟨-, links, hopes, -, r, r'⟩, -⟩ := links_plain (S := judge.kernel) h more rfl rfl rfl each 0 0
  have u' : judge.schedules.pair.atLink.widest ≤ 2 ^ 24 := by
    simp only [honestLinks, Bool.and_eq_true, decide_eq_true_eq] at more
    exact more.2.2.2.1
  have z y := have p := planned_under y ok m formed.1
    spun_links (S := under judge y) ((), someTag) ⟨(under_ok y formed.1).1, (under_ok y formed.1).2.1, p.sizes.1, p.plans, PairLinks.passes_named _ _ links, ⟨_, _, _, p.hopes, Spun.hopes_named hopes y, p.overflow, r, r'⟩, big,
      (Nat.add_le_add_right (Nat.add_le_add u' v) 2).trans (by norm_num)⟩ (planned_under y ok m₀ formed.1).meets p.meets budget room k (q + k * (5 * 2 ^ 47 + 4) + (2 ^ 53 + 2 ^ 49)) parts x
  have bound q := (links_plain (S := judge.kernel) h more rfl rfl rfl each k q).2
  exact Both.linkedAfter (named := .refl (Unit × Tag)) (leak := fun b => judge.kernel.tells W x ⟨b.mode.1, b.members⟩) (told := judge.kernel.tells W x) (admits' := (W.admits ·.1)) (admits := W.admits)
    _ _ _ _ (fun _ _ _ => id) (fun _ _ _ => rfl) (short formed) (few formed) (cheap formed) fun y => same% ((z (judge.stamped y)).mono bound)

end Proofs.Blind.OfJudge
