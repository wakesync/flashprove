-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Private
import Proofs.Joint.Seats

open scoped Proofs.Conditions

/-! Servers with the same public part take the same seat, with other tables. -/

set_option backward.isDefEq.respectTransparency false
set_option smartUnfolding false
noncomputable section
namespace Proofs.Joint
open Statements Proofs.Prover Proofs.Sites HashCore.F128
open KL.Final (Chair HallBy HallsBy FloorBy JoinedBy)
attribute [local irreducible] FlashProve.Compiler.withSalts drawSalts

variable {n : ℕ} {V : Installation n} {c : Fin (V.coServices.last + 1)} {i : V.Server}

section
variable {kinds} {rooms : KL.Final.Rooms kinds} {b : VerifiableInference.LinkBudget} {P : rooms.Staff} (P₀ : rooms.Staff)

abbrev tablesOf (P : rooms.Staff) (b) : (KL.Final.Site.mk rooms P.asAsked b).member.Tables := ⟨(P.tables, P.fill), P.meets, fun _ _ _ _ _ => .inl rfl⟩

set_option maxHeartbeats 2000000 in
theorem Seated.sealed {bytes} (k : Seated V c i (.sealed ⟨rooms, P.asAsked, b⟩ bytes) (tablesOf P b))
    (same : P₀.plans = P.plans ∧ P₀.first = P.first ∧ P₀.somePlaces = P.somePlaces) :
    ∃ T, ∃ k' : Seated V c i (.sealed ⟨rooms, P₀.asAsked, b⟩ bytes) T, k'.μ = k.μ := by
  obtain ⟨X, f, ok, W, meets, fill, ends, places⟩ := P₀
  obtain ⟨rfl, rfl, rfl⟩ : X = P.plans ∧ f = P.first ∧ places = P.somePlaces := same
  refine ⟨⟨(P.tables, P.fill), P.meets, fun _ _ _ _ _ => .inl rfl⟩, ⟨k.μ, fun a b => let D := k.adder a b; ⟨D.add, D.more, D.noted, D.shows, D.now⟩, k.more, k.formed, k.index, k.x, k.Good, k.stands, k.fit, k.papers, k.plans, k.budget, k.frame, k.small, k.size,
    k.renews, k.apart, k.rows, k.quiet, k.start, fun j e E σ κ => ?_⟩, rfl⟩
  obtain ⟨⟨_, _, _, _, t⟩, x, G, u, v, w⟩ := k.ties j e E σ κ
  exact ⟨.mk _ _ _ _ t, x, G, u, v, w⟩
end

set_option maxHeartbeats 2000000 in
theorem Seated.judge {J : KL.Final.Judge} {P : J.Provider} {b r y} (k : Seated V c i (.judge J P b r y) ⟨P.tables, P.meets, rfl, rfl⟩) (P₀ : J.Provider) (r₀)
    (same : P₀.plans = P.plans) : ∃ T, ∃ k' : Seated V c i (.judge J P₀ b r₀ y) T, k'.μ = k.μ := by
  obtain ⟨X, ok, W, meets, admits, verdicts⟩ := P₀
  obtain rfl : X = P.plans := same
  refine ⟨⟨P.tables, P.meets, P.admits.trans admits.symm, P.verdicts.trans verdicts.symm⟩, ⟨k.μ, fun a b => let D := k.adder a b; ⟨D.add, D.more, D.noted, D.shows, D.now⟩, k.more, k.formed, k.index, k.x, k.Good, k.stands, k.fit, k.papers, k.plans, k.budget, k.frame,
    k.small, k.size, k.renews, k.apart, k.rows, k.quiet, k.start, fun j e E σ κ => ?_⟩, rfl⟩
  obtain ⟨⟨⟩, -⟩ := k.ties j e E σ κ

theorem staffed_at (S : CoService) (T : Tables S.verifierDescription) (witnesses : T.AllWitnesses S.proverDescription.contents S.proverDescription.Fits) (some : Nonempty S.verifierDescription.iop.Weights) (places) :
    ∃ s : Staffed S T, places = s.staff.somePlaces :=
  let ⟨s⟩ := staffed S T witnesses some
  ⟨⟨{ s.staff with somePlaces := places }, ⟨s.of.plans, s.of.once, s.of.batch, s.of.settled, s.of.met⟩, s.first⟩, rfl⟩

/-- Under any other rest, the server takes the same seat and reads placements alike. -/
def Seated.Shared {s T} (k₀ : Seated V c i s T) : Prop := ∀ p c', (redo V p).Secrets → ∃ T', ∃ k : Seated (redo V p) c' i s T', k.μ = k₀.μ

set_option maxHeartbeats 2000000 in
variable (V c) in
theorem shared_seat [V.Total] (i) (some : V.Secrets) : ∃ s T, ∃ k₀ : Seated V c i s T, k₀.Shared := by
  obtain k | j := i
  · obtain ⟨s₀⟩ := staffed _ _ (V.coServices.areWitnesses c k) ⟨(some.coServices.own k).1⟩
    have other (p c') (y : (redo V p).Secrets) : ∃ s : Staffed ((redo V p).coServices.member k) ((redo V p).coServices.tables c' k),
        s₀.staff.plans = s.staff.plans ∧ s₀.staff.first = s.staff.first ∧ s₀.staff.somePlaces = s.staff.somePlaces :=
      (staffed_at _ _ (p.areWitnesses c' k) ⟨(y.coServices.own k).1⟩ s₀.staff.somePlaces).imp
        fun s e => ⟨s₀.of.plans.trans s.of.plans.symm, s₀.first.trans s.first.symm, e⟩
    · refine ⟨_, _, sealedSeated V c k s₀, fun p c' y => ?_⟩
      obtain ⟨s, same⟩ := other p c' y
      exact Seated.sealed (P := s.staff) s₀.staff (sealedSeated (redo V p) c' k s) same
  · obtain ⟨_, A₀⟩ := Judges.tables_exist _ (V.witnesses j c)
    refine ⟨_, _, judgeSeated V c j A₀, fun p c' _ => ?_⟩
    obtain ⟨_, A⟩ := Judges.tables_exist _ (p.witnesses j c')
    exact Seated.judge (P := JointJudge.provider A) (judgeSeated (redo V p) c' j A) (JointJudge.provider A₀) _ ((V.judge j).same c)

/-- The same, with the reading of placements written as given. -/
abbrev Seated.reading {s T} (k : Seated V c i s T) (μ) (e : k.μ = μ) : Seated V c i s T :=
  { k with μ, adder := e ▸ k.adder, more := by subst e; exact k.more, stands := by subst e; exact k.stands, fit := by subst e; exact k.fit, start := by subst e; exact k.start }

end Proofs.Joint
