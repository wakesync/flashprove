-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.LiftDrafts
import Proofs.Extra.LiftScript

/-! Openings at an ask and packages that are shown later, after given answers. -/

set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.At
open VerifiableInference FlashProve FlashProve.Compiler Prob Function Posting ServiceSimulator.Opens
open FlashProve.Compiler.Star (Program)
open Later
local notation "Batch" => VerifiableInference.Batch
variable {I : Interface} {α A B D N Y C : Type} {T : Table} {ε : ℝ≥0∞} {s : Service I} {S : Hash → ServiceSimulator I A B} {leak : Batch I.Mode → PMF (A × B)} {limits : Limits I.Mode}
  {ask : I.Ask} {piece : I.Part → ℕ → Option Y} {bit : B → ℕ → C} {most : ℕ}

theorem Under.next {a p q : Hash → PMF α} {δ} (k : Under T a p ε) (near : ∀ h E, (p h).toOuterMeasure E ≤ (q h).toOuterMeasure E + δ) : Under T a q (ε + δ) := fun E => by
  rw [add_comm ε, ← add_assoc, ← mean_const T δ, ← mean_add measurable_const]
  exact (k E).trans (add_le_add (MeasureTheory.lintegral_mono fun h => near _ E) le_rfl)

theorem Near.fewer {W admits} (k : Near T W S leak limits ε) (le : ∀ m l, admits m l → limits.admits m l) : Near T W S leak { limits with admits } ε := fun run =>
  k ⟨run.scheduler, run.adversary, run.batchCount, fun v b m => le _ _ (run.fits v b m), run.bounded, run.few⟩

theorem unseated_ideal {S : ServiceSimulator I A B} (opens : S.Opens Y C) {limits leak} (run : Run (I.withBits Y) limits) : run.ideal (core (fun _ => none) opens most).perAsk leak = run.ideal (unseated opens most).perAsk leak := by
  refine Given.experiment_map ((unseated opens most).perAsk.world leak _) ((core (fun _ => none) opens most).perAsk.world leak _) (Prod.map (planned opens) id) ?_ rfl (fun σ y => ?_) (fun σ b => ?_) (fun σ k a => ?_) ..
  · exact (PMF.map_comp ..).trans (Eq.symm ((PMF.map_comp ..).trans (PMF.map_comp ..)))
  · exact (PMF.map_comp ..).trans (Eq.symm ((PMF.map_comp ..).trans (PMF.map_comp ..)))
  · simp only [ServiceSimulator.world, ServiceSimulator.perAsk, core, unseated, reveal, bind, pure, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.pure_map, comp_def]
    refine congrArg _ (funext fun x => congrArg _ (funext fun y => Eq.trans (congrArg (PMF.bind _) (funext fun z => ?_)) (PMF.bind_const ..)))
    have (l : List ℕ) (τ : S.State) : l.foldl (fun τ _ => τ) τ = τ := by induction l <;> simp_all
    simp [uncovered, ServiceSimulator.Opens.fresh, planned, this, List.mapIdx_concat]
  · obtain ⟨σ, l⟩ := σ
    simp only [ServiceSimulator.world, Prod.map_apply, id]
    cases l[k]?; · exact Eq.symm (PMF.pure_map ..)
    exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (Eq.symm ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans (PMF.map_comp ..)))))

open Bits in
theorem Near.bits (g : ∀ h, Shut ask piece bit most (S h)) (room : limits.batches ≤ limits.parts) (zk : Near T s.world S leak limits ε) (parts) :
    Near T (s.withBits ask piece fun _ => none).world (fun h => (unseated (g h).opens most).perAsk) (bitsLeak (fun _ => []) bit leak) { limits with parts }
      (ε + (limits.queries + limits.batches * (most + most) : ℕ) * ((limits.batches * (most + most) : ℕ) * (1 / 256 ^ 32))) := fun run => by
  let seat (_ : I.Package) : Option ℕ := none
  have few : run.batchCount ≤ limits.batches := run.few
  have a := zk.viaTree (fun c u => Bits.whole ask piece seat run.scheduler (run.adversary c u) run.batchCount { commitment := c, published := u } []) few fun c u =>
    (whole_ok ask piece seat run.fits _ _ _ [] _ _ _ (run.bounded c u)).imp_right (·.mono le_rfl (few.trans room))
  let root c u := bySets seat run.scheduler (run.adversary c u) run.batchCount { commitment := c, published := u } 0
  have e₁ : (s.world.start >>= fun y => (Bits.whole ask piece seat run.scheduler (run.adversary y.1 y.2.1) run.batchCount { commitment := y.1, published := y.2.1 } []).out s.world run.batchCount y.2.2) =
      (s.withBits ask piece seat).world.experiment run.scheduler run.adversary run.batchCount := by simp only [whole_real]; exact Eq.symm (Ride.assoc ..)
  rw [e₁] at a
  refine a.near fun h => ?_
  have b := (ajar (g h) leak run.batchCount).near hit_rare (fun a => Twin.drawBytes_le fun s u s' v _ _ => u.trans v.symm) (scheduler root) (D := fun c u => (root c u).erase) fun c u => bySets_ok seat _ _ _ _ _ _ (run.bounded c u)
  have c : statisticalDistance (eventProbability ((keeping ask piece ((S h).world leak run.batchCount)).start >>= fun y => (root y.1 y.2.1).out _ run.batchCount y.2.2))
      (eventProbability ((revealing (g h) leak run.batchCount).start >>= fun y => (root y.1 y.2.1).out _ run.batchCount y.2.2)) ≤ (limits.queries + run.batchCount * (most + most) : ℕ) * ((run.batchCount * (most + most) : ℕ) * (1 / 256 ^ 32)) := nearViaTree b
  have e₂ : (((S h).world leak run.batchCount).start >>= fun y => (Bits.whole ask piece seat run.scheduler (run.adversary y.1 y.2.1) run.batchCount { commitment := y.1, published := y.2.1 } []).out ((S h).world leak run.batchCount) run.batchCount y.2.2) =
      ((keeping ask piece ((S h).world leak run.batchCount)).start >>= fun y => (root y.1 y.2.1).out _ run.batchCount y.2.2) := by simp only [whole_ideal]; exact Eq.symm (PMF.bind_map ..)
  have e₃ : ((revealing (g h) leak run.batchCount).start >>= fun y => (root y.1 y.2.1).out _ run.batchCount y.2.2) = run.ideal (core seat (g h).opens most).perAsk (bitsLeak (fun _ => []) bit leak) :=
    (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun y => (bySets_ideal (g h) leak _ (fun _ _ _ => trivial) _ _ _ (_, [], _) [] rfl).symm)))))
  rw [e₃, ← e₂, unseated_ideal] at c
  exact c.trans (by gcongr)

/-- The error for packages that are made late. -/
def lateError (q t : ℕ) : ℝ≥0∞ := (q + 2 * (t * 2 ^ 32) : ℕ) * ((t * 2 ^ 32 : ℕ) * (1 / 2 ^ 319))

theorem Near.later {O : ∀ h, Opening (S h) N D} {join} (g : ∀ h, Good (O h) join) {now : Batch I.Mode → N} {check : Batch I.Mode → B} {own : Batch I.Mode → ClientRequest → D} (zk : Near T s.world S leak limits ε)
    (fits : ∀ b : Batch I.Mode, limits.admits b.mode (b.members.map (·.1)) → b.members.length ≤ 2 ^ 32 ∧ leak (everyone b) = PMF.pure (join b.mode (now b) (b.members.map (own b ·.1)), check b)) :
    Near T s.later.world (fun h => (O h).late.byAsk) (fun b => PMF.pure (now b, b.toldAt check own)) limits (ε + lateError limits.queries limits.batches) := fun run => by
  have a := zk.viaTree (fun c p => build run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p } []) run.few fun c p =>
    build_ok (P := fun b => limits.admits b.mode (b.members.map (·.1))) (fun v b m => everyone_members b ▸ run.fits v b m) _ run.batchCount { commitment := c, published := p } [] _ _ _ (run.bounded c p)
  have real : s.later.world.experiment run.scheduler run.adversary run.batchCount = _ := (Ride.assoc ..).trans (congrArg (RandomizedOracleAlgorithm.bind _) (funext fun y => (build_real s ..).symm))
  rw [real]
  refine a.next fun h E => ?_
  refine (congrArg (pr · E) (PMF.bind_map ..)).trans_le (le_of_le_of_eq ?_ (congrArg (pr · E + _) ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm)
  rw [show ∀ p, pr p E = _ from (Ride.event_eq · E), show ∀ p, pr p E = _ from (Ride.event_eq · E), expect_bind, expect_bind]
  have few := run.few
  refine Later.more fun y _ => le_trans ?_ ((Later.steps (g h) (all := limits.batches * 2 ^ 32) (count := run.batchCount) (F := E.indicator 1) (fun v => Set.indicator_le_self' (fun _ _ => zero_le_one) v) (fun v b m => fits b (run.fits v b m)) _ run.batchCount { commitment := y.1, published := y.2.1 } _ _ _ [] (y.2.2, [], fun _ => none) [] (run.bounded y.1 y.2.1)
    ⟨rfl, nofun, nofun⟩ (by simp only [List.length_nil]; omega)).trans (add_le_add le_rfl ?_))
  · rw [draws, expect_pure]; exact le_iSup₂_of_le (y.2.2, []) ⟨(g h).start _, rfl, nofun, nofun⟩ le_rfl
  exact mul_le_mul_left (Nat.cast_le.2 (by simp only [List.length_nil]; omega)) _

variable {G : Program I A B} {join : I.Mode → List D → A} (o : Shower ask piece bit most G join)

/-- It makes a package or an opening at the first ask. -/
def Shower.program : Program (I.withBits Y).later Unit (C ⊕ Option (ClientRequest × D)) where
  State := Kept (G.at default) Y × List (ℕ → ClientRequest × D → Bytes × Bytes → I.Package × o.Mark) × (ℕ × ℕ → Option (I.Package × Option Y))
  laid σ := G.laid σ.1.1
  start := G.start.bind fun x => .done (x.1, x.2.1, (x.2.2, [], fun _ _ => none), [], fun _ => none)
  batch σ m _ _ := (o.draft σ.1.1 m).bind fun z => .done (z.1, fun _ => (), (z.2.2, List.append σ.1.2.1 [z.2.2], σ.1.2.2), σ.2.1 ++ [z.2.1], σ.2.2)
  part σ t
    | .inl slot, .inl bits => (drawList most 32).bind fun z => let τ := uncovered most (planned (S := G.at default) o.opens σ.1) t (fun other => if other = slot then some bits else none) z
      .done ((τ.2.2 t slot).map .inl, (τ.1, σ.1.2.1, τ.2.2), σ.2)
    | .inr number, .inr (some told) => (σ.2.2 (t, number)).elim (σ.2.1[t]?.elim (.done (none, σ)) fun seat => (drawBytes 40).bind fun a => (drawBytes 40).bind fun b => let x := seat number told (a, b)
        .done (some (.inr (told.1, x.1, none)), (o.lay σ.1.1 x.2, σ.1.2), σ.2.1, update σ.2.2 (t, number) (some (x.1, none)))) fun package => .done (some (.inr (told.1, package)), σ)
    | _, _ => .done (none, σ)

def Shower.late (h : Hash) := ((o.toDrafts.at h).unseated o.opens most).perAsk.late.byAsk
/-- What an ask tells. -/
def Fit (a : ℕ ⊕ ℕ) (told : ℕ ⊕ ℕ → (ℕ → C) ⊕ Option (ClientRequest × D)) (b : C ⊕ Option (ClientRequest × D)) : Prop :=
  a.elim (fun slot => ∃ bits, told a = .inl bits ∧ b = .inl (bits slot)) fun _ => ∃ z, told a = .inr (some z) ∧ b = .inr (some z)

theorem Shower.mimics (h) : ∃ f, Script.Mimics o.program h (o.late h) Fit f := by
  refine ⟨fun σ => (σ.1, σ.2.1.map fun z i u => (salts.map (z i u)).map (Prod.map (·, none) id), σ.2.2), fun n => ?_, fun σ y => ?_, fun σ μ l => ?_, ?_⟩
  · exact (PMF.map_comp ..).trans (Eq.symm ((congrArg (PMF.map _) (Ride.run_map ..)).trans (PMF.map_comp ..)))
  · exact (PMF.map_comp ..).trans (PMF.pure_map ..)
  · refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (Eq.symm ((congrArg (PMF.map _) (Ride.run_map ..)).trans ((PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun z => ?_))))))
    simp only [comp, List.map_append]; rfl
  rintro σ t (slot | number) told _ ⟨z, e, rfl⟩
  · refine (congrArg (Opening.late _ |>.part _ t _) e).trans ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans (Eq.symm ((congrArg (PMF.map _) (Ride.run_map ..)).trans ((PMF.map_comp ..).trans ?_)))))
    rw [Ride.run_quiet h (fun _ _ => false) _ (Twin2.drawList_quiet ..)]; rfl
  refine (congrArg (Opening.late _ |>.part _ t _) e).trans ?_
  simp only [Opening.late, Shower.program, List.getElem?_map]
  cases σ.2.2 (t, number); swap; · exact Eq.symm (PMF.pure_map ..)
  cases σ.2.1[t]?; · exact Eq.symm (PMF.pure_map ..)
  simp only [Option.elim, Option.map_some, salts, Ride.run_bind, Ride.run_quiet h (fun _ _ => false) _ (Twin2.drawBytes_quiet _), RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.map_comp, PMF.pure_map]
  rfl

/-- **From all clients at once and all openings, to each at an ask.** -/
theorem Near.late {check : Batch I.Mode → B} {own : Batch I.Mode → ClientRequest → D} (zk : Near T s.world G.at leak limits ε) (room : limits.batches ≤ limits.parts)
    (told : ∀ b : Batch I.Mode, limits.admits b.mode (b.members.map (·.1)) → b.members.length ≤ 2 ^ 32 ∧ leak (everyone b) = PMF.pure (join b.mode (b.members.map (own b ·.1)), check b)) (parts) :
    Near T (s.withBits ask piece fun _ => none).later.world o.late (fun b => PMF.pure ((), b.toldAt (fun b => bit (check b)) own)) { limits with parts }
      (ε + (limits.queries + limits.batches * (most + most) : ℕ) * ((limits.batches * (most + most) : ℕ) * (1 / 256 ^ 32)) + lateError limits.queries limits.batches) := by
  choose u e using o.sealed
  choose v fits using o.good
  have a := zk.bits u room parts
  simp only [e] at a
  exact a.later (now := fun _ => ()) (fun h => ((v h).unseated (fits h)).perAsk) fun b m => (told b m).imp_right fun e => (congrArg (PMF.map _) e).trans ((PMF.pure_map ..).trans (by simp))

end Proofs.Core.At
