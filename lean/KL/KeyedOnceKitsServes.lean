-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceKitsServes.lean: completeness with links for kits at their one-time indexes, where the verifiers hold these indexes. After KL/KeyedKitsTaggedServes. -/
import KL.KeyedOnceKitsRoom
import KL.KeyedOnceKitsSteps
noncomputable section
namespace KL.Keyed.Beside
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Completeness renewing)
variable {J : Final.Beside} (rule : Rule J) (made : J.Made)
theorem onceOpens : Kits.Opens (rule.onceProvider made) := fun w s _ h => ⟨(onceCoins rule 0 _ w s _ h).1, fun _ => (onceCoins rule _ _ w s _ h).2⟩
theorem onceFirstSlot : Kits.FirstSlot (rule.onceProvider made) := fun w s kit => onceFirst rule kit _ w s
set_option maxHeartbeats 800000 in
theorem onceStarts : Kits.Starts (rule.onceProvider made) (J.site · |>.budget) J.masters (rule.onceOutset made) := fun w s h => by
  let N kit := Final.Beside.namesTagged (Final.Beside.stamped J.own made) kit
  let out kit r := let staff := (J.site kit).provider.toStaff
    ((Cards.Rooms.sideUnder (rule.routines w s kit).tagged staff.someTagged (w.1 kit, s.1 kit) (N kit)).release staff.someTagged (w.1 kit, s.1 kit) r).evaluate h
  have k ν := Star.each_map (h := h) (h' := h) (f := fun kit => (rule.onceAt kit (made kit)).sample.bind fun own => .done ((J.site kit).provider.troupe.written J.size (ν ∘ J.master kit) own)) (g := (rule.onceOutset made w s · ν))
    (fun kit r => ((out kit r).1, (out kit r).2, [], none, r, [])) fun kit => by
      simp only [Rule.onceOutset, Compiler.Kits.outset, Ride.run_bind, Ride.run_step, PMF.pure_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun r => (ManyProofsKit.run_done ..).trans (Eq.trans (by computes) ((congrArg (PMF.map _) (ManyProofsKit.run_done ..)).trans (PMF.pure_map ..)).symm))
  refine (congrArg (PMF.map _) (Ride.run_bind ..)).trans (.trans ?_ (congrArg (PMF.map _) (Ride.run_bind ..)).symm)
  rw [PMF.map_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ν => (congrArg (PMF.map _) ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) (k ν)))).trans ?_)
  refine ((PMF.map_bind ..).trans (PMF.bind_map ..)).trans (congrArg (PMF.bind _) (funext fun r => (PMF.pure_map ..).trans (congrArg PMF.pure ?_)))
  exact Prod.ext (funext fun kit => (namedReleased rule kit (N kit) w s (r kit) h).1) (Prod.ext (funext fun kit => (namedReleased rule kit (N kit) w s (r kit) h).2) rfl)
open Final.Beside.Proof in
set_option maxHeartbeats 800000 in
theorem oneIdUnder (formed : J.Formed) {x : J.Secrets} (routines : Final.Beside.Routines x) (fit : routines.Fit) (bytes h) : ∀ a ∈ ((routines.besideTagged bytes).start.run h).support, Final.Beside.OneId a.2.1 := by
  let tables := adopting routines fit
  refine (congrArg (fun S : Service (tagged J).wholeFace => ∀ a ∈ (S.start.run h).support, Final.Beside.OneId a.2.1) (sameTagged routines bytes fit)).mpr fun z m => ?_
  obtain ⟨ν, d, u⟩ := Ride.mem_bind m
  obtain ⟨y, u', rfl⟩ := Ride.mem_map_run u
  have m := Star.mem_each u'
  rw [← taggedMastersUnder tables bytes formed fun i : Fin (J.last + 1) => (Final.Beside.staff tables i).blank] at d
  exact (Fleet.begins _ ((taggedReady tables formed).named (framedTagged tables bytes)) (Fleet.Tied.named (F := Final.Beside.taggedFleet tables) (tied (tiedAdopting routines fit))) h ν d y m).2
set_option maxHeartbeats 800000 in
theorem ownStart (w s kit) {h ν y} (d : ν ∈ (J.masters.run h).support) (m : y ∈ ((rule.onceOutset made w s kit ν).run h).support) :
    y ∈ (((((rule.routines w s).taggedPartsUnder (Final.Beside.stamped J.own made) kit).node (J.site kit).budget).service (Final.Beside.secrets s.1 w kit)).start.run h).support := by
  let routines := rule.routines w s; let bytes := Final.Beside.stamped J.own made
  obtain ⟨r, u, v⟩ := Ride.mem_bind m
  have own := Troupe.written_drawn (C := (routines kit).tagged.best.named (Final.Beside.namesTagged bytes kit)) (trees := 2 ^ 26) h (ν ∘ J.master kit) r
    (Pair.passes_named _ _ (Final.Rooms.Proof.steady (J.site kit).provider.toStaff).1.1.one.base.1.passes) (by norm_num) (fun | false => Proof.drawn d kit false | true => Proof.drawn d kit true) u
  rw [← Final.Beside.outset_own]; exact into_bind own v
set_option maxHeartbeats 800000 in
theorem onceBegins (formed : J.Formed) : Kits.Begins (rule.onceProvider made) (J.site · |>.budget) J.masters (rule.onceOutset made) := fun w s h ν d y m => by
  let routines := rule.routines w s; let bytes := Final.Beside.stamped J.own made
  obtain ⟨id, one⟩ := (congrArg (fun S : Service (tagged J).wholeFace => ∀ a ∈ (S.start.run h).support, Final.Beside.OneId a.2.1) (rule.onceWhole_isBeside made w s)).mpr (oneIdUnder formed routines (rule.fit w s) bytes h) _ (into_bind d (into_bind (Compiler.Kits.into_each m) ((PMF.mem_support_pure_iff ..).2 rfl)))
  have guard kit : ((y kit).2.1.headD CodeToy.Argument.noFiles).safeguardCommitment = id (J.guardOf kit).succ := by
    have := (one kit).2; dsimp only at this
    generalize (y kit).2.1 = l at this ⊢
    cases l; · cases this
    exact (List.cons.inj this).1
  exact fun kit => ⟨ownStart rule made w s kit d (m kit), (one kit).1.trans (one 0).1.symm, (guard kit).trans (.trans (congrArg (fun j => id (Fin.succ j)) (J.keeps _).symm) (guard _).symm)⟩
/-- The coins also open where the indexes are held. -/
theorem heldOpens {K : Kits} {Y : K.Outers} {made : Y.Made} {P : K.Provider} (opens : Kits.Opens P) : Kits.Opens (Y.heldBy made P) := fun w s r h =>
  have same {N A} [DecidableEq N] (D) (p : Committed N A) s w r : p.commit s w r = (Paths.Direct.part D p).commit s w r := (Once.Proof.commit_eq (p := p) (D := D) rfl .rfl).symm
  ⟨(opens w s r h).1.trans (congrArg _ (same ..)), fun j => ((opens w s r h).2 j).trans (congrArg _ (same ..))⟩
set_option maxHeartbeats 800000 in
/-- **Completeness with links where the one-time indexes are held**, with error 0, for every rule. -/
theorem onceComplete [Lifetime] (formed : J.FormedOnce) {Key : Type} (key : Key → (tagged J).Place × ℕ) {links N turns}
    (within : ∀ kit, links ≤ (J.site kit).budget.links ∧ N ≤ (J.site kit).budget.batches) (some : 1 ≤ N) (few : turns ≤ Lifetime.turns) :
    Completeness (taggedRelation J key).withLinks (Kits.linking ((outers J).heldBy made (rule.onceProvider made)) key).argument (renewing links N turns) 0 := by
  let own w s kit := Final.Rooms.Proof.adopting (rule.routines w s kit)
  have F : J.Formed := fun kit => (formed kit).1
  have fits w s kit (m : J.Tagged kit) l (total : ¬(J.site kit).provider.first m.1) (takes : ((J.sets kit).setup m.1).Admitted m.2.1 l) : (own w s kit).tagged.Fits (w.1 kit, s.1 kit) m l :=
    (Final.Keyed.Proof.fits (F kit) ..).2 (Final.Rooms.Proof.fitted (own w s kit) ⟨m.1, m.2.1⟩ _ _ (absurd · total) takes)
  refine Kits.completeness (K := (outers J).held made) (provider := (outers J).heldBy made (rule.onceProvider made)) (budget := (J.site · |>.budget)) (draw := J.masters) (outset := rule.onceOutset made)
    (admits := fun w s kit => (own w s kit).tagged.Fits (w.1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (onceStarts rule made) (onceBegins rule made F) (heldOpens (onceOpens rule made)) (onceFirstSlot rule made)
    (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, some.trans (within kit).2⟩) (fun w s kit => ?_) (fun name w s request right takes => ?_) fun w s kit => onceServes rule kit (made kit) (formed kit) w s _ _
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, fits w s kit _ _ (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1 (OneSetup.Proof.idle _)⟩
  · exact ⟨fits w s _ _ _ takes.1 takes.2, right.1, right.1.1, fun bits e b is => (Final.Proof.oneVerdict _ _ _ right.1.1).unique is (right.2 bits e)⟩
end KL.Keyed.Beside
