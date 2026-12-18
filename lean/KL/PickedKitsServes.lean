-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedKitsServes.lean: completeness with links for kits under any bytes, and what indexers and pasting ask. After KL/KeyedOnceKitsServes and KL/KeyedOnceKitsCounts. -/
import KL.PickedKitsRoom
noncomputable section
namespace KL.Picked.Kits
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted
open CommitAndProve.Preprocessing (Completeness renewing)
open Keyed (Request)
open Keyed.Beside (Safeguards namedReleased namedCoins namedFirst)
variable {J : Beside} (bytes : J.Seal) (rule : Keyed.Beside.Rule J)
section
variable (kit : Fin (J.last + 1)) (made : Stamps)
theorem coins (w s r h) : let own := serving bytes rule kit made; let M := modes (bytes.1 kit)
    ((own.releaseModel w r).evaluate h).1 = (M.model.commit M.randomString (w.1 kit) (own.modelCoins w r)).evaluate h ∧
    ((own.releaseSafeguard w s r).evaluate h).1 = ((part (bytes.1 kit)).commit M.randomString (s.1 kit) (own.safeguardCoins w s r)).evaluate h :=
  have k := namedCoins rule kit ((J.sets kit).namesTagged ((J.sets kit).stamped (bytes.1 kit) made)) w s r h
  ⟨.trans (by computes) (k.1.trans (by computes)), .trans (by computes) (k.2.trans (by computes))⟩
theorem within (w s budget) : ((serving bytes rule kit made).service w s).within budget = (Rooms.Proof.adopting (rule.routines w s kit)).bareUnder ((J.sets kit).stamped (bytes.1 kit) made) budget (w.1 kit, s.1 kit) :=
  Eq.trans (by rfl) (Rooms.Keyed.Proof.adoptedUnder _ (rule.routines w s kit) budget)
end
variable (made : J.Made)
theorem opens : Keyed.Kits.Opens (provider bytes rule made) := fun w s _ h => ⟨(coins bytes rule 0 _ w s _ h).1, fun _ => (coins bytes rule _ _ w s _ h).2⟩
theorem firstSlot : Keyed.Kits.FirstSlot (provider bytes rule made) := fun w s kit => namedFirst rule kit _ w s
set_option maxHeartbeats 800000 in
theorem starts : Keyed.Kits.Starts (provider bytes rule made) (J.site · |>.budget) J.masters (outset bytes rule made) := fun w s h => by
  let N kit := Beside.namesTagged (Beside.stamped bytes made) kit
  let out kit r := let staff := (J.site kit).provider.toStaff
    ((Cards.Rooms.sideUnder (rule.routines w s kit).tagged staff.someTagged (w.1 kit, s.1 kit) (N kit)).release staff.someTagged (w.1 kit, s.1 kit) r).evaluate h
  have k ν := Star.each_map (h := h) (h' := h) (f := fun kit => (serving bytes rule kit (made kit)).sample.bind fun own => .done ((J.site kit).provider.troupe.written J.size (ν ∘ J.master kit) own)) (g := (outset bytes rule made w s · ν))
    (fun kit r => ((out kit r).1, (out kit r).2, [], none, r, [])) fun kit => by
      simp only [outset, Compiler.Kits.outset, Ride.run_bind, Ride.run_step, PMF.pure_bind, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun r => (ManyProofsKit.run_done ..).trans (Eq.trans (by computes) ((congrArg (PMF.map _) (ManyProofsKit.run_done ..)).trans (PMF.pure_map ..)).symm))
  refine (congrArg (PMF.map _) (Ride.run_bind ..)).trans (.trans ?_ (congrArg (PMF.map _) (Ride.run_bind ..)).symm)
  rw [PMF.map_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ν => (congrArg (PMF.map _) ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) (k ν)))).trans ?_)
  refine ((PMF.map_bind ..).trans (PMF.bind_map ..)).trans (congrArg (PMF.bind _) (funext fun r => (PMF.pure_map ..).trans (congrArg PMF.pure ?_)))
  exact Prod.ext (funext fun kit => (namedReleased rule kit (N kit) w s (r kit) h).1) (Prod.ext (funext fun kit => (namedReleased rule kit (N kit) w s (r kit) h).2) rfl)
set_option maxHeartbeats 800000 in
theorem ownStart (w s kit) {h ν y} (d : ν ∈ (J.masters.run h).support) (m : y ∈ ((outset bytes rule made w s kit ν).run h).support) :
    y ∈ (((((rule.routines w s).taggedPartsUnder (Beside.stamped bytes made) kit).node (J.site kit).budget).service (Beside.secrets s.1 w kit)).start.run h).support := by
  let routines := rule.routines w s
  obtain ⟨r, u, v⟩ := Ride.mem_bind m
  have own := Troupe.written_drawn (C := (routines kit).tagged.best.named (Beside.namesTagged (Beside.stamped bytes made) kit)) (trees := 2 ^ 26) h (ν ∘ J.master kit) r
    (Pair.passes_named _ _ (Rooms.Proof.steady (J.site kit).provider.toStaff).1.1.one.base.1.passes) (by norm_num) (fun | false => Keyed.Beside.Proof.drawn d kit false | true => Keyed.Beside.Proof.drawn d kit true) u
  rw [← Beside.outset_own]; exact into_bind own v
set_option maxHeartbeats 800000 in
theorem begins (formed : J.Formed) : Keyed.Kits.Begins (provider bytes rule made) (J.site · |>.budget) J.masters (outset bytes rule made) := fun w s h ν d y m => by
  obtain ⟨id, one⟩ := (congrArg (fun S : Service (kits bytes).wholeFace => ∀ a ∈ (S.start.run h).support, Beside.OneId a.2.1) (whole_isBeside bytes rule made w s)).mpr (Keyed.Beside.oneIdUnder formed (rule.routines w s) (rule.fit w s) (Beside.stamped bytes made) h) _
    (into_bind d (into_bind (Compiler.Kits.into_each m) ((PMF.mem_support_pure_iff ..).2 rfl)))
  have guard kit : ((y kit).2.1.headD CodeToy.Argument.noFiles).safeguardCommitment = id (J.guardOf kit).succ := by
    have := (one kit).2; dsimp only at this
    generalize (y kit).2.1 = l at this ⊢
    cases l; · cases this
    exact (List.cons.inj this).1
  exact fun kit => ⟨ownStart bytes rule made w s kit d (m kit), (one kit).1.trans (one 0).1.symm, (guard kit).trans (.trans (congrArg (fun j => id (Fin.succ j)) (J.keeps _).symm) (guard _).symm)⟩
variable [Lifetime] (formed : J.FormedOnce) {Key : Type}
include formed
set_option maxHeartbeats 800000 in
theorem completeHeld (key : Key → (kits bytes).Place × ℕ) {links N turns}
    (fit : ∀ kit, links ≤ (J.site kit).budget.links ∧ N ≤ (J.site kit).budget.batches) (some : 1 ≤ N) (few : turns ≤ Lifetime.turns) :
    Completeness (Keyed.Beside.taggedRelation J key).withLinks (Keyed.Kits.linking ((outers bytes).heldBy made (provider bytes rule made)) key).argument (renewing links N turns) 0 := by
  let own w s kit := Rooms.Proof.adopting (rule.routines w s kit)
  have F : J.Formed := fun kit => (formed kit).1
  have fits w s kit (m : J.Tagged kit) l (total : ¬(J.site kit).provider.first m.1) (takes : ((J.sets kit).setup m.1).Admitted m.2.1 l) : (own w s kit).tagged.Fits (w.1 kit, s.1 kit) m l :=
    (Final.Keyed.Proof.fits (F kit) ..).2 (Rooms.Proof.fitted (own w s kit) ⟨m.1, m.2.1⟩ _ _ (absurd · total) takes)
  refine Keyed.Kits.completeness (K := (outers bytes).held made) (provider := (outers bytes).heldBy made (provider bytes rule made)) (budget := (J.site · |>.budget)) (draw := J.masters) (outset := outset bytes rule made)
    (admits := fun w s kit => (own w s kit).tagged.Fits (w.1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (starts bytes rule made) (begins bytes rule made F) (Keyed.Beside.heldOpens (opens bytes rule made)) (firstSlot bytes rule made)
    (by have := Lifetime.most; omega) (fun kit => ⟨(fit kit).1, (fit kit).2, some.trans (fit kit).2⟩) (fun w s kit => ?_) (fun name w s request right takes => ?_) fun w s kit => ?_
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, fits w s kit _ _ (Rooms.Proof.sizes (J.site kit).provider.accepted).1 (Keyed.OneSetup.Proof.idle _)⟩
  · exact ⟨fits w s _ _ _ takes.1 takes.2, right.1, right.1.1, fun bits e b is => (Final.Proof.oneVerdict _ _ _ right.1.1).unique is (right.2 bits e)⟩
  · have e : (((outers bytes).heldBy made (provider bytes rule made)).service w s kit).within (J.site kit).budget = _ := within bytes rule kit (made kit) w s _
    rw [e]; exact serves (bytes.1 kit) (made kit) (formed kit) _ _ _

/-! ## Indexers and pasting -/

omit rule made [Lifetime]
theorem honest : (outers bytes).Honest fun kit => takes (bytes.1 kit) := fun h kit => honestOnce (bytes.1 kit) (formed kit) h
theorem make_quiet (few : J.last + 1 ≤ 32) : Quiet (outers bytes).make 128 (2 ^ 47) :=
  (Quiet.all fun kit => quietMake (bytes.1 kit) (formed kit)).mono (show (J.last + 1) * 4 ≤ _ by omega) (show (J.last + 1) * 2 ^ 42 ≤ _ by omega)
theorem pasted_few (place own heads proof) : FewAlg ((outers bytes).seals.pasted place own heads proof) (4 + (2 ^ 49 + 4 + 2 ^ 47)) Any :=
  Keyed.Indexed.Proof.fewPasted (modes := modes (bytes.1 place.1)) (place := Keyed.Indexed.Rooms.place _) (X := (J.sets place.1).sealingUnder (bytes.1 place.1)) (fewPaste (bytes.1 place.1) (formed place.1)) ..
theorem held_few (made place own heads proof) : FewAlg (((outers bytes).heldSeals made).pasted place own heads proof) (4 + (2 ^ 49 + 4 + 2 ^ 47)) Any := let y := bytes.1 place.1; let Y := (J.sets place.1).outerUnder y
  Keyed.Indexed.Proof.fewPasted (modes := Paths.held (modes y) (Y.direct (made place.1))) (place := Keyed.Indexed.Rooms.place _) (X := Y.inner.held _) (fewHeld y (formed place.1) (made place.1)) ..
theorem pastes_few (few : J.last + 1 ≤ 32) {provider} {key : Key → (outers bytes).seals.Place × ℕ} {index} (made) : let O := (outers bytes).ahead provider key index; let keys := (outers bytes).keysOf made
    (∀ c π, FewAlg (O.pasteModel keys.1 c π) (2 ^ 54) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards keys.2 c π) (2 ^ 54) Any :=
  have k kit := let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
    Keyed.Once.Proof.fewPastesBy (x := A.names ((bytes.1 kit).at 0)) (n := ((bytes.1 kit).batch 0).length) (made kit) c.1.passes c.2.1 ((formed kit).2 0).1.2.1
  have m kit := (quietMake (bytes.1 kit) (formed kit)).few
  ⟨fun c π => (Keyed.Each.few (c := 2 ^ 49) fun kit => FewAlg.bind (m kit) (fun y _ => ((k kit y).1 (c kit) (π kit)).mono (fun _ => id) (by norm_num)) (by norm_num)).mono (fun _ => id) (show (J.last + 1) * 2 ^ 49 ≤ _ by omega),
    fun c π => (Keyed.Each.few (c := 2 ^ 49) fun kit => FewAlg.bind (m kit) (fun y _ => ((k kit y).2 (c kit) (π kit)).mono (fun _ => id) (by norm_num)) (by norm_num)).mono (fun _ => id) (show (J.last + 1) * 2 ^ 49 ≤ _ by omega)⟩
variable (room : Key → Σ kit, (J.sets kit).Room)
theorem index_quiet (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) : Quiet (index bytes room) 64 (2 ^ 53) := by
  rw [Fin.sum_univ_def] at rooms
  exact ((Quiet.eachBy (fun kit => (quietIndex (bytes.1 kit) (formed kit)).map _) _).map _).mono (by omega) (by omega)
theorem index_honest (h name places) : let y := bytes.1 (room name).1; ((J.sets (room name).1).sealingUnder y).Honest h ((index bytes room).evaluate h name) ⟨(room name).2, places⟩ := by
  have e : (index bytes room).evaluate h name = ((roomsIndex (bytes.1 (room name).1)).evaluate h).getD (room name).2 ⟨someTag, [], fun _ => [], default⟩ := by
    simp [index, evaluate_mapM, Nat.mod_eq_of_lt (room name).2.2, through_evaluate_bind, DeterministicOracleAlgorithm.evaluate, List.getElem?_eq_getElem (show (room name).1.1 < (List.finRange (J.last + 1)).length by simp [Fin.is_le])]
  rw [e]; exact Rooms.Keyed.Proof.honestAll _ (formed _).1 h ⟨(room name).2, places⟩
omit room
/-- **Completeness with links under any bytes**, with error 0. -/
theorem completeness [Lifetime] (rule : Keyed.Beside.Rule J) (key : Key → (Σ kit, (J.sets kit).Places) × ℕ) (inner) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) {links N turns}
    (fit : ∀ kit, links ≤ (J.site kit).budget.links ∧ N ≤ (J.site kit).budget.batches) (some : 1 ≤ N) (few : turns ≤ Lifetime.turns) :
    Completeness (Keyed.Beside.relation J key).withLinks (keyed bytes rule key inner).linking.argument (renewing links N turns) 0 :=
  Keyed.Kits.Outers.completeness (Y := outers bytes) (provider := provider bytes rule) (key := key) (R := Keyed.Beside.taggedRelation J ((outers bytes).seals.names key)) (fun _ => rfl) (honest bytes formed) (fun _ _ => ⟨rfl, rfl⟩)
    ⟨(index_quiet bytes formed _ rooms).few, held_few bytes formed⟩ (fun h name => index_honest bytes formed (roomOf key) h name (key name).1.2.2) (opens bytes rule) fun x => completeHeld bytes rule x formed _ fit some few
end KL.Picked.Kits
