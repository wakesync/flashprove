-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalShapesKits.lean: the shapes of a class look alike across kits on one commitment to the weights. -/
import KL.FinalShapes
import KL.FinalOwnKitsRoutine
namespace KL.Final
open KL.Ends FlashProve FlashProve.Compiler VerifiableInference
theorem Proof.watchers {I : Interface} {A B : Type} {simulator : ServiceSimulator I A (Option B)} {s s' leak leak' limits ε} (a : ZeroKnowledgeBy simulator s leak limits ε) (b : ZeroKnowledgeBy simulator s' leak' limits ε) :
    let few := { limits with parts := 0 }; let told (leak : _ → PMF (A × Option B)) batch := (leak batch).map fun told => (told.1, ())
    LookAlike s s' (told leak) (told leak') few (ε + ε) ∧ ∀ f : I.Mode → _, (∀ batch, batch.corrupted = [] → told leak batch = f batch.mode ∧ told leak' batch = f batch.mode) → AlikeToWatchers s s' few few (ε + ε) := by
  intro few told
  have z {s leak} (a : ZeroKnowledgeBy simulator s leak limits ε) := withoutParts (limits := few) rfl none fun run => a ⟨run.scheduler, run.adversary, run.batchCount, run.fits, fun c p => (run.bounded c p).mono le_rfl (Nat.zero_le _), run.few⟩
  have k := (z a).lookAlike (z b)
  refine ⟨k, fun f quiet run run' a n none none' same => k run run' a n fun view => ?_⟩
  have := same view
  cases e : run.scheduler view <;> cases e' : run'.scheduler view <;> simp only [e, e', Option.map_none, Option.map_some, reduceCtorEq] at this ⊢
  have x := none _ _ e; have y := none' _ _ e'
  exact congrArg some (Prod.ext (Option.some.inj this) (Prod.ext (x.trans y.symm) ((quiet _ x).1.trans (.trans (by rw [Option.some.inj this]) (quiet _ y).2.symm))))
/-- It proves each batch where it is asked for. -/
def Site.AsAsked (site : Site) : Prop := ∀ weights safeguard places requests, site.provider.pick weights safeguard places requests = places
theorem Proof.unheard {n} {site : Fin n → Site} (asked : ∀ i, (site i).AsAsked) (x : ∀ i, (site i).member.Secrets) (b : VerifiableInference.Batch (Σ i, Option (site i).member.Places)) (none : b.corrupted = []) :
    (((site b.mode.1).member.leak (x _) ⟨b.mode.2, b.members⟩).map fun told => ((Sigma.mk (β := fun i => Option (site i).member.Places) b.mode.1 told.1.1, told.1.2), told.2)).map (fun told => (told.1, ())) = PMF.pure ((b.mode, [], b.mode.2.map fun _ => ([], [])), ()) := by
  obtain ⟨⟨i, m⟩, l⟩ := b
  have c : Batch.corrupted (Mode := Option (site i).rooms.Places) ⟨m, l⟩ = [] := none
  refine (congrArg (PMF.map _) (PMF.pure_map ..)).trans ((PMF.pure_map ..).trans (congrArg PMF.pure ?_))
  cases m <;> simp only [Final.Provider.numbers, nobody c, List.map_nil] <;> erw [c]; · rfl
  rw [asked i]; rfl
/-- The usual shapes are committed, and are at least two that differ, where the key pins no value and lays all kinds in two or more layers (Menu.Depth.spec is empty). Else no shapes are named, and this says nothing. -/
def Listed (setup : Setup) (depth : Menu.Depth) (dial : Llama.Dial) : Prop := ShapesAreCommitted setup depth dial none ∧ (depth.spec = "" → 2 ≤ (Menu.Shape.usual depth).length ∧ (Menu.Shape.usual depth).Pairwise fun one other =>
  ∀ tensors, ¬(@Menu.Shape.Has depth one (@Menu.families depth dial) tensors ∧ @Menu.Shape.Has depth other (@Menu.families depth dial) tensors))
theorem Proof.listedShapes {kinds} {rooms : Rooms kinds} (staff : rooms.Staff) {depth dial} (isClass : (rooms.files 0).layout.lineup = .menu depth dial) (unfixed : (rooms.setup 0).Unfixed 0) : Listed (rooms.setup 0) depth dial :=
  ⟨Rooms.listedShapesAreCommitted staff 0 (Rooms.Proof.sizes staff.accepted).1 isClass unfixed (rooms.listed 0).2.2.1, usualShapesDiffer (rooms.setup 0) isClass⟩
namespace Beside
variable {J : Beside} (room : J.HasRoom) (standIn : J.StandIn) {others others' : J.Others} {x x' : J.Secrets} {routines : Routines (J := J.runBy others) x} {routines' : Routines (J := J.runBy others') x'} (fit : routines.Fit ∧ routines'.Fit)
/-- These providers prove each batch where it is asked for. -/
def AsAsked (others : J.Others) : Prop := ∀ kit, ((J.runBy others).site kit).AsAsked
include room standIn
include fit in
/-- **Without bit checks** clients see their own lists, and watchers without slots kits, rooms, places and renewals. -/
theorem routinesAlikeToWatchers [Lifetime] : let limits := { J.limits with parts := 0 }; let told (others : J.Others) (x : J.Secrets) (batch : VerifiableInference.Batch J.interface.Mode) := PMF.map (fun told : (J.interface.Mode × _) × _ => (told.1, ())) (leak (J := J.runBy others) x batch)
    LookAlike (I := J.interface) routines.service routines'.service (told others x) (told others' x') limits (J.error + J.error) ∧
    (AsAsked others ∧ AsAsked others' → AlikeToWatchers (I := J.interface) routines.service routines'.service limits limits (J.error + J.error)) :=
  (Final.Proof.watchers ((routinesServe room standIn).1 _ fit.1).1.2 ((routinesServe room standIn).1 _ fit.2).1.2).imp_right fun k asked => k (fun m => PMF.pure ((m, [], m.2.map fun _ => ([], [])), ())) fun b none => ⟨Final.Proof.unheard asked.1 x b none, Final.Proof.unheard asked.2 x' b none⟩
/-- **The class in kits.** Each listed shape is committed, as weights of all kits, which have one function. Any two providers with any weights, safeguards and routines look alike where the leaks agree, and to watchers without slots. -/
theorem shapesLookAlike [Lifetime] (one : Sets.OneFrame J.sets) {depth dial} (isClass : ((J.sets 0).files 0).layout.lineup = .menu depth dial) (unfixed : ((J.sets 0).setup 0).Unfixed 0) :
    Listed ((J.sets 0).setup 0) depth dial ∧
    (Sets.OneModel J.sets ∧ ∀ weights : (J.sets 0).Weights, ∃ all : J.Weights, all.1 0 = weights) ∧
    ∀ (others others' : J.Others) (x x' : J.Secrets) (routines : Routines (J := J.runBy others) x) (routines' : Routines (J := J.runBy others') x'), routines.Fit ∧ routines'.Fit → let limits := { J.limits with parts := 0 }
      LookAlike (I := J.interface) routines.service routines'.service (leak (J := J.runBy others) x) (leak (J := J.runBy others') x') J.limits (J.error + J.error) ∧
      (AsAsked others ∧ AsAsked others' → AlikeToWatchers (I := J.interface) routines.service routines'.service limits limits (J.error + J.error)) :=
  ⟨Final.Proof.listedShapes (J.site 0).provider.toStaff isClass unfixed,
    ⟨⟨one, fun kit => (Sets.same_or one kit 0).resolve_right (by simp [isClass])⟩, Sets.spread one 0⟩, fun _ _ _ _ _ _ fit => ⟨routinesLookAlike room standIn fit, (routinesAlikeToWatchers room standIn fit).2⟩⟩
end Beside
end KL.Final
