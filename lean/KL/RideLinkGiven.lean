-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideLinkGiven.lean: the premises of KL/RideLink for a system with a string. -/
import KL.RideLinkTop
import KL.RideServe
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report} {leak admits} {a b : HidingBounds}
/-- More places a batch, no more in all. -/
def HidingBounds.Eases (a b : HidingBounds) : Prop := a.opens ≤ b.opens ∧ b.opens * b.serves ≤ a.opens * a.serves ∧ b.spare ≤ a.spare ∧ a.abort ≤ b.abort ∧ a.guess ≤ b.guess
theorem Unguessable.more {Ω V P : Type} {law : PMF Ω} {a} {b : Ω → V} {c : Ω → P → _} {d e e'} (k : Unguessable law a b c d e) (le : e ≤ e') : Unguessable law a b c d e' :=
  ⟨fun _ _ => (k.new ..).trans le, fun _ _ n => (k.apart _ _ n).trans le, fun _ _ => (k.shut ..).trans le⟩
def Honest.Hides.eased (k : honest.Hides leak admits a) (le : a.Eases b) : honest.Hides leak admits b :=
  { k with
    commitments x s c places u v := k.commitments x s c places u fun i n => (v i n).trans (by split; exacts [le.2.2.1, le.2.1])
    few m s τ i := (k.few m s τ i).trans le.1
    rare := k.rare.trans le.2.2.2.1
    leavesOffline x s c u := (k.leavesOffline x s c u).more le.2.2.2.2
    leavesOnline x τ u := (k.leavesOnline x τ u).more le.2.2.2.2 }
def Honest.HidesLinks.eased {later links opens} {k : honest.Hides leak admits a} (h : honest.HidesLinks later k links opens) (le : a.Eases b) : honest.HidesLinks later (k.eased le) links opens :=
  { h with
    after n m := (h.after n m).eased ⟨le.1, le.2.1, le_rfl, le.2.2.2⟩
    link n m x s c d r shown u v := h.link n m x s c d r shown u fun i n => (v i n).trans (by split; exacts [le_rfl, le.2.1])
    leaves n m x s c d r u := (h.leaves n m x s c d r u).more le.2.2.2.2 }
end FlashProve.Compiler
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
variable {p : ℕ} [Big p]
theorem Ridden.Fits.more {Secrets Both : Type} {D : Ridden p Secrets Both} {Shared V certs tails ε moves asks asks'} (f : D.Fits Shared V certs tails ε moves asks) (le : asks ≤ asks') : D.Fits Shared V certs tails ε moves asks' :=
  { f with sizes := ⟨f.sizes.1, f.sizes.2.1, f.sizes.2.2.1.trans le, f.sizes.2.2.2.1.trans le, f.sizes.2.2.2.2.trans le⟩ }
/-- No rider's proof begins as a link does. -/
theorem Ridden.unlinked {Secrets Both : Type} (D : Ridden p Secrets Both) {label} (m : label ∈ ["link", "link2"]) (k d) : ¬D.rider.Opens k (chainInput zeros label d) := fun ⟨d', o⟩ => by
  have fit : ∀ a ∈ ["link", "link2", "weights", "safeguard", "sample", "sample2", "batch"], Ride.Fit a := by simp [Ride.Fit] <;> decide
  have no {b v} (e : chainInput zeros label d = chainInput zeros b v) (m' : b ∈ ["weights", "safeguard", "sample", "sample2", "batch"]) : False := by
    obtain rfl := (chainInput_inj length_zeros length_zeros (fit _ (by grind)) (fit _ (by grind)) e).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> simp at m'
  match k, o with
  | 0, o => exact no (b := bif D.front then "sample" else "sample2") o.2 (by cases D.front <;> simp)
  | 1, o => exact no (b := bif D.front then "weights" else "safeguard") o (by cases D.front <;> simp)
  | 2, o => exact no (b := "batch") o (by simp)
namespace Spun
open _root_.KL.Guarded
variable {S : Spun p} {H : PairPlans} {W : S.Witnesses} {L : PairLinks} (first : S.Mode) (trees : ℕ) {ι : Type} {D : ι → Ridden p S.Secrets (S.Both H)}
  {V : ∀ i, (D i).B.Secrets → Prop} {certs : ι → _} {tails : ι → _} {ε ζ guess moves asks wide serves} (yes : S.passes) (one : S.Settled) (plans : H.passes S.toPair) (total : S.Meets H W)
include yes one plans total
theorem ready' (i x s r) (K : Held ℕ × Tosses) (k : Ride.Ready (S.dressed H W first trees) (fun i => (D i).rider) (S.indexScheme.dress S.guardLayout).salted rfl i x s r K) :
    S.Shares H W (D i).front x s r.1 (Iop.Proof.bareWord (K.1.copy 1)) ((K.1.offline K.2).data 1).1 ∧ K.1.copies = 1 := by
  obtain ⟨coins, -, -, -, rfl⟩ := k
  obtain ⟨_, _, a, ⟨⟨⟩, -⟩ | ⟨_, _, b, ⟨⟩, ⟨⟩⟩⟩ := Iop.Proof.held_dress (draws := S.even H W S.bareKinds id id first) (S.setApart H W S.bareKinds id id first yes) first x s coins r.1
  simp only [Shares, Rider.shared, show (D i).rider.front = (D i).front from rfl]
  cases (D i).front <;> refine ⟨⟨rfl, ?_⟩, rfl⟩
  · exact Eq.mpr (congrArg (fun o : Offline ℕ => S.model.CpIndex _ _ o.index) ((Held.offline_salted _ r.2 _).trans (Iop.Proof.Dressed.offline (Name := ℕ) a _)))
      (System.once_index (sides yes).1 (planSides plans).1 ⟨(one []).1.1.1, nofun⟩ total.1 ..).2
  · exact Eq.mpr (congrArg (fun o : Offline ℕ => (S.at s).safe.CpIndex _ _ o.index) ((Held.offline_salted _ (fun j => r.2 (4 + j.1, j.2)) _).trans (Iop.Proof.Dressed.offline (Name := ℕ) b _)))
      (System.once_index (S := (S.at s).safe) (sides yes).2 (planSides plans).2 (one s).1.2 (total.2.1 s) ..).2
set_option maxHeartbeats 1000000 in
theorem givenLinks (small : 0 < S.slots) (links : L.passes S.toPair H) (rare : S.Seldom H W S.bareKinds id id first ζ) (rare' : S.atLink.Seldom (S.after H L) (W.atLink S) S.bareKinds id id first ζ)
    (shut : S.guess H ≤ guess) (few : S.toPair.batchEffort + S.atLink.toPair.sizes.start ≤ asks) (fits : ∀ i, (D i).Fits (S.Shares H W (D i).front) (V i) (certs i) (tails i) ε moves asks) (beside : S.Beside H D wide guess)
    (wider : H.opens ≤ wide ∧ wide * serves ≤ H.opens * H.serves) (count) : let trees := max S.forest S.atLink.forest
    ∃ g : Ride.Given (S.dressed H W first trees) (fun i => (D i).rider) (S.indexScheme.dress S.guardLayout).salted rfl (S.tells W) W.admits ⟨wide, serves, H.spare, ζ, guess⟩ (sup S.toPair.sizes S.atLink.toPair.sizes) ε moves asks,
      Nonempty (GivenLinks (S.later H W L first trees) g count L.opens) := by
  intro trees
  have yes' : S.atLink.passes := Pair.atLink_passes yes (some_rule plans total)
  obtain ⟨⟨h, e⟩, form⟩ := laidHides first trees yes plans total rare small (below_left _ S.atLink.toPair.sizes) (le_max_left _ _)
  obtain ⟨⟨h', e'⟩, form'⟩ := laidHides (S := S.atLink) first trees yes' (of_decide_eq_true links).1 (atLink_meets total) rare' small (below_right S.toPair.sizes _) (le_max_right _ _)
  obtain ⟨k⟩ := hidesLinks first trees yes plans links total rfl h h' (e'.trans e.symm).le count
  have le : HidingBounds.Eases ⟨H.opens, H.serves, H.spare, ζ, S.guess H⟩ ⟨wide, serves, H.spare, ζ, guess⟩ := ⟨wider.1, wider.2, le_rfl, le_rfl, shut⟩
  have slots : S.slots < 2 ^ 32 := (of_decide_eq_true yes).2.1
  have eq : S.toPair.batchEffort = S.toPair.sizes.start + 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 := rfl
  have salts w string coins i replace (resalts : Held.Resalts replace) : FreshIn (lawOf (S.dressed H W first trees).sample) (fun r => (((S.dressed H W first trees).held first w string coins r).map Held.trim,
      (((S.dressed H W first trees).strategy · w r), fun i => (D i).rider.attempts w r), ((S.later' H W L first trees).strategy · w r), fun number fresh coins =>
      (((S.dressed H W first trees).afterLink (S.later' H W L first trees) number fresh).held first w string coins r).map fun held => (held.trim.copy, held.attempts))) 32 fun salt both => (both.1.modify i (replace salt), both.2) :=
    freshIn_withSalts fun drawn =>
    have within := within_mono (S.cladWithin H W S.bareKinds id id first yes) (le_max_left _ S.atLink.forest)
    writes_beside resalts ((((S.dressed H W first trees).strategy · w (drawn, default)), fun i => (D i).rider.attempts w (drawn, default)), ((S.later' H W L first trees).strategy · w (drawn, default)), fun number fresh coins =>
      (((S.dressed H W first trees).afterLink (S.later' H W L first trees) number fresh).held first w string coins (drawn, default)).map fun held : Held ℕ => (held.trim.copy, held.attempts))
      (writes_list within.two resalts (length_held ..) (within.offline w string coins drawn) i) fun s =>
      Prod.ext (congrArg (List.map Held.trim) (held_ofUnsalted _ trees _ first w string coins drawn s)) (Prod.ext rfl (Prod.ext rfl
        (funext fun n => funext fun fresh => funext (S.free_of_salts H W L first trees n w string drawn s default fresh))))
  rw [later_eq]
  refine ⟨{
    hides := h.eased le
    form := form
    one := ⟨rfl, rfl, S.index.length_pieces.trans_le (by omega)⟩
    shape i := Ridden.form (fits i) _ (Eq.trans (by cases (D i).front <;> rfl) (beside.sizes i).2.2)
    rides i := Ridden.hides (fits i) _ (ready' first trees yes one plans total i) (beside.sizes i).1 (beside.sizes i).2.1
    salts x s coins i replace kind := fresh_to (salts x s coins i replace kind) (fun v => (v.1, v.2.1)) (fun _ => rfl) fun _ _ => rfl
    apart := Spun.apart beside
    unlike m := ⟨⟨nofun, nofun, rfl, unlike beside (g := true) _ rfl⟩, by rintro _ ⟨⟩; exact ⟨nofun, nofun, rfl, unlike beside (g := false) _ rfl⟩, unlike' beside m⟩
    even m x r := ⟨fun _ _ _ _ => ((S.model.once_follows _ _ (sides yes).1 ..).even (cards := fun _ => 0)).salted _,
      by rintro _ ⟨⟩ s _ _ _; exact (((S.at s).safe.once_follows _ _ (sides yes).2 ..).even (cards := fun _ => 0)).salted _, fun _ _ s _ _ _ => ((S.at s).both_follows _ _ yes ..).even.salted _⟩
    turn x r := ⟨Counted.mono (few_start first trees yes first x r) (fun _ _ => trivial) (by omega), fun m t texts names =>
      few_le (few_proving (few_start first trees yes m x r) slots rfl rfl (S.few_string yes) (few_batch first trees yes m x r t _ _)) (show _ + 37 * S.slots + _ + S.index.counts.sum + _ ≤ _ by omega)⟩ }, ⟨{
    hides := k.eased le
    form := S.formLinks H W L first _ yes yes' _ (le_max_left _ _) (le_max_right _ _) (below_right _ _) form'
    salts := salts
    draw := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
    unlike m := ⟨⟨nofun, nofun, rfl, fun d => ⟨fun ⟨i, k, o⟩ => (D i).unlinked (label := "link") (by simp) k _ o, (unlike beside (g := true) _ rfl d).2⟩⟩,
      by rintro _ ⟨⟩; exact ⟨nofun, nofun, rfl, fun d => ⟨fun ⟨i, k, o⟩ => (D i).unlinked (label := "link2") (by simp) k _ o, (unlike beside (g := false) _ rfl d).2⟩⟩⟩
    even m x r n fresh := ⟨fun s _ _ _ => ⟨((S.atLink.model.once_follows _ _ (sides yes').1 ..).even (cards := fun _ => 0)).salted _, (((S.atLink.at s).safe.once_follows _ _ (sides yes').2 ..).even (cards := fun _ => 0)).salted _⟩,
      fun _ _ s _ _ _ => ((S.at s).both_follows _ _ yes ..).even.salted _⟩
    turn x r n f := ⟨Counted.step (few_renewed first trees yes yes' first x r _ f) (fun _ _ => done trivial) (by omega), fun m t texts names =>
      few_le (few_proving (few_renewed first trees yes yes' m x r n f) slots rfl rfl (S.few_string yes) (few_batch first trees yes m x (S.renewBoth H r.1 f.1, r.2) t _ _)) (show _ + 37 * S.slots + _ + S.index.counts.sum + _ ≤ _ by omega)⟩ }⟩⟩
end Spun
end KL
