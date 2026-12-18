-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueRide.lean: the premises of KL/Ride, RideLink and Star for honest sides whose tables are part of the secrets. The proofs follow KL/RideGiven, RideLinkGiven, RideTroupe, StarSpun and StarTroupe. -/
import KL.GluePull
import KL.GlueLink
import KL.GlueTroupe
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
variable {p : ℕ} [Big p]
theorem System.owes_index {R : System p} {P W W₀ w} (yes : R.accepts) (plans : P.accepts R.toPrograms) (one : R.OneSetting) (none : R.Mode → False) (own : R.Owes P W w) (total : R.Total P W₀) (drawn point tosses words) :
    R.CpIndex w (R.tailOf P drawn 1) ((R.attemptOnce P W false w drawn false point).play tosses words [] []).result.1 := by
  rw [← Witness.orElse_once P W W₀]; exact (System.once_index yes plans one (Witness.orElse_total none own total) ..).2
theorem Spun.Beside.back {S : Spun p} {H X ι} {D : ι → Ridden p X (S.Both H)} {f wide guess} (k : S.Beside H (fun i => (D i).pull f) wide guess) :
    (∀ i, (D i).H.opens ≤ wide ∧ (D i).B.guess (D i).H ≤ guess ∧ ((bif (D i).front then S.guard else S.toPrograms).codeAt true).n = ((bif (D i).front then (D i).B.guard else (D i).B.toPrograms).codeAt true).n) ∧
    (∀ i j k k' y, (D i).rider.Opens k y → (D j).rider.Opens k' y → i = j ∧ k = k') ∧
    (∀ (g : Bool) d, let C := bif g then S.model else S.safe; (¬ ∃ i k, (D i).rider.Opens k (chainInput zeros (bif g then "weights" else "safeguard") (C.bound ++ C.frame ++ d))) ∧
      (d.length = 32 → ¬ ∃ i k, (D i).rider.Opens k (chainInput zeros (bif g then "sample" else "sample2") (d ++ C.frame)))) ∧
    ∀ m d, ¬ ∃ i k, (D i).rider.Opens k (chainInput zeros "batch" (S.describe m ++ d)) := by
  have e i : (D i).rider.Opens = ((D i).pull f).rider.Opens := by funext k; match k with | 0 | 1 | 2 => rfl
  simp only [e]
  exact ⟨k.sizes, Spun.apart k, fun g => Spun.unlike k (g := g) _ rfl, Spun.unlike' k⟩
namespace Spun.Band
open _root_.KL.Guarded
variable {S : Spun p} {X ι : Type} (B : S.Band X) (H : PairPlans) (L : PairLinks) (first : S.Mode) (budget : LinkBudget) (admits : S.Mode → List ClientRequest → Prop)
def node : Star.Node ℕ := let trees := max S.forest S.atLink.forest
  ⟨S.dressedTypes H, _, _, X, _, S.firstAt H, B.dressed H first trees, B.later H L first trees, budget, fun y => (S.node H (B.tables y) L first budget).told (B.secret y), admits⟩
variable {B H L budget admits} (trees : ℕ) {D : ι → Ridden p X (S.Both H)} {V : ∀ i, (D i).B.Secrets → Prop} {certs' : ι → _} {tails' : ι → _} {ε ζ guess moves asks wide serves certs tails renewed}
  (yes : S.passes) (one : S.Settled) (plans : H.passes S.toPair) (total : B.Meets H admits)
include yes one plans total
theorem ready' (i x s r) (K : Held ℕ × Tosses) (k : Ride.Ready (B.dressed H first trees) (fun i => (D i).rider) (S.indexScheme.dress S.guardLayout).salted rfl i x s r K) :
    S.Shares H (B.tables x) (D i).front (B.secret x) s r.1 (Iop.Proof.bareWord (K.1.copy 1)) ((K.1.offline K.2).data 1).1 ∧ K.1.copies = 1 := by
  obtain ⟨coins, starts, -, -, rfl⟩ := k
  obtain ⟨_, t⟩ := total.some; have own := total.owes starts.1
  obtain ⟨_, _, a, ⟨⟨⟩, -⟩ | ⟨_, _, b, ⟨⟩, ⟨⟩⟩⟩ := Iop.Proof.held_dress (draws := S.even H (B.tables x) S.bareKinds id id first) (S.setApart H (B.tables x) S.bareKinds id id first yes) first (B.secret x) s coins r.1
  simp only [Shares, Rider.shared, show (D i).rider.front = (D i).front from rfl]
  cases (D i).front <;> refine ⟨⟨rfl, ?_⟩, rfl⟩
  · exact Eq.mpr (congrArg (fun o : Offline ℕ => S.model.CpIndex _ _ o.index) ((Held.offline_salted _ r.2 _).trans (Iop.Proof.Dressed.offline (Name := ℕ) a _)))
      (System.owes_index (sides yes).1 (planSides plans).1 ⟨(one []).1.1.1, nofun⟩ nofun own.1 t.1 ..)
  · exact Eq.mpr (congrArg (fun o : Offline ℕ => (S.at s).safe.CpIndex _ _ o.index) ((Held.offline_salted _ (fun j => r.2 (4 + j.1, j.2)) _).trans (Iop.Proof.Dressed.offline (Name := ℕ) b _)))
      (System.owes_index (R := (S.at s).safe) (sides yes).2 (planSides plans).2 (one s).1.2 nofun (own.2 s) (t.2 s) ..)
theorem shown {x} (valid : B.Valid x ∨ x = B.blank) (h) : ∀ r ∈ (lawOf (B.node H L first budget admits).honest.sample).support, let a := ((B.node H L first budget admits).sides x r).evaluate h
    ∀ c, ∃ w, S.Shares H (B.tables x) c (B.secret x) a.1 r.1 w (a.2 c).data.1 ∧ KL.Shows (a.2 c) w := fun r m => by
  obtain ⟨W₀, t⟩ := total.some; have own := total.owes valid; let W := B.tables x; let y := B.secret x
  have full : r.2.Full 32 := salts_full (x := CodeToy.uniform _) (fun _ => trivial) m
  simp only [Star.Node.sides, evaluate_bind, evaluate_pure]
  erw [release_at (P := S.firstAt H first) rfl]
  rintro (_ | _)
  · have k := System.shows (sides yes).1 (planSides plans).1 ⟨(one []).1.1.1, nofun⟩ (Witness.orElse_total nofun own.1 t.1) y.1 r.1.1 (q := ((S.workers H W S.bareKinds id id).committers y r.1).model.dress S.spun.model) (s := (drawString S.index.pieces).evaluate h) h KL.given full
      ⟨rfl, rfl, rfl, fun _ _ _ => by rw [Witness.orElse_once]; rfl⟩
    exact ⟨_, ⟨rfl, k.2⟩, k.1⟩
  · let s := (drawString S.index.pieces).evaluate h
    have k := System.shows (S := (S.at s).safe) (sides yes).2 (planSides plans).2 (one s).1.2 (Witness.orElse_total nofun (own.2 s) (t.2 s)) (W.load s y).2 r.1.2 (q := (S.guardProver H W y r.1.2).dress S.guardLayout) (s := s) (σ := upper r.2) h guardWord
      (fun j => (full _).trans (by simp [zeroSalts])) ⟨rfl, rfl, rfl, fun _ _ _ => by rw [Witness.orElse_once]; rfl⟩
    exact ⟨_, ⟨rfl, k.2⟩, k.1⟩
variable (small : 0 < S.slots) (hopes : H.hopeful S.toPair certs tails) (far : Tailed S.toGround certs) (shut : S.guess H ≤ guess) (wider : H.opens ≤ wide ∧ wide * serves ≤ H.opens * H.serves)
  (fits : ∀ i, (D i).Fits (fun x => S.Shares H (B.tables x) (D i).front (B.secret x)) (V i) (certs' i) (tails' i) ε moves asks) (beside : S.Beside H (fun i => (D i).pull B.hold) wide guess)
include small hopes far shut wider fits beside
variable (links : L.passes S.toPair H) (hopes' : (S.after H L).hopeful S.atLink.toPair certs renewed) (rare : up tails.count ≤ ζ ∧ up renewed.count ≤ ζ) (few : S.toPair.batchEffort + S.atLink.toPair.sizes.start ≤ asks)
include links hopes' rare few
set_option maxHeartbeats 1000000 in
theorem givenLinks (count) : let trees := max S.forest S.atLink.forest
    ∃ g : Ride.Given (B.dressed H first trees) (fun i => (D i).rider) (S.indexScheme.dress S.guardLayout).salted rfl B.tells admits ⟨wide, serves, H.spare, ζ, guess⟩ (sup S.toPair.sizes S.atLink.toPair.sizes) ε moves asks,
      Nonempty (GivenLinks (B.later H L first trees) g count L.opens) := by
  intro trees
  have yes' : S.atLink.passes := Pair.atLink_passes yes total.blank.1.rule
  have all := linked first trees yes small plans links one total hopes hopes' far rare (below_left _ S.atLink.toPair.sizes) (below_right S.toPair.sizes _) (le_max_left _ _) (le_max_right _ _) count
  rw [later_eq] at all ⊢
  obtain ⟨⟨h, -, ⟨k⟩⟩, form, form'⟩ := all
  have le : HidingBounds.Eases ⟨H.opens, H.serves, H.spare, ζ, S.guess H⟩ ⟨wide, serves, H.spare, ζ, guess⟩ := ⟨wider.1, wider.2, le_rfl, le_rfl, shut⟩
  have slots : S.slots < 2 ^ 32 := (of_decide_eq_true yes).2.1
  have eq : S.toPair.batchEffort = S.toPair.sizes.start + 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 := rfl
  have salts w string coins i replace (resalts : Held.Resalts replace) : FreshIn (lawOf (B.dressed H first trees).sample) (fun r => (((B.dressed H first trees).held first w string coins r).map Held.trim,
      (((B.dressed H first trees).strategy · w r), fun i => (D i).rider.attempts w r), ((B.later' H L first trees).strategy · w r), fun number fresh coins =>
      (((B.dressed H first trees).afterLink (B.later' H L first trees) number fresh).held first w string coins r).map fun held => (held.trim.copy, held.attempts))) 32 fun salt both => (both.1.modify i (replace salt), both.2) :=
    freshIn_withSalts fun drawn =>
    have within := within_mono (B.within H first yes) (le_max_left _ S.atLink.forest)
    writes_beside resalts ((((B.dressed H first trees).strategy · w (drawn, default)), fun i => (D i).rider.attempts w (drawn, default)), ((B.later' H L first trees).strategy · w (drawn, default)), fun number fresh coins =>
      (((B.dressed H first trees).afterLink (B.later' H L first trees) number fresh).held first w string coins (drawn, default)).map fun held : Held ℕ => (held.trim.copy, held.attempts))
      (writes_list within.two resalts (length_held ..) (within.offline w string coins drawn) i) fun s =>
      Prod.ext (congrArg (List.map Held.trim) (held_ofUnsalted _ trees _ first w string coins drawn s)) (Prod.ext rfl (Prod.ext rfl
        (funext fun n => funext fun fresh => funext (S.free_of_salts H (B.tables w) L first trees n (B.secret w) string drawn s default fresh))))
  have made m x r : Few ((S.firstAt H m).release ((B.dressed H first trees).committers m x r)) _ _ := few_start (W := B.tables x) first trees yes m (B.secret x) r
  have anew m x r n f : Few (((B.later' H L first trees).after m).release (((B.dressed H first trees).afterLink (B.later' H L first trees) n f).committers m x r)) _ _ :=
    few_renewed (W := B.tables x) (L := L) first trees yes yes' m (B.secret x) r n f
  refine ⟨{
    hides := h.eased le
    form := form
    one := ⟨rfl, rfl, S.index.length_pieces.trans_le (by omega)⟩
    shape i := Ridden.form (fits i) _ (Eq.trans (by cases (D i).front <;> rfl) (beside.back.1 i).2.2)
    rides i := Ridden.hides (fits i) _ (ready' first trees yes one plans total i) (beside.back.1 i).1 (beside.back.1 i).2.1
    salts x s coins i replace kind := fresh_to (salts x s coins i replace kind) (fun v => (v.1, v.2.1)) (fun _ => rfl) fun _ _ => rfl
    apart := beside.back.2.1
    unlike m := ⟨⟨nofun, nofun, rfl, beside.back.2.2.1 true⟩, by rintro _ ⟨⟩; exact ⟨nofun, nofun, rfl, beside.back.2.2.1 false⟩, beside.back.2.2.2 m⟩
    even m x r := ⟨fun _ _ _ _ => ((S.model.once_follows _ _ (sides yes).1 ..).even (cards := fun _ => 0)).salted _,
      by rintro _ ⟨⟩ s _ _ _; exact (((S.at s).safe.once_follows _ _ (sides yes).2 ..).even (cards := fun _ => 0)).salted _, fun _ _ s _ _ _ => ((S.at s).both_follows _ _ yes ..).even.salted _⟩
    turn x r := ⟨Counted.mono (made first x r) (fun _ _ => trivial) (by omega), fun m t texts names =>
      few_le (few_proving (made m x r) slots rfl rfl (S.few_string yes) (few_batch (W := B.tables x) first trees yes m (B.secret x) r t _ _)) (show _ + 37 * S.slots + _ + S.index.counts.sum + _ ≤ _ by omega)⟩ }, ⟨{
    hides := k.eased le
    form := form'
    salts := salts
    draw := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
    unlike m := ⟨⟨nofun, nofun, rfl, fun d => ⟨fun ⟨i, k, o⟩ => (D i).unlinked (label := "link") (by simp) k _ o, (beside.back.2.2.1 true d).2⟩⟩,
      by rintro _ ⟨⟩; exact ⟨nofun, nofun, rfl, fun d => ⟨fun ⟨i, k, o⟩ => (D i).unlinked (label := "link2") (by simp) k _ o, (beside.back.2.2.1 false d).2⟩⟩⟩
    even m x r n fresh := ⟨fun s _ _ _ => ⟨((S.atLink.model.once_follows _ _ (sides yes').1 ..).even (cards := fun _ => 0)).salted _, (((S.atLink.at s).safe.once_follows _ _ (sides yes').2 ..).even (cards := fun _ => 0)).salted _⟩,
      fun _ _ s _ _ _ => ((S.at s).both_follows _ _ yes ..).even.salted _⟩
    turn x r n f := ⟨Counted.step (anew first x r _ f) (fun _ _ => done trivial) (by omega), fun m t texts names =>
      few_le (few_proving (anew m x r n f) slots rfl rfl (S.few_string yes) (few_batch (W := B.tables x) first trees yes m (B.secret x) (S.renewBoth H r.1 f.1, r.2) t _ _)) (show _ + 37 * S.slots + _ + S.index.counts.sum + _ ≤ _ by omega)⟩ }⟩⟩
omit fits beside
set_option maxHeartbeats 800000 in
theorem nodeGood (room : budget.links * L.opens ≤ H.spare) :
    Nonempty ((B.node H L first budget admits).Good ⟨wide, serves, H.spare, ζ, guess⟩ (sup S.toPair.sizes S.atLink.toPair.sizes) L.opens asks) := by
  obtain ⟨g, ⟨k⟩⟩ := givenLinks (D := Empty.elim) (V := nofun) (certs' := nofun) (tails' := nofun) (ε := 0) (moves := 0) first yes one plans total small hopes far shut wider nofun ⟨nofun, nofun, nofun, nofun⟩ links hopes' rare few budget.links
  have eq : S.toPair.batchEffort = S.toPair.sizes.start + 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 := rfl
  have side {a : Release ℕ} (u : ∀ c, Few (a.statement c) 2 Any) : Few (Star.sideOf a) 2 Any := Counted.step (u 1) (fun _ _ => done trivial) le_rfl
  refine ⟨⟨g.hides, g.form, k.hides, k.form, room, fun _ => ⟨⟨nofun, nofun, rfl, rfl⟩, _, rfl, ⟨nofun, nofun, rfl, rfl⟩, show guardWord ≠ KL.given by decide⟩, k.draw, fun m x r => ?_, k.even,
    ⟨g.one.2.2.trans (by omega), fun x r => ⟨⟨(g.turn x r).1, ?_⟩, (g.turn x r).2⟩⟩, k.turn, fun m x r f texts n _ kind => fresh_to (g.form.saltsOnline m x (S.renewBoth H r.1 f.1, r.2) texts n _ kind) (·.1) (fun _ => rfl) fun _ _ => rfl, fun x s c r m => ?_⟩⟩
  · exact g.even m x r
  · exact Counted.step (few_start (W := B.tables x) first (max S.forest S.atLink.forest) yes first (B.secret x) r) (fun _ u => Counted.step (side u.1) (fun _ _ => Counted.step (side u.2) (fun _ _ => Counted.step (S.few_string yes) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)) (by omega)
  have full : r.2.Full 32 := salts_full (x := CodeToy.uniform _) (fun _ => trivial) m
  exact List.forall_mem_cons.2 ⟨fun _ => (full _).trans (by simp [zeroSalts, littleEndian]), List.forall_mem_singleton.2 fun _ => (full _).trans (by simp [zeroSalts, littleEndian])⟩
end Spun.Band
end KL
