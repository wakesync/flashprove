-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardRootsGood.lean: what hiding asks of roots and bonds in a yard, and the row of the weights' copies with them. -/
import KL.YardRootsAhead
import KL.YardOpen
import KL.YardModel
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yard.Roots
open VerifiableInference Ride Counted Star Kits Keys Function
open RandomizedOracleAlgorithm (each)
variable {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail} {R : Y.Roots} {h : Hash}
variable (R) in
/-- **What hiding asks of roots and bonds**; the bonds open a copy at so many places at most. -/
structure Good (places : ℕ) (room : Fin R.m → ℕ) (abort guess : ℝ≥0∞) (once : ProverSizes) (moves asks cost : ℕ) where
  stock : ∀ j, (R.stock j).Good (room j) abort once
  bond : ∀ e, (R.bond e).Good guess moves asks
  shapes : ∀ e, ((R.bond e).copy false).2 = (Y.model.part false).copy.2 ∧ ((R.bond e).copy true).2 = (R.stock (R.stockOf e)).part.copy.2
  few : ∀ τ : Fin R.k → Tosses, (∀ n, ((List.finRange R.k).flatMap fun e => if R.slot e = n then (R.bond e).lists (τ e) false else []).flatten.toFinset.card ≤ places) ∧
    ∀ j, ((List.finRange R.k).flatMap fun e => if R.stockOf e = j then (R.bond e).lists (τ e) true else []).flatten.toFinset.card ≤ room j
  /-- First bytes tell bonds from batches, and labels tell both from roots. -/
  named : ∀ e, (R.bond e).label = "batch" ∧ ∀ i m, KL.Unrelated (R.bond e).configuration ((Y.desk i).Q m).configuration
  labels : ∀ j, ∀ l ∈ [(R.stock j).part.label, (R.stock j).part.sampleLabel], Ride.Fit l ∧ l ≠ "batch"
  plain : ∀ e D o s side, (∀ c, ((R.bond e).tries D o s side c).2.EvenLeaves) ∧ Few ((R.bond e).make D o s side) cost fun _ => True
/-- At the weights z the data fit copy and root, and first attempts are seldom dropped. -/
def Ready (s : R.Secrets) (z : Y.model.Root) (abort : ℝ≥0∞) : Prop := ∀ e h μ, ∀ a ∈ ((Y.model.make Y.trees Y.leaves false z μ).run h).support, ∀ b ∈ (((R.stock (R.stockOf e)).make (s.y _)).run h).support,
  let B := R.bond e; let both := B.order b.2.2 fun _ => (side a).evaluate h; let D := s.data e a.1 b.1
  (∀ τ, B.Fits τ [] both D) ∧ ∑' t, PMF.uniformOfFintype B.Tape t * (B.attempts D t [] (both false).data (both true).data false).2.dropped ≤ abort
variable (s : R.Secrets) (any : Y.Print)
theorem service_eq (x : Y.Secrets) : (service s x).world.at h = ((bonded s (served x) x.2 fun σ link _ => Y.model.make Y.trees Y.leaves link x.1 σ.first).world (opening s (served x))).at h := by
  simp only [World.at, Service.world, Star.Layer.world, bonded, Deck.layer]; congr 1
  · simp only [service, Yard.service, opening, Ground.start, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]; rfl
  funext σ b; simp only [service, Yard.service, served, bind, pure, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]; erw [← turn_eq]; rfl
theorem drafted_batch (x w : Y.Secrets) (σ b) : (((drafting x w).lazy w.2 w.1).batch σ b).run h = (((Y.program w).layer (Y.tells x)).batch σ b).run h := by
  simp only [Deck.layer, Program.layer, Yard.program, drafting, Ride.run_bind]; rfl
theorem program_below (x w : Y.Secrets) (limits) : Below ((bonded s (drafting x w) w.2 fun σ link _ => Y.model.make Y.trees Y.leaves link w.1 σ.1.1.first).world (opening s (drafting x w))) ((program s w).world (Y.tells x)) limits 0 := .of_along fun h => by
  refine ⟨fun _ _ _ σ σ' => σ' = ((σ.1.1, σ.2), σ.1.2), ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
  · rintro _ _ _ σ _ y rfl; exact .of (run_ask ..) (run_ask ..) (.pure ⟨rfl, rfl⟩)
  · rintro _ _ _ σ _ b - rfl
    refine .of ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) ((drafted_batch x w σ.1 b).trans (Ride.run_bind ..))).trans (PMF.bind_bind ..))) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (.both fun u _ => ?_)
    refine .of ((PMF.pure_bind ..).trans (Ride.run_bind ..)) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (.both fun _ _ => .pure ⟨rfl, rfl⟩)
  · rintro _ _ _ σ _ t a rfl
    simp only [World.at, Star.Layer.world, bonded, Program.layer, program, drafting]
    cases σ.1.2[t]? <;> simp only [Option.elim, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]; exacts [.pure ⟨rfl, rfl⟩, .both fun _ _ => .pure ⟨rfl, rfl⟩]
  have e : ((program s w).world (Y.tells x)).start.run h = ((master Tail (Y.model.part false).anchor.2.leaves).run h).bind fun μ => ((roots s).run h).bind fun made => PMF.pure (default, fun j => (made j).2.1, (((bare μ, fun _ _ => none), made), [])) := by
    simp only [Star.Layer.world, Program.begin, program, Yard.program, Ground.start, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]; rfl
  exact .of (Ride.run_bind ..) e (.both fun _ _ => .of (Ride.run_bind ..) rfl (.both fun _ _ => .pure ⟨rfl, rfl, rfl⟩))
variable {places room abort guess once' M asks' cost} (good' : R.Good places room abort guess once' M asks' cost)
include good' in
theorem files_asks (U) : (files s any U).QueryBound (R.m * (once'.start + 2) + R.k * (cost + 2)) :=
  ManyProofsKit.qb_bind (qb_each fun j => Nat.zero_add (once'.start + 2) ▸ ManyProofsKit.qb_bind (withSalts_noQuery (good'.stock j).draw ..) fun d => qb_done (FewAlg.queryBound ((good'.stock j).asks _ d.1 d.2).2) _) fun _ =>
    qb_done (qb_each fun e => qb_mono _ (ManyProofsKit.qb_bind (own_quiet _) fun _ => ManyProofsKit.qb_bind (m := 2) (by exact fun _ _ => trivial) fun _ => FewAlg.queryBound (good'.plain ..).2) (by omega)) _
include good' in
theorem files_avoid {ok} (lets : Lets' h ok) (seals : Seals ok) (off : ∀ y, ¬First y → ok y) (own : ∀ e d, ok (first ((R.bond e).configuration ++ d))) (U) : Avoids h ok (files s any U) := by
  refine (Avoids.each fun j => Stock.avoids_make lets (good'.stock j) (fun y b => off y (begins_off (good'.labels j) y b)) _).bind fun made _ => (Avoids.each fun e => (Avoids.quiet (own_quiet _)).bind fun o _ =>
    (Avoids.step (only_side (lets.statement _ _ _ _))).bind fun u _ => Avoids.step ?_).map _
  refine ((only_hash (seals 23 (by decide) _)).bind ((only_hash (by simp only [List.append_assoc]; exact seals 6 (by decide) _)).bind ((only_hash (seals 26 (by decide) _)).bind ((only_hash (seals 24 (by decide) _)).bind ((lets.tagged 22 _).bind (only_pure _)))))).bind
    ((lets.write (good'.plain ..).1 (fun _ => ?_) _ _).bind (only_pure _))
  rw [(good'.named e).1]; exact own e _
variable {x : Y.Secrets} {bounds sizes once moves asks} (good : Y.Good x bounds sizes once moves asks) (g : ∀ link, LoneGood (Y.model.store link) Y.second (modelDesk x) Y.verdictOf [] Y.trees Y.leaves x.1 Y.model.blank bounds sizes once asks) (most : ℕ)
def place (e : Fin R.k) : Fin Y.size := ⟨R.slot e, by have := R.early e; show _ < _ - 1 + 1 + _; omega⟩
variable (R) in
abbrev onRow : Star Report := ⟨Y.size, R.m, R.k, fun e => ((Lode.thin g (Y.firsts none - 1) (Y.links none) most).life e).node, R.stock, R.bond, place, R.stockOf⟩
abbrev Secrets.onRow (b : Bool) : (Lode.star g (Y.firsts none - 1) (Y.links none) most (R.onRow g most) place).Secrets := ⟨fun _ => b, s.y, s.data⟩
theorem files_eq (b U) : (Lode.rooted (s.onRow g most b) U).run h = (files s any U).run h := by
  simp only [Lode.rooted, files, bonds, roots, Joint.filesFrom, Ride.run_bind, each_sure, PMF.pure_bind, RandomizedOracleAlgorithm.run]
  refine congrArg _ (funext fun made => congrArg (PMF.bind · _) ?_)
  refine (each_map (h := h) (h' := h) (fun _ => id) fun e => ?_).trans (PMF.map_id _)
  have w : wide any U (R.slot e) = U (place e) := dif_pos (place (R := R) e).2
  simp only [tie, w, Ride.run_bind, run_step, PMF.pure_bind, PMF.map_id]
  simp only [side, Lode.side]
include good good'
theorem jointGood : Nonempty (Joint.Good (Lode.star g (Y.firsts none - 1) (Y.links none) most (R.onRow g most) place) (Joint.First (Lode.thin g (Y.firsts none - 1) (Y.links none) most)) room abort guess once' M asks') := by
  refine ⟨good'.stock, good'.bond, fun e c => ?_, fun τ j => ?_, fun e y ⟨d, u⟩ => ?_, Joint.First.form⟩
  · unfold Bond.order; rw [show (R.bond e).front = false from R.behind e]; cases c; exacts [(good'.shapes e).1.trans (congrArg (·.2) (good.model.copied _).1.1).symm, (good'.shapes e).2]
  · have := (good'.few τ).2 j; simpa only [Star.atStock, R.behind, Bool.not_false] using this
  have is : First y := ⟨_, u.trans (by rw [show (R.bond e).label = _ from (good'.named e).1]; rfl)⟩
  refine ⟨?_, fun j b => begins_off (good'.labels j) y b is⟩
  rintro ⟨i, ⟨m, d', v⟩ | ⟨_ | _, b⟩⟩
  · have fit : Ride.Fit "batch" := by simp [Ride.Fit]; decide
    rw [show (((Lode.thin g _ _ most).life i).Q m).label = "batch" from ((g false).desk.plain m).1, u, show (R.bond e).label = _ from (good'.named e).1] at v
    exact ((good'.named e).2 m.1 _).ne _ _ ((chainInput_inj length_zeros length_zeros fit fit v).2.2.trans (List.append_assoc ..))
  · exact (good.model.begins _ y b).1 is
  · exact begins_off (by simp [Lode.life, Ride.Fit]; decide) y b is
omit good' in
theorem jointReady {c} {φ} (b : Bool) (r : Ready s ((g false).secret b) abort) : Joint.Ready (Joint.preOn (K := Lode.thin g (Y.firsts none - 1) (Y.links none) most) (c := c) (R.onRow g most) place φ fun _ => b) (s.onRow g most b) abort := fun e h w m u v => by
  obtain ⟨w, k, m⟩ := mem_bind m; obtain ⟨t, m', rfl⟩ := mem_map_run m
  rw [each_sure, PMF.mem_support_pure_iff] at m'; subst m'
  obtain ⟨p, q⟩ := (Joint.mem_begun k).2 (place e)
  have no : decide (Y.firsts none - 1 < (place (R := R) e).1) = false := decide_eq_false (by have := R.early e; show ¬_ < R.slot e; omega)
  have mem : ((w.2 (place e)).1, (w.2 (place e)).2.2.1) ∈ ((Y.model.make Y.trees Y.leaves (decide (Y.firsts none - 1 < (place (R := R) e).1)) ((g false).secret b) (w.1 (0 : Fin 2))).run h).support := by
    simp only [Lode.make, Ride.run_bind, run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run]
    exact (PMF.mem_support_bind_iff ..).2 ⟨_, p, (PMF.mem_support_pure_iff ..).2 (by rw [q]; simp only [Life.made, evaluate_bind, evaluate_pure]; rfl)⟩
  have := r e h _ _ (no ▸ mem) u v
  have nil : (w.2 (place e)).2.1 = [] := by rw [q]; simp only [Life.made, evaluate_bind, evaluate_pure]; rfl
  have len : ((Lode.thin g (Y.firsts none - 1) (Y.links none) most).life (place e)).lengths.1 = (Y.model.part false).indexLength := (good.model.copied _).1.2.2.2
  have same : (R.bond e).order u.2.2 ((Joint.sides ((Lode.thin g (Y.firsts none - 1) (Y.links none) most).life (place e)).lengths (w.2 (place e)).2).evaluate h).2 = (R.bond e).order u.2.2 fun _ => (side ((w.2 (place e)).1, (w.2 (place e)).2.2.1)).evaluate h := funext fun k => by
    unfold Bond.order; split; swap; · rfl
    rename_i a; cases a.trans (R.behind e); simp only [Joint.sides, side, cond, evaluate_bind, evaluate_pure, len]
  have s1 : ((Joint.sides ((Lode.thin g (Y.firsts none - 1) (Y.links none) most).life (place e)).lengths (w.2 (place e)).2).evaluate h).1 = [] := by simp only [Joint.sides, evaluate_bind, evaluate_pure, nil]
  dsimp only; erw [same, s1]; exact this
end FlashProve.Compiler.Yard.Roots
