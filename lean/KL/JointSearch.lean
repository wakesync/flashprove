-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JointSearch.lean: commitments alone, with one proof each, at the start of any service. -/
import KL.JointLay
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Joint
open VerifiableInference Ride Counted Star
open Kits (Cover)
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
variable {I : Interface} {X : Type} {n : ℕ}
/-- More files after the start. -/
def adding (c : Star.Layer I) (a : RA (Commitment × I.Published × c.State)) (more : RA X) : World RA (I.also X) := (also c X).world (a.bind fun y => more.bind fun f => .done (y.1, (y.2.1, f), y.2.2))
def Bare (c : Star.Layer I) (a : RA (Commitment × I.Published × c.State)) : Prop := ∀ h, ∀ y ∈ (a.run h).support, c.laid y.2.2 = fun _ => none
variable {c c' : Star.Layer I} {a a' admits b q p ε}
theorem adding_below {more : RA X} {cost} (near : Below (c.world a) (c'.world a') ⟨admits, b, q + cost, p⟩ ε) (few : more.QueryBound cost) (bare : Bare c a) (bare' : Bare c' a') :
    Below (adding c a more) (adding c' a' more) ⟨admits, b, q, p⟩ ε := fun run E => by
  let w : Cover I (I.Published × X) := ⟨Unit, fun y => more.bind fun f => .done ((y, f), ()), fun _ _ => none, fun _ _ => (), fun _ _ => id, fun _ _ => id⟩
  have steps (c : Star.Layer I) u v : ∀ (D : Adversary (I.also X)) k view s, ((w.upon c).world u).steps run.scheduler D k view ((), s) = ((also c X).world v).steps run.scheduler D k view s := fun D => by
    induction D with
    | «stop» => exact fun _ _ _ => rfl
    | sample _ _ ih => exact fun _ _ _ => congrArg _ (funext fun _ => ih ..)
    | query x _ ih =>
      intro _ _ s
      show (ask (c.laid s x) x _).bind _ = (ask (c.laid s x) x _).bind _
      cases c.laid s x; exacts [congrArg (RandomizedOracleAlgorithm.query x) (funext fun _ => ih ..), ih ..]
    | askPart _ _ _ ih => exact fun _ _ _ => (Ride.assoc ..).trans (congrArg _ (funext fun ⟨y, _⟩ => by cases y <;> exact ih ..))
    | nextBatch _ ih =>
      rintro (_ | _) view _; · rfl
      simp only [World.steps]; cases run.scheduler view; exacts [rfl, (Ride.assoc ..).trans (congrArg _ (funext fun _ => ih ..))]
  have e {c : Star.Layer I} {a} (bare : Bare c a) : Prob (((w.upon c).world (w.begin c a)).experiment run.scheduler run.adversary run.batchCount) E = Prob ((adding c a more).experiment run.scheduler run.adversary run.batchCount) E :=
    MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · E) <| ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).trans <|
      Eq.trans (bind_on fun y m => by
        rw [bare h y m, values_none]
        exact congrArg (RandomizedOracleAlgorithm.run h) ((Ride.assoc ..).trans ((Ride.assoc ..).trans (Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun _ => (steps ..).symm)))))))
      ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)).symm
  exact e bare ▸ e bare' ▸ Cover.near (w := w) near.near (fun _ => qb_done few _) run E
/-- The ID and both files of each. -/
def posts (K : Fin n → Stock) (y : ∀ j, (K j).Root) : RA (Fin n → Posted) := each fun j => ((K j).make (y j)).bind fun a => .done a.2.1
variable {K : Fin n → Stock} {room : Fin n → ℕ} {abort once} (good : ∀ j, (K j).Good (room j) abort once)
include good
attribute [local irreducible] Under
theorem post_bound (j y) : (((K j).make y).bind fun a => .done a.2.1).QueryBound (once.start + 2) :=
  qb_done (Nat.zero_add (once.start + 2) ▸ ManyProofsKit.qb_bind (withSalts_noQuery (good j).draw ..) fun d => qb_done (FewAlg.queryBound ((good j).asks y d.1 d.2).2) _) _
theorem posts_bound (y) : (posts K y).QueryBound (n * (once.start + 2)) := qb_each fun _ => post_bound good ..
/-- **Near worlds stay near** if one shows the commitments and the other blank ones. -/
theorem posts_below (y) (near : Below (c.world a) (c'.world a') ⟨admits, b, q + n * (once.start + 2), p⟩ ε) (bare : Bare c a) (bare' : Bare c' a') {start turn Q}
    (few : a.QueryBound start ∧ ∀ σ, (∀ x, (c.batch σ x).QueryBound turn) ∧ ∀ i x, (c.part σ i x).QueryBound 0) (all : start + (q + b * turn) + n * (once.start + 2) ≤ Q) :
    Below (adding c a (posts K y)) (adding c' a' (posts K fun j => (K j).blank)) ⟨admits, b, q, p⟩ (ε + n * rootError abort once Q) := by
  refine Below.trans (fun run E => ?_) (adding_below near (posts_bound good _) bare bare')
  have e (more : RA (Fin n → Posted)) : (adding c a more).experiment run.scheduler run.adversary run.batchCount = a.bind fun y => more.bind fun f =>
      (adding c a (.done f)).steps run.scheduler (run.adversary y.1 (y.2.1, f)) run.batchCount { commitment := y.1, published := (y.2.1, f) } y.2.2 :=
    (Ride.assoc ..).trans (congrArg _ (funext fun _ => (Ride.assoc ..).trans (congrArg _ (funext fun f => Kits.steps_start (adding c a (.done f)) ..))))
  rw [e, e]
  refine (Under.each (c := once.start + 2) (q := start + (q + b * turn)) (Z := Unit) (fun j => ?_) fun _ _ => ⟨post_bound good .., post_bound good ..⟩).use (fun _ => ()) le_rfl few.1 (fun _ f => qb_mono _
    (steps_bound (W := adding c a (.done f)) (fun _ _ => trivial) (fun σ x => by show (ask _ ..).QueryBound 1; cases (also c _).laid σ x; exacts [fun _ => trivial, trivial]) (few.2 · |>.1) (few.2 · |>.2) _ _ _ _ _ _ _ (run.bounded ..))
    (Nat.add_le_add_left (Nat.mul_le_mul_right turn run.few) _)) E
  have := ((root_hop (good j) (y j) (lists := []) nofun (Nat.zero_le _) Q).mono all).then (c := 0) (fun _ : Unit => ()) (k := fun _ x => .done x.1) fun _ _ => trivial
  simp only [Stock.shown, Ride.assoc] at this; exact this
omit good
/-- A service and a simulator's program that show more are such worlds. -/
theorem adding_service (s : Service I) (more : RA X) : (s.also fun _ => more).world = adding (plainly s) s.start more := rfl
theorem adding_program {A B} (P : Program I A B) (told) (more : RA X) : (P.also fun _ => more).world told = adding (P.layer told) (P.begin told) more := by
  simp only [Program.world, Program.begin, Program.also, adding, Ride.assoc]; rfl
set_option exponentiation.threshold 600 in
theorem searchError_le [Lifetime] {Q} (few : n ≤ 16) (all : Q ≤ Lifetime.turns * 2 ^ 57) : n * rootError 0 ⟨2 * 2 ^ 20 + 1, 4 * 2 ^ 20 + 2, 2 ^ 20, 1, 2 ^ 48, 0⟩ Q ≤ Lifetime.turns / 2 ^ 168 := by
  simp only [rootError, Compiler.hidingError, unloaded le_rfl, mul_zero, add_zero, zero_add]
  grw [few, all]
  over_turns
/-- None at all. -/
abbrev noStock : Fin 0 → Stock := fun j => j.elim0
def noRoot (j) : (noStock j).Root := j.elim0
def noGood (j) : (noStock j).Good 0 0 ⟨2 * 2 ^ 20 + 1, 4 * 2 ^ 20 + 2, 2 ^ 20, 1, 2 ^ 48, 0⟩ := j.elim0
end FlashProve.Compiler.Joint
