-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueBoundServe.lean: bonds and twins pass at any tables that meet the rules. The proofs follow KL/RideJoined, StarServe, RideServe and RideLinkKit. -/
import KL.GlueBound
import KL.GlueRideServe
import KL.FinalStarRoomsServe
noncomputable section
namespace KL.Final.Bound
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open Proof _root_.KL.Final.Joined
variable {setup setup' : Setup} {base base' : Scrolls} {guard : Bool} (t : Bound setup base guard)
theorem form : let D := t.wide; D.B.slots = 1 ∧ (∀ second, D.B.toils second 32) ∧ D.B.index.pieces = D.rider.pick setup.kernel.index.pieces := by
  have light := (honest_plain (S := t.kernel) (Bool.and_eq_true_iff.1 t.planned).1 rfl rfl rfl).1.2.2.1; have slot := (of_decide_eq_true t.beside).1.1
  cases guard
  exacts [⟨slot, light, congrArg (Index.pieces { · with carried := [], spare := 0 }) ((of_decide_eq_true t.beside).2.2.2.2 rfl).1⟩, ⟨slot, light, rfl⟩]
variable (passes : (base.plans setup.schedules.pair).passes setup.kernel.toPair) {W₀} (total : setup.kernel.Totals (base.plans setup.schedules.pair) W₀) {x : t.Hands} (own : setup.kernel.Owes (base.plans setup.schedules.pair) x.1.1 x.1.2)
include passes total own
variable (t' : Bound setup' base' guard) (half : t.root.half guard = t'.root.half guard)
  (kinds' : drawnKinds (t.root.on setup.schedules guard).kinds (Bridge.movesOf (t.root.half guard)) = drawnKinds (t'.root.on setup'.schedules guard).kinds (Bridge.movesOf (t'.root.half guard))) {x' : t'.Hands} (rows : x.2.rows = x'.2.rows)
include half kinds' rows
set_option maxHeartbeats 1000000 in
theorem sitsOn (r d) : let D := t.wide; let D' := t'.wide
    ∃ c, D.B.Hands D.H (D.W x) c (D.mix x) (D.join r (Tied.retape [(t.root.half guard).tail - 1, (t.root.half guard).rows - 1] d)) ∧ ∀ s σ,
      D.B.stack D.H c (!D.front) (D.rider.pick s) σ = D'.rider.part.salted.release [] ((D'.rider.committer x' d).salted σ) ∧
      D.B.stack D.H c D.front (D.rider.pick s) σ = setup.kernel.stack _ ((setup.kernel.workers (base.plans setup.schedules.pair) x.1.1 setup.kernel.bareKinds id id).committers x.1.2 r) D.front s σ := by
  let H := base.plans setup.schedules.pair; let W := x.1.1.mend W₀ (fun _ _ => False) x.1.2; have all : setup.kernel.Totals H W := own.mend total _
  rw [← (Spun.mend_workers H x.1.1 W₀ (fun _ _ => False) x.1.2).1]
  obtain ⟨_, f⟩ := t.fits.2.2; obtain ⟨_, f'⟩ := t'.fits.2.2
  obtain ⟨yes, plan, once, total, -⟩ := f'.side
  have c := (checked setup.accepted).1; have one' := Spun.settled c; have plans' := Guarded.planSides passes
  have sides := Guarded.sides f.passes.1; have plans := Guarded.planSides f.passes.2.1; have sides' := Guarded.sides c.passes
  have leaf {A : System p128} {H : Plans} (u : A.accepts) (v : H.accepts A.toPrograms) {a b} (y : Tape p128 a b) : A.tailOf H (Tied.retape [A.tail - 1, A.rows - 1] y) 1 = tapeLeaf y 1 [A.tail - 1, A.rows - 1] := by
    obtain ⟨tail, two, room, -⟩ := of_decide_eq_true v; have rows := (of_decide_eq_true u).2.2.1
    exact retape_leaf _ two (le_of_eq_of_le (by simp only [volume_cons]; erw [Nat.sub_add_cancel tail, Nat.sub_add_cancel rows]; exact congrArg _ (Nat.mul_one _)) room)
  have tail : t.wide.A.tailOf t.wide.plans (Tied.retape [(t.root.half guard).tail - 1, (t.root.half guard).rows - 1] d) 1 = t'.wide.A.tailOf _ d 1 := by
    cases guard <;> exact (leaf f.side.1 f.side.2.1 d).trans (congrArg (fun h : Half => tapeLeaf d 1 [h.tail - 1, h.rows - 1]) half)
  have draws l s := draws_eq (G := t.kernel.toGround) (G' := t'.kernel.toGround) (kinds'.trans (congrArg (fun h => drawnKinds _ (Bridge.movesOf h)) half.symm)) (tries_mem _ l s)
  have sizes := congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, t.kernel.model.maskShape)) half
  have texts := congrArg (fun h : Half => (({ t.kernel.toPrograms with once := h.part }).alone.once, h.ties.at, (h.tries true).at, h.bound, h.frame)) half
  have data := congrArg (fun h : Half => h.data.leaves h.part) half
  let A := t'.wide.A; let τ := A.tailOf t'.wide.plans d; let copy (_ : List Bytes) (_ : ℕ) := column A.rows (A.wordOf (τ 1) (t'.wide.root x').1); let tries (_ : List Bytes) := A.attemptOnce _ (t'.wide.once x') false (t'.wide.root x') d
  cases guard
  · obtain ⟨-, kinds⟩ := (of_decide_eq_true t.beside).2.2.2.2 rfl
    have fed {setup} {base} (t : Bound setup base false) s : (t.kernel.at s).guardData = t.kernel.guardData ∧ ∀ x, ((t.wide.W x).load s (t.wide.mix x)).2.1 = x.2.rows :=
      ⟨congrArg (fun i : Index => make t.kernel.toGround (rawOf t.kernel.index.counts s) i.made t.kernel.guardData) ((of_decide_eq_true t.beside).2.2.2.2 rfl).1,
        fun x => (clip_congr fun l m => if_pos m).trans x.2.equal.1⟩
    have root s := System.lent (A := (t.kernel.at s).safe) (B := A) ⟨sizes, texts, rfl, (fed t s).1.trans (data.trans (fed t' []).1.symm), fun l s => by have := @draws l s rfl rfl; cases l <;> exact @this⟩ sides.2 yes plan once (total x') guardWord
      (w' := ((t.wide.W x).load s (t.wide.mix x)).2) (w := t'.wide.root x') (((fed t s).2 x).trans (rows.trans ((fed t' []).2 x').symm)) d
    have node := System.lent (A := t.kernel.model) (B := setup.kernel.model) ⟨rfl, rfl, rfl, rfl, fun l s => draws_eq kinds (by have := tries_mem setup.schedules.model l s; cases l <;> exact this) rfl rfl⟩ sides.1 sides'.1
      plans'.1 ⟨(one' []).1.1.1, nofun⟩ all.1 given (w := x.1.2.1) (w' := x.1.2.1) rfl r.1
    let S := setup.kernel.model; let q : t.kernel.model.scheme.Prover := ⟨x.1.2.1, S.tailOf _ r.1 0, fun _ _ => column S.rows (S.wordOf (S.tailOf _ r.1 1) x.1.2.1.1), fun _ => S.attemptOnce _ W.model false x.1.2.1 r.1⟩
    let q' : t.kernel.indexScheme.Prover := ⟨(t.wide.mix x).2, (τ 0, ((t.wide.W x).index · (t.wide.mix x))), copy, tries⟩
    exact ⟨⟨q, fun _ h => Option.some.inj h ▸ q'⟩, hands_of (S := t.kernel) (leaf sides.1 plans.1 r.1) tail node.1 fun s => (root s).1 s, fun s σ => ⟨(release_eq (q := q') σ rfl ⟨rfl, rfl, rfl, rfl, rfl⟩).trans ((root []).2 _ _ _ [] [] σ), node.2 _ _ _ _ _ σ⟩⟩
  have root := System.lent (A := t.kernel.model) (B := A) ⟨sizes, texts, rfl, data, fun l s => by have := @draws l s rfl rfl; cases l <;> exact @this⟩ sides.1 yes plan once (total x') given (w' := t.wide.root x) (w := t'.wide.root x') rows d
  have same s := System.SameOnce.eq (A := (t.kernel.at s).safe) (B := (setup.kernel.at s).safe) ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩ sides.2 sides'.2
  let q := setup.kernel.guardProver H W x.1.2 r.2; let q' : t.kernel.indexScheme.Prover := ⟨x.1.2.2, q.randomness, q.copy, q.attempt⟩
  refine ⟨⟨⟨t.wide.root x, τ 0, copy, tries⟩, fun _ h => Option.some.inj h ▸ q'⟩, fun s next h => root.1 s _ fun u cu => ?_, fun s σ => ⟨root.2 _ _ _ s [] σ, ?_⟩⟩
  · have e : ((t.wide.W x).load s (t.wide.mix x)).2.1 = (W.load s x.1.2).2.1 := congrArg (t.kernel.full x.1.2.2.1) (x.2.index rfl s _ rfl)
    obtain ⟨u, v, w⟩ := System.once_accepts (S := (setup.kernel.at s).safe) sides'.2 plans'.2 (one' s).1.2 (all.2 s) guardWord s (W.load s x.1.2).2 r.2 (next := next [_] (u, [])) fun v ⟨z, cv⟩ =>
      h [_] [_] u v (congrArg₂ (fun τ w => [(given, _, column _ (t.kernel.model.wordOf τ _)), (guardWord, _, column _ (t.kernel.safe.wordOf _ w))]) tail e) ⟨Eq.mpr (congrArg (t.kernel.model.CpIndex _ · u) tail) cu, z, cv.trans (by rw [← e]; rfl)⟩
    exact ⟨u, v, fun point second l => ⟨(w point second l).1, Eq.mpr (congrArg (Iop.Verifier.Accepts _ _ · _ _) (congrFun₂ ((same s).1 false second) ..)) (w point second l).2⟩⟩
  exact release_eq (q := q') (q' := q) σ (congrArg ({ · with label := "safeguard", linkLabel := "link2", sampleLabel := "sample2" }) (same []).2.1) ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem passesOn (hash blank some) {A : Star.Node ℕ} {z r'} (r : _ × Salts) (d : _ × Salts) (o : _ × Salts) (full : r.2.Full 32 ∧ d.2.Full 32 ∧ o.2.Full 40) (name : A.first.Name = ℕ) (string : A.first.randomString = setup.kernel.index.pieces) :
    let h := endRule.on hash; let B := t.wide.bond some; let S : Spun p128 := setup.kernel; let s := (drawString S.index.pieces).evaluate h; let c := (S.workers (base.plans setup.schedules.pair) x.1.1 S.bareKinds id id).committers x.1.2 r.1
    let both := (Ride.released A.honest z r').evaluate h; let a := (A.sides z r').evaluate h; let b := ((t'.wide.stock blank).release x' d).evaluate h
    both ≍ ((S.stack _ c false s r.2).evaluate h, (S.stack _ c true s (upper r.2)).evaluate h) →
    t.wide.Passes h (Star.filed guard both.1.commitment (Ride.shownBy both) b.1 ((B.make (x, r.1, Tied.retape [(t.root.half guard).tail - 1, (t.root.half guard).rows - 1] d.1) o a.1 (B.order b.2 a.2)).evaluate h)) := by
  intro h B S s c both a b e
  obtain ⟨_, f⟩ := t.fits.2.2; obtain ⟨slot, light, pieces⟩ := t.form
  have ea : a = (s, fun second => bif second then (Star.sideOf both.2).evaluate h else (Star.sideOf both.1).evaluate h) := by simp only [a, Star.Node.sides, evaluate_bind, evaluate_pure, string]; rfl
  let root := ((t'.wide.stock blank).part.salted.release [] (((t'.wide.stock blank).committer x' d.1).salted d.2)).evaluate h
  have eb : b = ((root.commitment, root.weightsFile, root.namesFile 1), (Star.sideOf root).evaluate h) := by simp only [b, Star.Stock.release, evaluate_bind, evaluate_pure]; rfl
  have up : (upper r.2).Full 32 := fun j => (full.1 _).trans (by simp [zeroSalts])
  obtain ⟨c', hands, made⟩ := sitsOn t passes total own t' half kinds' rows r.1 d.1
  rw [ea, eb]; clear_value both; clear ea; revert both; generalize A.first.Name = N at name; subst name; intro both e; replace e := eq_of_heq e
  have k {σ σ' a b side} := (@Ridden.passes' _ _ _ _ _ _ ⟨f.passes.1, f.passes.2.1, f.passes.2.2.1⟩ slot light _ (searchesFind_on hash) x r.1 _ some (f.meets x) o full.2.2 s
    ((congrArg (fun l => (drawString l).evaluate h) pieces).trans (by cases guard <;> rfl)) _ hands σ σ' · a b · side)
  cases guard
  · exact k (a := both.1) (b := root) ⟨full.1, full.2.1⟩ ⟨(congrArg (·.evaluate h) (made s _).2).trans (congrArg Prod.fst e).symm, congrArg (·.evaluate h) (made s _).1⟩ ⟨rfl, rfl⟩
  · exact k (a := root) (b := both.2) ⟨full.2.1, up⟩ ⟨congrArg (·.evaluate h) (made s _).1, (congrArg (·.evaluate h) (made s _).2).trans (congrArg Prod.snd e).symm⟩ ⟨rfl, rfl⟩
end KL.Final.Bound
