-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BoundOnCopy.lean: a twin passes on a copy of the weights that any tables made, if its prover knows the copy's tail. After KL/BoundNamed. -/
import KL.BoundNamed
import KL.KeysStack
noncomputable section
namespace KL.Final.Bound
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted Proof _root_.KL.Final.Joined
variable {setup setup' : Setup} {base base' : Scrolls} (t : Bound setup base false) (first : Bool → Bytes) (passes : (base.plans setup.schedules.pair).passes setup.kernel.toPair) (x : t.Hands)
  (t' : Bound setup' base' false) (told : t.told = t'.told) {x' : t'.Hands} (rows : x.2.rows = x'.2.rows)
include passes told rows
set_option maxHeartbeats 2000000 in
theorem passesOnStack (hash blank some) (E : Stack p128) (side : E.guard = false) (y : E.Root) (same : (setup.kernel.named (setup.kernel.rebound first setup.kernel.describe)).model.SameOnce E.A) (holds : x.1.2.1.1 = (E.root y).1)
    (firm : E.A.accepts ∧ E.H.accepts E.A.toPrograms ∧ E.A.OneSetting ∧ E.A.Total E.H E.W) (u : E.Drawn × Salts) (r) (tail : setup.kernel.model.tailOf (setup.kernel.plansOf (base.plans setup.schedules.pair) false) (Prod.fst r) 1 = E.A.tailOf E.H u.1 1)
    (d : _ × Salts) (o : _ × Salts) (full : u.2.Full 32 ∧ d.2.Full 32 ∧ o.2.Full 40) (files : ProofFiles) : let h := endRule.on hash; let B := t.wide.bond some
    let a := (E.store.release y u).evaluate h; let b := ((t'.wide.stock blank).release x' d).evaluate h; files.weights = a.weightsFile ∧ files.names = a.namesFile 1 →
    (t.wideAt first).Passes h (Star.filed false a.commitment files b.1 ((B.make (x, r, Tied.retape [t.told.1.tail - 1, t.told.1.rows - 1] d.1) o [] (B.order b.2 fun _ => (Star.sideOf a).evaluate h)).evaluate h)) := by
  intro h B a b shown
  have half : t.root.half false = t'.root.half false := congrArg (·.1) told
  have kinds' : drawnKinds (t.root.on setup.schedules false).kinds (Bridge.movesOf (t.root.half false)) = drawnKinds (t'.root.on setup'.schedules false).kinds (Bridge.movesOf (t'.root.half false)) := congrArg (·.2) told
  let D := t.wideAt first; let S := setup.kernel.named (setup.kernel.rebound first setup.kernel.describe)
  obtain ⟨_, f⟩ := t.fits.2.2; obtain ⟨_, f'⟩ := t'.fits.2.2; obtain ⟨slot, light, pieces⟩ := t.form
  obtain ⟨yes, plan, once, total, -⟩ := f'.side
  have c := (checked setup.accepted).1; have plans' := Guarded.planSides (S := S) (PairPlans.passes_named _ _ passes)
  have sides := Guarded.sides (S := D.B) (Pair.passes_named _ _ f.passes.1); have plans := Guarded.planSides f.passes.2.1; have sides' := Guarded.sides (S := S) (Pair.passes_named _ _ c.passes)
  have leaf {A : System p128} {H : Plans} (u : A.accepts) (v : H.accepts A.toPrograms) {a b} (y : Tape p128 a b) : A.tailOf H (Tied.retape [A.tail - 1, A.rows - 1] y) 1 = tapeLeaf y 1 [A.tail - 1, A.rows - 1] := by
    obtain ⟨tail, two, room, -⟩ := of_decide_eq_true v; have rows := (of_decide_eq_true u).2.2.1
    exact retape_leaf _ two (le_of_eq_of_le (by simp only [volume_cons]; erw [Nat.sub_add_cancel tail, Nat.sub_add_cancel rows]; exact congrArg _ (Nat.mul_one _)) room)
  have tail' : t.wide.A.tailOf t.wide.plans (Tied.retape [(t.root.half false).tail - 1, (t.root.half false).rows - 1] d.1) 1 = t'.wide.A.tailOf _ d.1 1 :=
    (leaf f.side.1 f.side.2.1 d.1).trans (congrArg (fun h : Half => tapeLeaf d.1 1 [h.tail - 1, h.rows - 1]) half)
  have draws l s := draws_eq (G := t.kernel.toGround) (G' := t'.kernel.toGround) (kinds'.trans (congrArg (fun h => drawnKinds _ (Bridge.movesOf h)) half.symm)) (tries_mem _ l s)
  have sizes := congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, t.kernel.model.maskShape)) half
  have texts := congrArg (fun h : Half => (({ t.kernel.toPrograms with once := h.part }).alone.once, h.ties.at, (h.tries true).at, h.bound, h.frame)) half
  have data := congrArg (fun h : Half => h.data.leaves h.part) half
  let A := t'.wide.A; let τ := A.tailOf t'.wide.plans d.1; let copy (_ : List Bytes) (_ : ℕ) := column A.rows (A.wordOf (τ 1) (t'.wide.root x').1); let tries (_ : List Bytes) := A.attemptOnce _ (t'.wide.once x') false (t'.wide.root x') d.1
  obtain ⟨-, kinds⟩ := (of_decide_eq_true t.beside).2.2.2.2 rfl
  have fed {setup} {base} (t : Bound setup base false) s : (t.kernel.at s).guardData = t.kernel.guardData ∧ ∀ x, ((t.wide.W x).load s (t.wide.mix x)).2.1 = x.2.rows :=
    ⟨congrArg (fun i : Index => make t.kernel.toGround (rawOf t.kernel.index.counts s) i.made t.kernel.guardData) ((of_decide_eq_true t.beside).2.2.2.2 rfl).1, fun x => (clip_congr fun l m => if_pos m).trans x.2.equal.1⟩
  have root s := System.lent (A := (D.B.at s).safe) (B := A) ⟨sizes, texts, rfl, (fed t s).1.trans (data.trans (fed t' []).1.symm), fun l s => by have := @draws l s rfl rfl; cases l <;> exact @this⟩ sides.2 yes plan once (total x') guardWord
    (w' := ((D.W x).load s (D.mix x)).2) (w := t'.wide.root x') (((fed t s).2 x).trans (rows.trans ((fed t' []).2 x').symm)) d.1
  have near : D.B.model.SameOnce S.model := ⟨rfl, rfl, rfl, rfl, fun l s => draws_eq kinds (by have := tries_mem setup.schedules.model l s; cases l <;> exact this) rfl rfl⟩
  have node := System.lent (A := D.B.model) (B := E.A) (near.trans same) sides.1 firm.1 firm.2.1 firm.2.2.1 firm.2.2.2 given (w := E.root y) (w' := x.1.2.1) holds u.1
  let q : D.B.model.scheme.Prover := ⟨x.1.2.1, E.A.tailOf _ u.1 0, fun _ _ => column E.A.rows (E.A.wordOf (E.A.tailOf _ u.1 1) (E.root y).1), fun _ => E.A.attemptOnce _ E.W false (E.root y) u.1⟩
  let q' : D.B.indexScheme.Prover := ⟨(D.mix x).2, (τ 0, ((D.W x).index · (D.mix x))), copy, tries⟩
  have hands : D.B.Hands D.H (D.W x) ⟨q, fun _ h => Option.some.inj h ▸ q'⟩ (D.mix x) (D.join r (Tied.retape [(t.root.half false).tail - 1, (t.root.half false).rows - 1] d.1)) :=
    hands_of (S := D.B) ((leaf sides.1 plans.1 r.1).trans tail) tail' node.1 fun s => (root s).1 s
  let made := ((t'.wide.stock blank).part.salted.release [] (((t'.wide.stock blank).committer x' d.1).salted d.2)).evaluate h
  have eb : b = ((made.commitment, made.weightsFile, made.namesFile 1), (Star.sideOf made).evaluate h) := by simp only [b, Star.Stock.release, evaluate_bind, evaluate_pure]; rfl
  have k := @Ridden.passes' _ _ _ _ D _ ⟨Pair.passes_named _ _ f.passes.1, PairPlans.passes_named _ _ f.passes.2.1, fun s => ⟨(f.passes.2.2.1 s).1, ⟨(f.passes.2.2.1 s).2.1⟩⟩⟩ slot (fun s => Pair.toils_named _ _ (light s)) _ (searchesFind_on hash) x r _ some (f.meets x) o full.2.2 []
    ((congrArg (fun l => (drawString l).evaluate h) pieces).trans rfl) _ hands u.2 d.2 ⟨full.1, full.2.1⟩ a made ⟨congrArg (·.evaluate h) ((node.2 _ _ _ _ [] _).trans (by obtain ⟨_, _, _, _, _, _, _⟩ := E; cases side; rfl)),
      congrArg (·.evaluate h) ((release_eq (q := q') d.2 rfl ⟨rfl, rfl, rfl, rfl, rfl⟩).trans ((root []).2 _ _ _ [] [] d.2))⟩ (B.order ((Star.sideOf made).evaluate h) fun _ => (Star.sideOf a).evaluate h) ⟨rfl, rfl⟩
  rw [eb]; simp only [Star.filed, cond, shown.1, shown.2]; exact k
end KL.Final.Bound
