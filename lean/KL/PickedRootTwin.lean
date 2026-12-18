-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedRootTwin.lean: a twin passes beside a kit and a root under any bytes. After KL/BoundNamed and KL/FinalRootsOnce. -/
import KL.PickedRootSystem
noncomputable section
namespace KL
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
/-- A twin, where the kit's stack has these first bytes and this frame. -/
def Ridden.beside {p} [Big p] {X R} (D : Ridden p X R) (r : RootSeal) (first frame : Bytes) : Ridden p X R := let N : Names D.B.Mode := ⟨first, r.oneTime, frame, r.frame, fun _ => r.batch⟩
  { D.under r with B := D.B.named N, W x := (D.W x).named N }
namespace Picked.Root
open KL.Final KL.Final.Proof KL.Final.Bound _root_.KL.Final.Joined
variable {setup setup' : Final.Setup} {base base' : Scrolls} (t : Bound setup base false) (N : Names setup.Places) (r : RootSeal)
section
variable (passes : (base.plans setup.schedules.pair).passes setup.kernel.toPair) {W₀} (total : setup.kernel.Totals (base.plans setup.schedules.pair) W₀) {x : t.Hands} (own : setup.kernel.Owes (base.plans setup.schedules.pair) x.1.1 x.1.2)
  (t' : Bound setup' base' false) (told : t.told = t'.told) (bare : (t'.root.half false).part.near = none) {x' : t'.Hands} (rows : x.2.rows = x'.2.rows) (batch : Bytes)
include passes total own told bare rows
set_option maxHeartbeats 2000000 in
theorem sits (q d) : let D := t.wide.beside r N.bound N.frame; let D' := t'.wide.under { r with batch }; let S := setup.kernel.named N
    ∃ c, D.B.Hands D.H (D.W x) c (D.mix x) (D.join q (Tied.retape [(t.root.half false).tail - 1, (t.root.half false).rows - 1] d)) ∧ ∀ s σ,
      D.B.stack D.H c true [] σ = D'.rider.part.salted.release [] ((D'.rider.committer x' d).salted σ) ∧
      D.B.stack D.H c false [] σ = S.stack _ ((S.workers (base.plans setup.schedules.pair) (x.1.1.named N) S.bareKinds id id).committers x.1.2 q) false s σ := by
  intro D D' S
  have half : t.root.half false = t'.root.half false := congrArg (·.1) told
  have kinds' : drawnKinds (t.root.on setup.schedules false).kinds (Bridge.movesOf (t.root.half false)) = drawnKinds (t'.root.on setup'.schedules false).kinds (Bridge.movesOf (t'.root.half false)) := congrArg (·.2) told
  let H := base.plans setup.schedules.pair; let W := (x.1.1.named N).mend (W₀.named N) (fun _ _ => False) x.1.2; have all : S.Totals H W := Spun.Owes.mend (S := S) (W := x.1.1.named N) (W₀ := W₀.named N) (x := x.1.2) (by exact own) (by exact total) _
  rw [← (Spun.mend_workers H (x.1.1.named N) (W₀.named N) (fun _ _ => False) x.1.2).1]
  obtain ⟨_, f⟩ := t.fits.2.2; obtain ⟨_, f'⟩ := t'.fits.2.2
  obtain ⟨yes, plan, once, total, -⟩ := (f'.under bare { r with batch }).side
  have c := (checked setup.accepted).1; have one' : S.Settled := Spun.settled (c.renamed ..); have plans' := Guarded.planSides (S := S) (PairPlans.passes_named _ _ passes)
  have sides := Guarded.sides (S := D.B) (Pair.passes_named _ _ f.passes.1); have plans := Guarded.planSides f.passes.2.1; have sides' := Guarded.sides (S := S) (Pair.passes_named _ _ c.passes)
  have leaf {A : System p128} {H : Plans} (u : A.accepts) (v : H.accepts A.toPrograms) {a b} (y : Tape p128 a b) : A.tailOf H (Tied.retape [A.tail - 1, A.rows - 1] y) 1 = tapeLeaf y 1 [A.tail - 1, A.rows - 1] := by
    obtain ⟨tail, two, room, -⟩ := of_decide_eq_true v; have rows := (of_decide_eq_true u).2.2.1
    exact retape_leaf _ two (le_of_eq_of_le (by simp only [volume_cons]; erw [Nat.sub_add_cancel tail, Nat.sub_add_cancel rows]; exact congrArg _ (Nat.mul_one _)) room)
  have tail : t.wide.A.tailOf t.wide.plans (Tied.retape [(t.root.half false).tail - 1, (t.root.half false).rows - 1] d) 1 = t'.wide.A.tailOf _ d 1 :=
    (leaf f.side.1 f.side.2.1 d).trans (congrArg (fun h : Half => tapeLeaf d 1 [h.tail - 1, h.rows - 1]) half)
  have draws l s := draws_eq (G := t.kernel.toGround) (G' := t'.kernel.toGround) (kinds'.trans (congrArg (fun h => drawnKinds _ (Bridge.movesOf h)) half.symm)) (tries_mem _ l s)
  have sizes := congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, t.kernel.model.maskShape)) half
  have texts := congrArg (fun h : Half => (({ t.kernel.toPrograms with once := h.part }).alone.once, h.ties.at, (h.tries true).at, r.oneTime, r.frame)) half
  have data := congrArg (fun h : Half => h.data.leaves h.part) half
  let A := D'.A; let τ := A.tailOf D'.plans d; let copy (_ : List Bytes) (_ : ℕ) := column A.rows (A.wordOf (τ 1) (D'.root x').1); let tries (_ : List Bytes) := A.attemptOnce _ (D'.once x') false (D'.root x') d
  obtain ⟨-, kinds⟩ := (of_decide_eq_true t.beside).2.2.2.2 rfl
  have fed {setup} {base} (t : Bound setup base false) s : (t.kernel.at s).guardData = t.kernel.guardData ∧ ∀ x, ((t.wide.W x).load s (t.wide.mix x)).2.1 = x.2.rows :=
    ⟨congrArg (fun i : Index => make t.kernel.toGround (rawOf t.kernel.index.counts s) i.made t.kernel.guardData) ((of_decide_eq_true t.beside).2.2.2.2 rfl).1,
      fun x => (clip_congr fun l m => if_pos m).trans x.2.equal.1⟩
  have root s := System.lent (A := (D.B.at s).safe) (B := A) ⟨sizes, texts, rfl, (fed t s).1.trans (data.trans (fed t' []).1.symm), fun l s => by have := @draws l s rfl rfl; cases l <;> exact @this⟩ sides.2 yes plan once (total x') guardWord
    (w' := ((D.W x).load s (D.mix x)).2) (w := D'.root x') (((fed t s).2 x).trans (rows.trans ((fed t' []).2 x').symm)) d
  have node := System.lent (A := D.B.model) (B := S.model) ⟨rfl, rfl, rfl, rfl, fun l s => draws_eq kinds (by have := tries_mem setup.schedules.model l s; cases l <;> exact this) rfl rfl⟩ sides.1 sides'.1
    plans'.1 ⟨(one' []).1.1.1, nofun⟩ all.1 given (w := x.1.2.1) (w' := x.1.2.1) rfl q.1
  let M := S.model; let u : D.B.model.scheme.Prover := ⟨x.1.2.1, M.tailOf _ q.1 0, fun _ _ => column M.rows (M.wordOf (M.tailOf _ q.1 1) x.1.2.1.1), fun _ => M.attemptOnce _ W.model false x.1.2.1 q.1⟩
  let u' : D.B.indexScheme.Prover := ⟨(D.mix x).2, (τ 0, ((D.W x).index · (D.mix x))), copy, tries⟩
  exact ⟨⟨u, fun _ h => Option.some.inj h ▸ u'⟩, hands_of (S := D.B) (leaf sides.1 plans.1 q.1) tail node.1 fun s => (root s).1 s, fun s σ => ⟨(release_eq (q := u') σ rfl ⟨rfl, rfl, rfl, rfl, rfl⟩).trans ((root []).2 _ _ _ [] [] σ), node.2 _ _ _ _ _ σ⟩⟩
set_option maxHeartbeats 1000000 in
theorem passesAt (hash blank some) {A : Star.Node ℕ} {z q'} (q : _ × Salts) (d : _ × Salts) (o : _ × Salts) (full : q.2.Full 32 ∧ d.2.Full 32 ∧ o.2.Full 40) (name : A.first.Name = ℕ) (string : A.first.randomString = setup.kernel.index.pieces) :
    let h := endRule.on hash; let B := (t.wide.under r).bond some; let S := setup.kernel.named N; let s := (drawString S.index.pieces).evaluate h
    let c := (S.workers (base.plans setup.schedules.pair) (x.1.1.named N) S.bareKinds id id).committers x.1.2 q.1
    let both := (Ride.released A.honest z q').evaluate h; let a := (A.sides z q').evaluate h; let b := (((t'.wide.under { r with batch }).stock blank).release x' d).evaluate h
    both ≍ ((S.stack _ c false s q.2).evaluate h, (S.stack _ c true s (upper q.2)).evaluate h) →
    (t.wide.beside r N.bound N.frame).Passes h (Star.filed false both.1.commitment (Ride.shownBy both) b.1 ((B.make (x, q.1, Tied.retape [t.told.1.tail - 1, t.told.1.rows - 1] d.1) o a.1 (B.order b.2 a.2)).evaluate h)) := by
  intro h B S s c both a b e
  obtain ⟨_, f⟩ := t.fits.2.2; obtain ⟨slot, light, pieces⟩ := t.form
  let D := t.wide.beside r N.bound N.frame; let K := (t'.wide.under { r with batch }).stock blank
  have ea : a = (s, fun second => bif second then (Star.sideOf both.2).evaluate h else (Star.sideOf both.1).evaluate h) := by simp only [a, Star.Node.sides, evaluate_bind, evaluate_pure, string]; rfl
  let root := (K.part.salted.release [] ((K.committer x' d.1).salted d.2)).evaluate h
  have eb : b = ((root.commitment, root.weightsFile, root.namesFile 1), (Star.sideOf root).evaluate h) := by simp only [b, Star.Stock.release, evaluate_bind, evaluate_pure]; rfl
  obtain ⟨c', hands, made⟩ := sits t N r passes total own t' told bare rows batch q.1 d.1
  rw [ea, eb]; clear_value both; clear ea; revert both; generalize A.first.Name = M at name; subst name; intro both e; replace e := eq_of_heq e
  have k := @Ridden.passes' _ _ _ _ D _ ⟨Pair.passes_named _ _ f.passes.1, PairPlans.passes_named _ _ f.passes.2.1, fun s => ⟨(f.passes.2.2.1 s).1, ⟨(f.passes.2.2.1 s).2.1⟩⟩⟩ slot (fun s => Pair.toils_named _ _ (light s)) _ (searchesFind_on hash) x q.1 _ some (f.meets x) o full.2.2 s
    ((congrArg (fun l => (drawString l).evaluate h) pieces).trans rfl) _ hands q.2 d.2 ⟨full.1, full.2.1⟩ both.1 root ⟨(congrArg (·.evaluate h) (made s _).2).trans (congrArg Prod.fst e).symm, congrArg (·.evaluate h) (made s _).1⟩
    (B.order ((Star.sideOf root).evaluate h) fun second => bif second then (Star.sideOf both.2).evaluate h else (Star.sideOf both.1).evaluate h) ⟨rfl, rfl⟩
  exact k
end
theorem kernel_eq (Z : Papers) (M a b c f o d) : Papers.guarded { Z with model := { Z.model with frame := a, bound := b, indexFrame := c }, guard := { Z.guard with frame := f, bound := o }, describe := d } M = Spun.named (Z.guarded M) ⟨b, o, a, f, fun _ => d⟩ := rfl
set_option maxHeartbeats 1600000 in
/-- **What passes where the kit's word is held passes, pasted, under its key.** -/
theorem passesOnce (formed : setup.kernel.FormedOnce) (own : Final.Seal) {h c} {files : ProofFiles} {root file} : let S : Guarded p128 := setup.kernel.named (setup.names own); let made := (S.makeOnce (setup.sealed own).onceFrame).evaluate h
    (t.wide.beside r (own.oneTime ++ setup.kernel.tagsOf made false) own.frame).Passes h (Star.filed false c files root file) → let M := setup.modesUnder own
    let u := ((S.keysOf made).1.elim (pure files.weights) fun K => K.paste M.model ((drawString M.randomString).evaluate h) c files.weights (made false).word (made false).tree).evaluate h
    let y := Star.filed false c { files with weights := u } root file
    (twinCheck setup t.root own r root.1 c ((t.request.1, t.request.2, (y.2.1, none, none), [y.2.2]), stampsOf made false)).evaluate h = true := by
  intro S made yes M u y
  let U := setup.kernel.bareKinds; let B := kernel setup t.root own r; let P := B.relinked U id (); let Z := t.root.on setup.schedules false
  have F₀ : S.FormedOnce := Spun.formedOnceNamed _ formed
  have c' := (Proof.checked setup.accepted).1; have sides' := Guarded.sides (S := S) (Pair.passes_named _ _ c'.passes)
  obtain ⟨_, f⟩ := t.fits.2.2
  have eB : B = Spun.named (Z.guarded (t.root.meaning setup.schedules false)) ⟨own.oneTime, r.oneTime, own.frame, r.frame, fun _ => r.batch⟩ := kernel_eq Z ..
  have ok : B.model.accepts := by rw [eB]; exact (Guarded.sides (S := Spun.named (Z.guarded (t.root.meaning setup.schedules false)) ⟨own.oneTime, r.oneTime, own.frame, r.frame, fun _ => r.batch⟩) (Pair.passes_named _ _ f.passes.1)).1
  have alike : B.model.SameOnce S.model := by
    rw [eB]; exact ⟨rfl, rfl, rfl, rfl, fun l s => draws_eq ((of_decide_eq_true t.beside).2.2.2.2 rfl).2 (by have := tries_mem setup.schedules.model l s; cases l <;> exact this) rfl rfl⟩
  have ok' := sides'.1
  have each s : (B.stackAt false s).SameOnce (S.stackAt false s) ∧ (B.stackAt false s).accepts ∧ (S.stackAt false s).accepts := ⟨alike, ok, ok'⟩
  let s := (drawString P.randomString).evaluate h; let stamp := stampsOf made false; let frame := (setup.sealed own).onceFrame false
  have has : B.hasIndex false = S.hasIndex false := congrArg (·.1.near.isSome) alike.2
  have back := alike.symm
  have key : B.onceKey false stamp = S.onceKey false stamp := by unfold Guarded.onceKey; rw [has]; erw [alike.key ok ok' each]; rfl
  let on (g : Bool) : Bool := g = false ∧ S.hasIndex false
  let D g := if on g then some ((B.stack g).onceDirect (B.stackAt g) stamp.1.1) else none
  have good : Check.at h (B.takeOnce (fun _ => frame) false stamp) = some () ∧ ∀ {A} (part : Committed ℕ A), part.anchor.1 = given → part.sealName = dom → Once.Honest part h s (B.onceKey false stamp) (D false) (made false).word (made false).tree := by
    unfold Guarded.takeOnce Guarded.onceKey; simp only [D, on, has, true_and, decide_eq_true_eq]
    split; swap; · exact ⟨rfl, fun _ _ _ => rfl⟩
    have F := F₀.1 false ‹_›; have F' := back.formed ok' ok F; have k := F'.honest frame h
    simp only [stamp, stampsOf, show made false = _ from Guarded.made_eq ‹_› h]
    rw [show (Guarded.stack S false).indexerOnce _ = _ from (back.one ok' ok).indexer F F' frame]
    exact ⟨k.2.1, k.2.2 _ _ rfl rfl fun i m => rfl⟩
  let E := t.wide.beside r (own.oneTime ++ setup.kernel.tagsOf made false) own.frame
  have direct : @Protocol.checkClient _ _ _ (heldBy P.toProtocol D) = @Protocol.checkClient _ _ _ (E.B.firstAt E.H E.mode) ∧ @Protocol.bitCheck _ _ _ (heldBy P.toProtocol D) = @Protocol.bitCheck _ _ _ (E.B.firstAt E.H E.mode) := by
    let tags g := if on g then stamp.1.1 else []
    let Q : Papers := { Z with model := { Z.model with frame := own.frame, bound := own.oneTime ++ tags false, indexFrame := Z.model.indexFrame }, guard := { Z.guard with frame := r.frame, bound := r.oneTime }, describe := r.batch }
    rw [show heldBy P.toProtocol D = _ from B.held_at U id () on fun _ => stamp.1.1]
    have none : r.oneTime ++ tags true = r.oneTime := List.append_nil _
    have tag : tags false = setup.kernel.tagsOf made false := by simp only [tags, on, Guarded.tagsOf, true_and, decide_eq_true_eq]; rfl
    let M₀ := t.root.meant setup.schedules false setup.meaning.Format fun _ => True
    have k := Proof.anyMeaning Q (t.root.meaning setup.schedules false) M₀ U t.kernel.bareKinds id id
    have u := Guarded.plain_congr (S := B.onceTagged tags) (S' := Q.guarded (t.root.meaning setup.schedules false)) ((congrArg (Guarded.onceTagged · tags) eB).trans
      ((congrArg (fun o => Spun.named (Z.guarded (t.root.meaning setup.schedules false)) ⟨own.oneTime ++ tags false, o, own.frame, r.frame, fun _ => r.batch⟩) none).trans (kernel_eq Z ..).symm)) U id (m := ()) (m' := ()) .rfl
    have w := Guarded.plain_congr (S := Q.guarded M₀) (S' := E.B) ((kernel_eq Z ..).trans (congrArg (fun a => Spun.named (Z.guarded M₀) ⟨own.oneTime ++ a, r.oneTime, own.frame, r.frame, fun _ => r.batch⟩) tag)) t.kernel.bareKinds id (m := ()) (m' := E.mode) .rfl
    exact ⟨u.1.trans (k.1.trans w.1), u.2.trans (k.2.trans w.2)⟩
  obtain ⟨a, ⟨m, m', z⟩, b⟩ := yes
  erw [← direct.1] at a; erw [← direct.2] at b; rw [client_eq, Check.at_bind, (held_reads ..).1] at a; rw [bitCheck_eq, Check.at_bind, (held_reads ..).2] at b
  obtain ⟨v, a, a'⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨v', b, b'⟩ := Option.bind_eq_some_iff.1 b
  let y₀ := Star.filed false c files root file
  have k (client v) (yes : Check.at h ((heldBy P.toProtocol D).checkBatch (y₀.1, y₀.2.1.safeguardCommitment) { y₀.2.1 with client } (none, none)) = some v) :
      Check.at h (batchOnce P (B.takeOnce (fun _ => frame) false) (fun stamp => (B.onceKey false stamp, none)) (c, root.1) ({ y.2.1 with client }, none, none) stamp) = some v := by
    have := batchOnce_passes (P := P) (keys := fun stamp => (B.onceKey false stamp, none)) (D := D) (word := fun _ => (made false).word) (tree := fun _ => (made false).tree) (files := { y₀.2.1 with client }) rfl good.1 ⟨m, m'⟩ (good.2 _ rfl rfl) rfl yes
    refine Eq.trans (congrArg (fun w => Check.at h (batchOnce P _ _ _ ({ y₀.2.1 with client, weights := w }, none, none) stamp)) ?_) this
    exact Once.paste_alike (N := ℕ) key.symm ((Guarded.looks _).1 back) fun _ m => Guarded.key_rounds m ..
  simp only [twinCheck, Bond.passes, through_evaluate_bind]
  refine Bool.and_eq_true_iff.2 ⟨(evaluate_bind ..).trans (decide_eq_true ⟨?_, rfl⟩), ?_⟩
  · exact congrArg Option.isSome ((Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨v, k _ v a, a'⟩))
  have w := (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨v', k _ v' b, b'⟩)
  refine (congrArg Option.isSome (congrFun (β := fun _ : ℕ => Option ℕ) (evaluate_bind ..) _)).trans ?_
  exact congrArg₂ (fun l n => (Option.bind l (List.lookup n)).isSome) w z
end Picked.Root
end KL
