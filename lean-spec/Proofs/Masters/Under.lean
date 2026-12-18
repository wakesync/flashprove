-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBondOnce
import KL.PickedRootUnder

/-! A tie on either side passes under any bytes. The proofs follow KL/BoundNamed, FinalRootsOnce and PickedRootTwin. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
noncomputable section
namespace KL
open KL.Klv KL.Bridge KL.Bond KL.Cards KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
/-- The bytes of a tie: the member's on its side, and the root's. -/
def tieNames {M : Type} (guard : Bool) (a a' f f' : Bytes) (κ : RootSeal) : Names M := ⟨bif guard then κ.oneTime else a, bif guard then a' else κ.oneTime, bif guard then κ.frame else f, bif guard then f' else κ.frame, fun _ => κ.batch⟩
namespace Final
section
variable (setup : Setup) (root : Bond.Root) (guard : Bool) (own : Seal) (κ : RootSeal)
abbrev bondKernel : Guarded p128 := Spun.named ((root.on setup.schedules guard).guarded (root.meaning setup.schedules guard)) (tieNames guard own.oneTime own.safeguardOneTime own.frame own.safeguardFrame κ)
/-- The check of a tie, with the commitments in the order of the stacks. -/
def bondCheck (cs : Commitment × Commitment) (x : Bond.Given × Tag × Bytes) : DeterministicOracleAlgorithm Bool := let S := bondKernel setup root guard own κ
  Bond.passes ((bitCheckOnce (S.relinked setup.kernel.bareKinds id ()) (S.takeOnce (fun _ => (setup.sealed own).onceFrame guard) guard) (S.keysAt guard)).underRule endRule) cs (x.1.1, x.1.2.1, (x.1.2.2.1, x.2), x.1.2.2.2)
end
namespace Bound
open Proof _root_.KL.Final.Joined
variable {setup setup' : Setup} {base base' : Scrolls} {guard : Bool} (t : Bound setup base guard)
def wideBy (a a' f f' : Bytes) (κ : RootSeal) : Ridden p128 t.Hands (setup.kernel.Both (base.plans setup.schedules.pair)) := let N := tieNames guard a a' f f' κ
  { t.wide.under κ with B := t.wide.B.named N, W x := (t.wide.W x).named N }
section
variable (N : Names setup.Places) (κ : RootSeal) (passes : (base.plans setup.schedules.pair).passes setup.kernel.toPair) {W₀} (total : setup.kernel.Totals (base.plans setup.schedules.pair) W₀) {x : t.Hands} (own : setup.kernel.Owes (base.plans setup.schedules.pair) x.1.1 x.1.2)
  (t' : Bound setup' base' guard) (half : t.root.half guard = t'.root.half guard)
  (kinds' : drawnKinds (t.root.on setup.schedules guard).kinds (Bridge.movesOf (t.root.half guard)) = drawnKinds (t'.root.on setup'.schedules guard).kinds (Bridge.movesOf (t'.root.half guard)))
  (bare : (t'.root.half guard).part.near = none) {x' : t'.Hands} (rows : x.2.rows = x'.2.rows) (batch : Bytes)
include passes total own half kinds' bare rows
set_option maxHeartbeats 2000000 in
theorem sitsBy (r d) : let D := t.wideBy N.bound N.guardBound N.frame N.guardFrame κ; let D' := t'.wide.under { κ with batch }; let S := setup.kernel.named N
    ∃ c, D.B.Hands D.H (D.W x) c (D.mix x) (D.join r (Tied.retape [(t.root.half guard).tail - 1, (t.root.half guard).rows - 1] d)) ∧ ∀ s σ,
      D.B.stack D.H c (!D.front) (D.rider.pick s) σ = D'.rider.part.salted.release [] ((D'.rider.committer x' d).salted σ) ∧
      D.B.stack D.H c D.front (D.rider.pick s) σ = S.stack _ ((S.workers (base.plans setup.schedules.pair) (x.1.1.named N) S.bareKinds id id).committers x.1.2 r) D.front s σ := by
  intro D D' S
  let H := base.plans setup.schedules.pair; let W := (x.1.1.named N).mend (W₀.named N) (fun _ _ => False) x.1.2; have all : S.Totals H W := Spun.Owes.mend (S := S) (W := x.1.1.named N) (W₀ := W₀.named N) (x := x.1.2) (by exact own) (by exact total) _
  rw [← (Spun.mend_workers H (x.1.1.named N) (W₀.named N) (fun _ _ => False) x.1.2).1]
  obtain ⟨_, f⟩ := t.fits.2.2; obtain ⟨_, f'⟩ := t'.fits.2.2
  obtain ⟨yes, plan, once, total, -⟩ := (f'.under (Picked.Ring.bare t' bare) { κ with batch }).side
  have c := (Proof.checked setup.accepted).1; have one' : S.Settled := Spun.settled (c.renamed ..); have plans' := Guarded.planSides (S := S) (PairPlans.passes_named _ _ passes)
  have sides := Guarded.sides (S := D.B) (Pair.passes_named _ _ f.passes.1); have plans := Guarded.planSides f.passes.2.1; have sides' := Guarded.sides (S := S) (Pair.passes_named _ _ c.passes)
  have leaf {A : System p128} {H : Plans} (u : A.accepts) (v : H.accepts A.toPrograms) {a b} (y : Tape p128 a b) : A.tailOf H (Tied.retape [A.tail - 1, A.rows - 1] y) 1 = tapeLeaf y 1 [A.tail - 1, A.rows - 1] := by
    obtain ⟨tail, two, room, -⟩ := of_decide_eq_true v; have rows := (of_decide_eq_true u).2.2.1
    exact retape_leaf _ two (le_of_eq_of_le (by simp only [volume_cons]; erw [Nat.sub_add_cancel tail, Nat.sub_add_cancel rows]; exact congrArg _ (Nat.mul_one _)) room)
  have tail : t.wide.A.tailOf t.wide.plans (Tied.retape [(t.root.half guard).tail - 1, (t.root.half guard).rows - 1] d) 1 = t'.wide.A.tailOf _ d 1 := by
    cases guard <;> exact (leaf f.side.1 f.side.2.1 d).trans (congrArg (fun h : Half => tapeLeaf d 1 [h.tail - 1, h.rows - 1]) half)
  have draws l s := draws_eq (G := t.kernel.toGround) (G' := t'.kernel.toGround) (kinds'.trans (congrArg (fun h => drawnKinds _ (Bridge.movesOf h)) half.symm)) (tries_mem _ l s)
  have sizes := congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, t.kernel.model.maskShape)) half
  have texts := congrArg (fun h : Half => (({ t.kernel.toPrograms with once := h.part }).alone.once, h.ties.at, (h.tries true).at, κ.oneTime, κ.frame)) half
  have data := congrArg (fun h : Half => h.data.leaves h.part) half
  let A := D'.A; let τ := A.tailOf D'.plans d; let copy (_ : List Bytes) (_ : ℕ) := column A.rows (A.wordOf (τ 1) (D'.root x').1); let tries (_ : List Bytes) := A.attemptOnce _ (D'.once x') false (D'.root x') d
  cases guard
  · obtain ⟨-, kinds⟩ := (of_decide_eq_true t.beside).2.2.2.2 rfl
    have fed {setup} {base} (t : Bound setup base false) s : (t.kernel.at s).guardData = t.kernel.guardData ∧ ∀ x, ((t.wide.W x).load s (t.wide.mix x)).2.1 = x.2.rows :=
      ⟨congrArg (fun i : Index => make t.kernel.toGround (rawOf t.kernel.index.counts s) i.made t.kernel.guardData) ((of_decide_eq_true t.beside).2.2.2.2 rfl).1,
        fun x => (clip_congr fun l m => if_pos m).trans x.2.equal.1⟩
    have root s := System.lent (A := (D.B.at s).safe) (B := A) ⟨sizes, texts, rfl, (fed t s).1.trans (data.trans (fed t' []).1.symm), fun l s => by have := @draws l s rfl rfl; cases l <;> exact @this⟩ sides.2 yes plan once (total x') guardWord
      (w' := ((D.W x).load s (D.mix x)).2) (w := D'.root x') (((fed t s).2 x).trans (rows.trans ((fed t' []).2 x').symm)) d
    have node := System.lent (A := D.B.model) (B := S.model) ⟨rfl, rfl, rfl, rfl, fun l s => draws_eq kinds (by have := tries_mem setup.schedules.model l s; cases l <;> exact this) rfl rfl⟩ sides.1 sides'.1
      plans'.1 ⟨(one' []).1.1.1, nofun⟩ all.1 given (w := x.1.2.1) (w' := x.1.2.1) rfl r.1
    let M := S.model; let q : D.B.model.scheme.Prover := ⟨x.1.2.1, M.tailOf _ r.1 0, fun _ _ => column M.rows (M.wordOf (M.tailOf _ r.1 1) x.1.2.1.1), fun _ => M.attemptOnce _ W.model false x.1.2.1 r.1⟩
    let q' : D.B.indexScheme.Prover := ⟨(D.mix x).2, (τ 0, ((D.W x).index · (D.mix x))), copy, tries⟩
    exact ⟨⟨q, fun _ h => Option.some.inj h ▸ q'⟩, hands_of (S := D.B) (leaf sides.1 plans.1 r.1) tail node.1 fun s => (root s).1 s, fun s σ => ⟨(release_eq (q := q') σ rfl ⟨rfl, rfl, rfl, rfl, rfl⟩).trans ((root []).2 _ _ _ [] [] σ), node.2 _ _ _ _ _ σ⟩⟩
  have root := System.lent (A := D.B.model) (B := A) ⟨sizes, texts, rfl, data, fun l s => by have := @draws l s rfl rfl; cases l <;> exact @this⟩ sides.1 yes plan once (total x') given (w' := t.wide.root x) (w := D'.root x') rows d
  have same s := System.SameOnce.eq (A := (D.B.at s).safe) (B := (S.at s).safe) ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩ sides.2 sides'.2
  let q := S.guardProver H W x.1.2 r.2; let q' : D.B.indexScheme.Prover := ⟨x.1.2.2, q.randomness, q.copy, q.attempt⟩
  refine ⟨⟨⟨t.wide.root x, τ 0, copy, tries⟩, fun _ h => Option.some.inj h ▸ q'⟩, fun s next h => root.1 s _ fun u cu => ?_, fun s σ => ⟨root.2 _ _ _ s [] σ, ?_⟩⟩
  · have e : ((t.wide.W x).load s (t.wide.mix x)).2.1 = (W.load s x.1.2).2.1 := congrArg (t.kernel.full x.1.2.2.1) (x.2.index rfl s _ rfl)
    obtain ⟨u, v, w⟩ := System.once_accepts (S := (S.at s).safe) sides'.2 plans'.2 (one' s).1.2 (all.2 s) guardWord s (W.load s x.1.2).2 r.2 (next := next [_] (u, [])) fun v ⟨z, cv⟩ =>
      h [_] [_] u v (congrArg₂ (fun τ w => [(given, _, column _ (t.kernel.model.wordOf τ _)), (guardWord, _, column _ (t.kernel.safe.wordOf _ w))]) tail e) ⟨Eq.mpr (congrArg (t.kernel.model.CpIndex _ · u) tail) cu, z, cv.trans (by rw [← e]; rfl)⟩
    exact ⟨u, v, fun point second l => ⟨(w point second l).1, Eq.mpr (congrArg (Iop.Verifier.Accepts _ _ · _ _) (congrFun₂ ((same s).1 false second) ..)) (w point second l).2⟩⟩
  exact release_eq (q := q') (q' := q) σ (congrArg ({ · with label := "safeguard", linkLabel := "link2", sampleLabel := "sample2" }) (same []).2.1) ⟨rfl, rfl, rfl, rfl, rfl⟩
set_option maxHeartbeats 1000000 in
theorem passesUnder (hash blank some) {A : Star.Node ℕ} {z r'} (r : _ × Salts) (d : _ × Salts) (o : _ × Salts) (full : r.2.Full 32 ∧ d.2.Full 32 ∧ o.2.Full 40) (name : A.first.Name = ℕ) (string : A.first.randomString = setup.kernel.index.pieces) :
    let h := endRule.on hash; let B := (t.wide.under κ).bond some; let S := setup.kernel.named N; let s := (drawString S.index.pieces).evaluate h
    let c := (S.workers (base.plans setup.schedules.pair) (x.1.1.named N) S.bareKinds id id).committers x.1.2 r.1
    let both := (Ride.released A.honest z r').evaluate h; let a := (A.sides z r').evaluate h; let b := (((t'.wide.under { κ with batch }).stock blank).release x' d).evaluate h
    both ≍ ((S.stack _ c false s r.2).evaluate h, (S.stack _ c true s (upper r.2)).evaluate h) →
    (t.wideBy N.bound N.guardBound N.frame N.guardFrame κ).Passes h (Star.filed guard both.1.commitment (Ride.shownBy both) b.1 ((B.make (x, r.1, Tied.retape [(t.root.half guard).tail - 1, (t.root.half guard).rows - 1] d.1) o a.1 (B.order b.2 a.2)).evaluate h)) := by
  intro h B S s c both a b e
  obtain ⟨_, f⟩ := t.fits.2.2; obtain ⟨slot, light, pieces⟩ := t.form
  have ea : a = (s, fun second => bif second then (Star.sideOf both.2).evaluate h else (Star.sideOf both.1).evaluate h) := by simp only [a, Star.Node.sides, evaluate_bind, evaluate_pure, string]; rfl
  let K := (t'.wide.under { κ with batch }).stock blank
  let root := (K.part.salted.release [] ((K.committer x' d.1).salted d.2)).evaluate h
  have eb : b = ((root.commitment, root.weightsFile, root.namesFile 1), (Star.sideOf root).evaluate h) := by simp only [b, Star.Stock.release, evaluate_bind, evaluate_pure]; rfl
  have up : (upper r.2).Full 32 := fun j => (full.1 _).trans (by simp [zeroSalts])
  obtain ⟨c', hands, made⟩ := sitsBy t N κ passes total own t' half kinds' bare rows batch r.1 d.1
  rw [ea, eb]; clear_value both; clear ea; revert both; generalize A.first.Name = M at name; subst name; intro both e; replace e := eq_of_heq e
  have k {σ σ' a b side} := (@Ridden.passes' _ _ _ _ (t.wideBy N.bound N.guardBound N.frame N.guardFrame κ) _ ⟨Pair.passes_named _ _ f.passes.1, PairPlans.passes_named _ _ f.passes.2.1, fun s => ⟨(f.passes.2.2.1 s).1, ⟨(f.passes.2.2.1 s).2.1⟩⟩⟩ slot (fun s => Pair.toils_named _ _ (light s)) _ (searchesFind_on hash) x r.1 _ some (f.meets x) o full.2.2 s
    ((congrArg (fun l => (drawString l).evaluate h) pieces).trans (by cases guard <;> rfl)) _ hands σ σ' · a b · side)
  cases guard
  · exact k (a := both.1) (b := root) ⟨full.1, full.2.1⟩ ⟨(congrArg (·.evaluate h) (made s _).2).trans (congrArg Prod.fst e).symm, congrArg (·.evaluate h) (made s _).1⟩ ⟨rfl, rfl⟩
  · exact k (a := root) (b := both.2) ⟨full.2.1, up⟩ ⟨congrArg (·.evaluate h) (made s _).1, (congrArg (·.evaluate h) (made s _).2).trans (congrArg Prod.snd e).symm⟩ ⟨rfl, rfl⟩
end
set_option maxHeartbeats 2000000 in
/-- What passes where the member's word is held passes, pasted, under its key. -/
theorem checksUnder (formed : setup.kernel.FormedOnce) (own : Seal) (κ) {hash c} {files : ProofFiles} {root file} : let h := endRule.on hash; let made := (setup.outerUnder own).make.evaluate h; let later := setup.stamped own made
    (t.wideBy later.oneTime later.safeguardOneTime later.frame later.safeguardFrame κ).Passes h (Star.filed guard c files root file) →
    let u := ((setup.outerUnder own).paste made (c, files.safeguardCommitment) (files.weights, files.safeguardWeights)).evaluate h
    let y := Star.filed guard c { files with weights := u.1, safeguardWeights := u.2 } root file
    (bondCheck setup t.root guard own κ (y.1, y.2.1.safeguardCommitment) ((t.request.1, t.request.2, (y.2.1, none, none), [y.2.2]), stampsOf made guard)).evaluate hash = true := by
  intro h made later yes u y
  let S : Guarded p128 := setup.kernel.named (setup.names own); let U := setup.kernel.bareKinds; let B := bondKernel setup t.root guard own κ; let P := B.relinked U id ()
  let E := t.wideBy later.oneTime later.safeguardOneTime later.frame later.safeguardFrame κ
  have F₀ : S.FormedOnce := Spun.formedOnceNamed _ formed
  have c' := (Proof.checked setup.accepted).1; have sides' := Guarded.sides (S := S) (Pair.passes_named _ _ c'.passes)
  obtain ⟨_, f⟩ := t.fits.2.2
  have one : (∀ s, (B.stackAt guard s).SameOnce (S.stackAt guard s) ∧ (B.stackAt guard s).accepts ∧ (S.stackAt guard s).accepts) ∧ (B.stack guard).SameOnce (S.stack guard) ∧ (B.stack guard).accepts ∧ (S.stack guard).accepts := by
    have sides := Guarded.sides (S := B) (Pair.passes_named _ _ (by have := f.passes.1; cases guard <;> exact this))
    cases guard
    · have k := (⟨rfl, rfl, rfl, rfl, fun l s => draws_eq ((of_decide_eq_true t.beside).2.2.2.2 rfl).2 (by have := tries_mem setup.schedules.model l s; cases l <;> exact this) rfl rfl⟩ : System.SameOnce B.model S.model)
      exact ⟨fun _ => ⟨k, sides.1, sides'.1⟩, k, sides.1, sides'.1⟩
    exact ⟨fun _ => ⟨⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩, sides.2, sides'.2⟩, ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩, sides.2, sides'.2⟩
  obtain ⟨each, alike, ok, ok'⟩ := one
  let s := (drawString P.randomString).evaluate h; let stamp := stampsOf made guard; let frame := (setup.sealed own).onceFrame guard
  have has : B.hasIndex guard = S.hasIndex guard := congrArg (·.1.near.isSome) alike.2
  have back := alike.symm
  have key : B.onceKey guard stamp = S.onceKey guard stamp := by unfold Guarded.onceKey; rw [has, alike.key ok ok' each]
  let on (g : Bool) : Bool := g = guard ∧ S.hasIndex guard
  let D g := if on g then some ((B.stack g).onceDirect (B.stackAt g) stamp.1.1) else none
  have good : Check.at h (B.takeOnce (fun _ => frame) guard stamp) = some () ∧ ∀ {A} (part : Committed ℕ A), part.anchor.1 = given → part.sealName = dom → Once.Honest part h s (B.onceKey guard stamp) (D guard) (made guard).word (made guard).tree := by
    unfold Guarded.takeOnce Guarded.onceKey; simp only [D, on, has, true_and, decide_eq_true_eq]
    split; swap; · exact ⟨rfl, fun _ _ _ => rfl⟩
    have F := F₀.1 guard ‹_›; have F' := back.formed ok' ok F; have k := F'.honest frame h; have z := Guarded.stackAt_same F₀ guard s
    simp only [stamp, stampsOf, show made guard = _ from Guarded.made_eq ‹_› h]
    rw [show (Guarded.stack S guard).indexerOnce _ = _ from (back.one ok' ok).indexer F F' frame]
    exact ⟨k.2.1, k.2.2 _ _ (by generalize guard = g; cases g <;> rfl) (by generalize guard = g; cases g <;> rfl) fun i m => by rw [(each s).1.4, alike.4]; exact z.2.2 i (Eq.mp (congrArg (fun x : _ × _ => i ∈ (KL.Part.book x.1).base) alike.2) m)⟩
  have direct : @Protocol.checkClient _ _ _ (heldBy P.toProtocol D) = @Protocol.checkClient _ _ _ (E.B.firstAt E.H E.mode) ∧ @Protocol.bitCheck _ _ _ (heldBy P.toProtocol D) = @Protocol.bitCheck _ _ _ (E.B.firstAt E.H E.mode) := by
    let Z := t.root.on setup.schedules guard; let Q (N : Names Unit) : Papers := { Z with model := { Z.model with bound := N.bound, frame := N.frame }, guard := { Z.guard with bound := N.guardBound, frame := N.guardFrame }, describe := N.describe () }
    let tags g := if on g then stamp.1.1 else []; let N : Names Unit := tieNames guard later.oneTime later.safeguardOneTime later.frame later.safeguardFrame κ
    let M₀ := t.root.meant setup.schedules guard (if guard then fun _ => True else setup.meaning.Format) (if guard then setup.meaning.Shaped else fun _ => True)
    rw [show heldBy P.toProtocol D = _ from B.held_at U id () on fun _ => stamp.1.1]
    have bytes : (tieNames guard own.oneTime own.safeguardOneTime own.frame own.safeguardFrame κ).stamped tags = N := by
      cases guard <;> simp only [N, tieNames, Names.stamped, cond, tags, on, later, PublicFiles.stamped, Seal.stamped, Guarded.tagsOf, reduceCtorEq, false_and, true_and, decide_false, if_false, List.append_nil, Bool.false_eq_true, decide_eq_true_eq] <;> rfl
    have k := Proof.anyMeaning (Q N) (t.root.meaning setup.schedules guard) M₀ U t.kernel.bareKinds id id
    have u := Guarded.plain_congr (S := B.onceTagged tags) (S' := (Q N).guarded (t.root.meaning setup.schedules guard)) (by rw [← bytes]; rfl) U id (m := ()) (m' := ()) .rfl
    have w := Guarded.plain_congr (S := (Q N).guarded M₀) (S' := E.B) (by cases guard <;> rfl) t.kernel.bareKinds id (m := ()) (m' := E.mode) (by cases guard <;> rfl)
    exact ⟨u.1.trans (k.1.trans w.1), u.2.trans (k.2.trans w.2)⟩
  obtain ⟨a, ⟨m, m', z⟩, b⟩ := yes
  erw [← direct.1] at a; erw [← direct.2] at b; rw [client_eq, Check.at_bind, (held_reads ..).1] at a; rw [bitCheck_eq, Check.at_bind, (held_reads ..).2] at b
  obtain ⟨r, a, a'⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨r', b, b'⟩ := Option.bind_eq_some_iff.1 b
  let y₀ := Star.filed guard c files root file
  have k (client r) (yes : Check.at h ((heldBy P.toProtocol D).checkBatch (y₀.1, y₀.2.1.safeguardCommitment) { y₀.2.1 with client } (none, none)) = some r) :
      Check.at h (batchOnce P (B.takeOnce (fun _ => frame) guard) (B.keysAt guard) (y.1, y.2.1.safeguardCommitment) ({ y.2.1 with client }, none, none) stamp) = some r := by
    have := batchOnce_passes (P := P) (keys := B.keysAt guard) (D := D) (word := fun _ => (made guard).word) (tree := fun _ => (made guard).tree) (files := { y₀.2.1 with client }) rfl good.1 ⟨m, m'⟩
      (by cases guard; exacts [good.2 _ rfl rfl, rfl]) (by cases guard; exacts [rfl, good.2 _ rfl rfl]) yes
    obtain ⟨a₁, a₂⟩ := (setup.outerUnder own).pasted (h := h) made (c, files.safeguardCommitment) (files.weights, files.safeguardWeights) rfl
    cases guard
    · refine Eq.trans (congrArg (fun w => Check.at h (batchOnce P _ _ _ ({ y₀.2.1 with client, weights := w }, none, none) stamp)) (a₁.trans ?_)) this
      exact Once.paste_alike (N := ℕ) key.symm ((Guarded.looks _).1 back) fun _ m => Guarded.key_rounds m ..
    · refine Eq.trans (congrArg (fun w => Check.at h (batchOnce P _ _ _ ({ y₀.2.1 with client, safeguardWeights := w }, none, none) stamp)) (a₂.trans ?_)) this
      exact Once.paste_alike (N := ℕ) key.symm ((Guarded.looks _).2 back) fun _ _ => rfl
  simp only [bondCheck, Bond.passes, through_evaluate_bind]
  have e : y.2.1.client = y₀.2.1.client ∧ y.2.2 = y₀.2.2 := by cases guard <;> exact ⟨rfl, rfl⟩
  refine Bool.and_eq_true_iff.2 ⟨(evaluate_underRule ..).trans ((evaluate_bind ..).trans (decide_eq_true ⟨?_, rfl⟩)), ?_⟩
  · cases guard <;> exact congrArg Option.isSome ((Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨r, k _ r a, a'⟩))
  have v := (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨r', k _ r' b, b'⟩)
  refine (congrArg Option.isSome (congrFun (β := fun _ : ℕ => Option ℕ) ((evaluate_underRule ..).trans (evaluate_bind ..)) _)).trans ?_
  exact congrArg₂ (fun l n => (Option.bind l (List.lookup n)).isSome) (e.2 ▸ v) ((congrArg (fun l : Bytes => number ((l.drop 1).take 4)) e.1).trans z)
end Bound
end Final
end KL
