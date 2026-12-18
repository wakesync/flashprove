-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceRides.lean: a twin that rides beside provers whose one-time proofs hash other first bytes. The proofs follow KL/RideServe, GlueBoundServe and AheadShy. -/
import KL.FinalRootsOnce
import KL.JointIds
set_option linter.ambiguousOpen false
noncomputable section
namespace FlashProve.Compiler.Ahead
open VerifiableInference Ride Star Joint
variable {T : ServiceTypes} {G V Secrets Report ι : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V} {honest : Honest protocol Secrets Tape Report} {R : ι → Rider (protocol honest.first).Name Secrets T.Randomness}
theorem Shy.rides {h ok} (lets : Shy h ok) {x r} (made : Made _ (honest.committers honest.first x r)) (each : ∀ i, ((R i).draw.QueryBound 0 ∧ (R i).tape.QueryBound 0) ∧ Plain (R i).part ∧ Other (R i).part ∧ (R i).label = "batch" ∧
    (∀ d s a b c, (((R i).committer x d).attempts ((R i).pick s) a b c).2.EvenLeaves) ∧ ∀ d t s a b c, ((R i).attempts x r d t ((R i).pick s) a b c).2.EvenLeaves) (l) : Avoids h ok (Ride.roots honest R l x r) := by
  have owns : ∀ l : List ι, (l.mapM fun i => (R i).own.bind fun o => .done (⟨i, o⟩ : Σ i, (R i).Own)).QueryBound 0 := fun l => by
    induction l with
    | nil => trivial
    | cons i l ih =>
      rw [List.mapM_cons]
      exact ManyProofsKit.qb_bind (m := 0) (n := 0) (qb_done (withSalts_noQuery (withSalts_noQuery (ManyProofsKit.qb_bind (m := 0) (n := 0) (each i).1.1 fun _ => qb_done (each i).1.2 _) ..) ..) _) fun _ => qb_done ih _
  have k := lets.both made
  refine (Avoids.quiet (owns l)).bind fun os _ => .step (k.1.bind ((lets.string _).bind (only_mapM fun o _ => ?_)))
  obtain ⟨-, plain, other, label, even, even'⟩ := each o.1
  have root s := lets.release (part := (R o.1).part.salted) ((R o.1).pick s) ((R o.1).root x o.2) plain other fun a b c => (even o.2.1.1.1 s a b c).salted _
  refine (root _).1.bind ((lets.sealing _ _ _).bind (((root _).2 1).bind (.bind ?_ ((lets.write (fun _ => (even' ..).salted _) (fun _ => label ▸ lets.first _ (.head _) _) _ _).bind (only_pure _)))))
  unfold Rider.shared; cases (R o.1).front; exacts [(k.2 1).1, (k.2 1).2]
/-- A service with riders asks neither for samples nor for IDs of indexes, and it asks little. -/
theorem meekRides {N : Node Report} {b z o a} (good : N.Good b z o a) (shaped : Shaped N) (x) {E} {more : N.T.Randomness → RandomizedOracleAlgorithm E} (shy : ∀ h ok, Shy h ok → ∀ r, Avoids h ok (more r)) {n} (few : ∀ r, (more r).QueryBound n) :
    let s := (N.service x).also fun σ => more σ.2.2.1
    Timid s ∧ s.start.QueryBound (a + n) ∧ ∀ σ, (∀ m l, (s.batch σ m l).QueryBound a) ∧ ∀ i y, (s.part σ i y).QueryBound 0 :=
  ⟨(Timid.node shaped x).also fun h ok u _ => shy h ok u _, ManyProofsKit.qb_bind (Node.service_asks good x).1 fun _ => qb_done (few _) _, fun σ => ⟨((Node.service_asks good x).2 σ).1, fun _ _ => Node.part_quiet ..⟩⟩
end FlashProve.Compiler.Ahead
namespace KL
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
section
variable {p : ℕ} [Big p]
set_option maxHeartbeats 800000 in
theorem Ridden.passesBy {Secrets Both : Type} {D : Ridden p Secrets Both} {V} (ok : D.B.passes ∧ D.H.passes D.B.toPair ∧ D.B.Settled) (one : D.B.slots = 1) (light : ∀ second, D.B.toils second 32) {h} (finds : SearchesFind h) (x r)
    (met : Spun.Valid.Meets D.B D.H (D.W x) V ∧ V (D.mix x) ∧ (D.W x).admits D.mode [⟨0, D.text.1, D.text.2⟩] ∧ D.B.relation (D.mix x).1 D.mode D.text.1 D.text.2 ∧ (D.W x).verdict D.mode (D.mix x) [D.text] 0 = 0) (o : D.rider.Own) (full : o.1.2.Full 32 ∧ o.2.Full 40) {s both} (string : (drawString D.B.index.pieces).evaluate h = D.rider.pick s)
    {c} (hands : D.B.Hands D.H (D.W x) c (D.mix x) (D.join r.1 o.1.1.1)) (root : D.B.stack D.H c (!D.front) (D.rider.pick s) o.1.2 = D.rider.part.salted.release (D.rider.pick s) (D.rider.root x o))
    {σ : Salts} (long : σ.Full 32) (shared : (D.B.stack D.H c D.front (D.rider.pick s) σ).evaluate h = D.rider.shared both) :
    D.Passes h (D.rider.filed both.1.commitment (shownBy both) ((D.rider.make x r o s (D.rider.shared both)).evaluate h)) := by
  obtain ⟨yes, plans, settled⟩ := ok; obtain ⟨total, valid, admits, rel, none⟩ := met
  let a := D.rider.order o.1.2 σ; let τ : Salts := fun i => if i.1 < 4 then a.1 i else a.2 (i.1 - 4, i.2)
  have whole : τ.Full 32 := fun i => by
    have k {b : Salts} (u : b.Full 32) (j) : (b j).length = (zeroSalts 32 i).length := (u j).trans (by simp [zeroSalts])
    simp only [τ, a, Rider.order]; cases D.rider.front <;> split <;> first | exact k long _ | exact k full.1 _
  let honest := D.B.dressed D.H (D.W x) D.mode 0; let drawn := (D.join r.1 o.1.1.1, τ)
  let c' : (D.B.firstAt D.H D.mode).Committers := (Iop.Protocol.Committers.dress (iop := D.B.strings.at (T := D.B.honestKinds D.H D.B.bareKinds id) D.mode) _ ⟨c.model, c.safeguard⟩).salted τ
  erw [D.rider.make_eq (h := h) (r := r) (s := s) (both := both) (P := D.B.firstAt D.H D.mode) (c := c') (q := honest.strategy D.mode (D.mix x) drawn (o.1.1.2, o.2) [D.text]) rfl ⟨one, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    (fun _ _ => heq_of_eq (by erw [string]; funext second; cases second <;> rfl)) ?_]
  · have key := D.B.handed D.H yes plans settled total valid admits hands o.1.1.2; have lt : 0 < D.B.slots := one ▸ one_pos
    have fit := D.B.fitsFound D.H (D.W x) D.B.bareKinds id id yes light D.mode (D.mix x) drawn.1 o.1.1.2 [D.text] 0 (Nat.zero_le _)
    obtain ⟨outcome, u, reads⟩ := (Iop.Proof.laidOutFoundBatch (key _ fun _ k => (k 0 lt).2) fit ⟨whole, full.2⟩ fun _ => id).bitCheck h finds rfl (of_decide_eq_true yes).2.1.le
      (fun _ _ => ⟨(full.2 _).trans (by simp [zeroSalts, littleEndian]), writeLeaf_length _ _⟩) (fun _ => zeros) 0
    refine ⟨(Iop.Proof.laidOutFound ⟨lt, key _ fun _ k => ⟨writeLeaf_length _ _, (k 0 lt).1 rel⟩⟩ fit ⟨whole, full.2⟩).checkClient h finds _, ⟨files_mark.1 fun _ _ _ _ => rfl, files_mark.2 _ rfl fun _ _ _ _ => rfl, by simp only [Protocol.prove, evaluate_bind, evaluate_pure]; rfl⟩, ?_⟩
    erw [show List.range D.B.slots = [0] by rw [one]; rfl] at reads
    have k (g : ℕ → Option ℕ) (e : g 0 = some 0) : ([0].mapM fun i => (g i).map (i, ·)) = some [(0, 0)] := by simp [e]
    exact reads.trans (k _ (u.trans (congrArg _ none)))
  have e : ((D.B.firstAt D.H D.mode).release c').evaluate h = ((D.B.stack D.H c false (D.rider.pick s) a.1).evaluate h, (D.B.stack D.H c true (D.rider.pick s) a.2).evaluate h) := by
    rw [← string]
    exact (release_at (P := D.B.firstAt D.H D.mode) rfl _ h).trans (congrArg₂ (fun u v : DeterministicOracleAlgorithm (Release ℕ) => (u.evaluate h, v.evaluate h))
      (release_low (N := ℕ) (σ := τ) (σ' := a.1) _ (fun _ lt _ => if_pos lt) _) (release_low (N := ℕ) (σ := upper τ) (σ' := a.2) _ (fun n _ _ => by simp [upper, τ]) _))
  erw [e, ← root, ← shared]; simp only [a, Rider.order, show D.rider.front = D.front from rfl]; cases D.front <;> rfl
end
namespace Final.Bound
open Proof _root_.KL.Final.Joined
variable {setup : Setup} {base : Scrolls} (t : Bound setup base false) (first : Bool → Bytes) (describe : setup.Places → Bytes)
  (passes : (base.plans setup.schedules.pair).passes setup.kernel.toPair) {W₀} (total : setup.kernel.Totals (base.plans setup.schedules.pair) W₀) {x : t.Hands} (own : setup.kernel.Owes (base.plans setup.schedules.pair) x.1.1 x.1.2)
include passes total own
set_option maxHeartbeats 1000000 in
theorem sitsNamed (r d) : let D := t.wideAt first; let N := setup.kernel.rebound first describe; let S := setup.kernel.named N
    ∃ c, D.B.Hands D.H (D.W x) c (D.mix x) (D.join r d) ∧ ∀ s σ, D.B.stack D.H c true (D.rider.pick s) σ = D.rider.part.salted.release (D.rider.pick s) ((D.rider.committer x d).salted σ) ∧
      D.B.stack D.H c false (D.rider.pick s) σ = S.stack _ ((S.workers (base.plans setup.schedules.pair) (x.1.1.named N) S.bareKinds id id).committers x.1.2 r) false s σ := by
  intro D N S
  let H := base.plans setup.schedules.pair; let W := (x.1.1.named N).mend (W₀.named N) (fun _ _ => False) x.1.2; have all : S.Totals H W := Spun.Owes.mend (S := S) (W := x.1.1.named N) (W₀ := W₀.named N) (x := x.1.2) (by exact own) (by exact total) _
  rw [← (Spun.mend_workers H (x.1.1.named N) (W₀.named N) (fun _ _ => False) x.1.2).1]
  obtain ⟨_, f⟩ := t.fits.2.2
  have pass : D.B.passes := Pair.passes_named _ _ f.passes.1; have a : D.H.passes D.B.toPair := PairPlans.passes_named _ _ f.passes.2.1; have one : D.B.Settled := fun s => ⟨(f.passes.2.2.1 s).1, ⟨(f.passes.2.2.1 s).2.1⟩⟩
  have c := (checked setup.accepted).1; have one' : S.Settled := Spun.settled (c.renamed ..); have plans' := Guarded.planSides (S := S) (PairPlans.passes_named _ _ passes)
  have sides := Guarded.sides (S := D.B) pass; have plans := Guarded.planSides f.passes.2.1; have sides' := Guarded.sides (S := S) (Pair.passes_named _ _ c.passes)
  obtain ⟨-, kinds⟩ := (of_decide_eq_true t.beside).2.2.2.2 rfl
  obtain ⟨same, laid, -⟩ := System.SameOnce.eq (A := D.B.model) (B := S.model) ⟨rfl, rfl, rfl, rfl, fun l s => draws_eq kinds (by have := tries_mem setup.schedules.model l s; cases l <;> exact this) rfl rfl⟩ sides.1 sides'.1
  let M := S.model; let q : D.B.model.scheme.Prover := ⟨x.1.2.1, M.tailOf _ r.1 0, fun _ _ => column M.rows (M.wordOf (M.tailOf _ r.1 1) x.1.2.1.1), fun _ => M.attemptOnce _ W.model false x.1.2.1 r.1⟩
  refine ⟨⟨q, ((D.B.workers _ (D.W x) D.B.bareKinds id id).committers (D.mix x) (D.join r d)).safeguard⟩, fun s next h => ?_, fun s σ => ⟨rfl, release_eq (q := q) σ laid ⟨rfl, rfl, rfl, rfl, rfl⟩⟩⟩
  obtain ⟨tail, two, room, -⟩ := of_decide_eq_true plans.1; have rows := (of_decide_eq_true sides.1).2.2.1
  have e : D.B.model.tailOf _ (D.join r d).1 1 = S.model.tailOf _ r.1 1 :=
    retape_leaf _ two (le_of_eq_of_le (by simp only [volume_cons]; erw [Nat.sub_add_cancel tail, Nat.sub_add_cancel rows]; exact congrArg _ (Nat.mul_one _)) room)
  obtain ⟨u, v, w⟩ := System.once_accepts sides'.1 plans'.1 ⟨(one' []).1.1.1, nofun⟩ all.1 given s x.1.2.1 r.1 (next := fun a u => D.B.indexScheme.Accepts s (D.B.guardProver _ (D.W x) (D.mix x) d) 1 (next a u)) fun u cu =>
    Spun.Valid.accepts D.B _ _ pass a one (by exact (f.meets x).1) (D.mix x) d s (next := next [_] (u, [])) fun v cv =>
      h [_] [_] u v (congrArg (fun τ => [(given, _, column _ (D.B.model.wordOf τ _)), _]) e) ⟨Eq.mpr (congrArg (D.B.model.CpIndex _ · u) e) cu, cv⟩
  exact ⟨u, v, fun point second l => ⟨(w point second l).1, Eq.mpr (congrArg (Iop.Verifier.Accepts _ _ · _ _) (congrFun₂ (same false second) ..)) (w point second l).2⟩⟩
set_option maxHeartbeats 1000000 in
theorem ridesAt (hash) (r : _ × Salts) (o : t.wide.rider.Own) (full : r.2.Full 32 ∧ o.1.2.Full 32 ∧ o.2.Full 40) {both : Release ℕ × Release ℕ} :
    let h := endRule.on hash; let N := setup.kernel.rebound first describe; let S := setup.kernel.named N; let s := (drawString S.index.pieces).evaluate h
    let c := (S.workers (base.plans setup.schedules.pair) (x.1.1.named N) S.bareKinds id id).committers x.1.2 r.1
    both.1 = (S.stack _ c false s r.2).evaluate h → let made := (t.wide.rider.make x r o s both.1).evaluate h
    (t.wideAt first).Passes h (Star.filed false both.1.commitment (Ride.shownBy both) (made.1, made.2.getD 0 [], made.2.getD 1 []) (made.2.drop 2)) := by
  intro h N S s c e made
  obtain ⟨_, f⟩ := t.fits.2.2; obtain ⟨slot, light, pieces⟩ := t.form
  obtain ⟨c', hands, k⟩ := sitsNamed t first describe passes total own r.1 o.1.1.1
  have := Ridden.passesBy (D := t.wideAt first) ⟨Pair.passes_named _ _ f.passes.1, PairPlans.passes_named _ _ f.passes.2.1, fun s => ⟨(f.passes.2.2.1 s).1, ⟨(f.passes.2.2.1 s).2.1⟩⟩⟩ slot (fun s => Pair.toils_named _ _ (light s)) (searchesFind_on hash) x r (f.meets x) o full.2
    (s := s) (both := both) (congrArg (fun l => (drawString l).evaluate h) pieces) hands (k s _).1 full.1 ((congrArg (·.evaluate h) (k s _).2).trans e.symm)
  simp only [Star.filed, List.getD_eq_getElem?_getD, List.getElem?_drop]
  exact this
omit passes total own
theorem shy {Z} (hand : Z → t.Hands) (z) (r : _ × Salts) : let R := (t.wide.pull hand).rider
    (R.draw.QueryBound 0 ∧ R.tape.QueryBound 0) ∧ Star.Plain R.part ∧ Compiler.Joint.Other R.part ∧ R.label = "batch" ∧ (∀ d s a b c, ((R.committer z d).attempts (R.pick s) a b c).2.EvenLeaves) ∧ ∀ d u s a b c, (R.attempts z r d u (R.pick s) a b c).2.EvenLeaves :=
  have k := Ridden.formed t.each; have u := k.1 (hand z)
  ⟨⟨fun _ => trivial, fun _ => trivial⟩, u.2.1, u.2.2.1, rfl, fun d _ => u.2.2.2 (hand z) d, fun _ w _ a b c => let ⟨_, f⟩ := t.each (hand z)
    ((t.wide.B.at []).both_follows t.wide.H ((t.wide.W (hand z)).at _ (t.wide.mix (hand z))) f.passes.1 t.wide.mode _ _ w _ a.1 b.1 c).even⟩
end Final.Bound
end KL
