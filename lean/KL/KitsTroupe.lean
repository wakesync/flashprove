-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsTroupe.lean: several programs on one pair of commitments: the first copies, and those of a link, on given masters. -/
import KL.KitsOnce
import KL.KitsTree
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride
theorem release_same {X Y : Type} {P : Committed ℕ X} {P' : Committed ℕ Y} {q : P.Prover} {q' : P'.Prover} {s}
    (form : (P.frame, P.configuration, P.publicFiles, P.label, P.anchor, P.copy, P.copies, P.indexLength, P.sampleLabel, P.sampleFrame, P.sealName, P.sealTree, P.answerLength) =
      (P'.frame, P'.configuration, P'.publicFiles, P'.label, P'.anchor, P'.copy, P'.copies, P'.indexLength, P'.sampleLabel, P'.sampleFrame, P'.sealName, P'.sealTree, P'.answerLength))
    (a : P.leaf s q.secret q.randomness = P'.leaf s q'.secret q'.randomness) (b : P.answer s q.secret q.randomness = P'.answer s q'.secret q'.randomness) (c : q.copy s = q'.copy s)
    (d : ∀ u v w, q.attempts s u v w = q'.attempts s u v w) : P.release s q = P'.release s q' := by
  simp only [Prod.mk.injEq] at form
  unfold Committed.release Committed.sealLeaf Committed.point Committed.sealShape Committed.commitment Committed.fileHashes
  simp only [form, a, b, c, show q.attempts s = q'.attempts s from funext₃ d]
theorem prove_on {W G V : Type} {P : Protocol W G V} {B} (has : P.safeguard = some B) (c : P.Committers) (q : P.Prover) (form : P.model.copies = 1 ∧ B.copies = 1 ∧ P.model.publicFiles = [] ∧ q.copy = 1) (h) :
    (P.prove c q fun _ => zeros).evaluate h = (proveOn P (P.model.indexLength, B.indexLength) ((P.release c).evaluate h) ((drawString P.randomString).evaluate h) q).evaluate h := by
  simp only [Protocol.prove, Protocol.writeBatch, proveOn, writeOn, Committed.fileHashes, form, evaluate_bind, evaluate_pure, release_at has, (release_one h _ form.1 ..).1, (release_one h _ form.2.1 ..).1, List.mapM_nil, List.flatten_nil, List.append_nil]
theorem serve_same {R τ : Type} {tape : RandomizedOracleAlgorithm τ} {a b} {h} (e : ∀ t, (a t).evaluate h = (b t).evaluate h) {u v w} {x : _ → List R} {y} : (serve tape a u v w x y).run h = (serve tape b u v w x y).run h := by
  simp only [serve, Ride.run_bind, run_step, e]
/-- This tree is opened at its leaves only. -/
def Within {α : Type} (a n : ℕ) : Strategy ℕ α → Prop
  | .done _ => True
  | .message _ next | .oracle _ _ _ next => Within a n next
  | .answer names places _ next => (a ∈ names → ∀ place ∈ places, place < n) ∧ Within a n next
  | .coins count next => ∀ v, Coins count v → Within a n (next v)
  | .draw cells next => ∀ v, Coins cells.length v → Within a n (next v)
  | .work _ next => ∀ v, Within a n (next v)
theorem within_dress {α : Type} {a shape L} (P : Iop.Prover ℕ α) : ∀ {i j k f f' trees taken}, List.lookup a trees = some shape → (P.dress L i j k f).Regular trees taken → Within a shape.leaves (P.dress L i j k f') := by
  induction P with
  | done => exact fun _ _ => trivial
  | message _ _ ih => exact ih
  | oracle _ _ _ _ ih => exact fun e r => ih (by rw [List.lookup_cons, beq_false_of_ne fun c => by rw [c, r.1] at e; cases e]; exact e) r.2.2
  | answer _ _ _ ih => exact fun e r => ⟨fun m => let ⟨_, u, v⟩ := r.1 a m; Option.mem_unique u e ▸ v, ih e r.2⟩
  | toss _ _ ih =>
    intro i j k f f' _ _ e r
    unfold Iop.Prover.dress at r ⊢; dsimp only at r ⊢
    revert r; cases L.cells j <;> split
    exacts [fun r v c => ih _ e (r.2 v c), fun r _ v c => ih _ e (r.2.2 v c), fun r v c => ih _ e (r.2.2 v c), fun r _ v c => ih _ e (r.2.2.2 v c)]
theorem Within.run {α : Type} {a n h} {s : Strategy ℕ α} : Within a n s → ∀ σ t file {T T' : List (ℕ × Tree)}, (∀ name places, (name = a → ∀ place ∈ places, place < n) → (T.lookup name).map (·.opening places) = (T'.lookup name).map (·.opening places)) →
    ((s.salted σ).run t T file).evaluate h = ((s.salted σ).run t T' file).evaluate h := by
  induction s <;> intro w σ t file T T' e <;> simp only [Strategy.salted, Strategy.run, evaluate_bind] <;> rename_i ih
  · exact ih w _ _ _ e
  · exact ih w _ _ _ fun name places u => by simp only [List.lookup_cons]; split; exacts [rfl, e _ _ u]
  · exact ih _ (w _ (by simp [Coins, Cell.value])) _ _ _ e
  · exact ih _ (w _ ⟨by simp, by simp only [evaluate_mapM, List.forall_mem_map]; rintro (_ | _ | _) - <;> simp [Cell.value]⟩) _ _ _ e
  · rw [ih w.2 _ _ _ e]; simp only [List.flatMap_def, List.map_filterMap]
    rw [List.filterMap_congr fun name m => e name _ fun c => w.1 (c ▸ m)]
  · exact ih _ (w _) _ _ _ e
/-- Salts beyond the last leaf aren't read. -/
theorem Life.made_alike {R Tail : Type} (A : Life R Tail) {x r} {μ ν : Bool → Master Tail} (w : ∀ c t s z second, Within (A.part c).anchor.1 (A.part c).anchor.2.leaves (A.tries c x t r.1 s z second).2)
    (e : ∀ c, (μ c).1 = (ν c).1 ∧ (μ c).2.2 = (ν c).2.2 ∧ ∀ place < (A.part c).anchor.2.leaves, (μ c).2.1 place = (ν c).2.1 place) (h) : (A.made x μ r).evaluate h = (A.made x ν r).evaluate h := by
  have build {shape : TreeShape} {u v : Leaves} (k : ∀ place < shape.leaves, u place = v place) : ((shape.build u).evaluate h).root = ((shape.build v).evaluate h).root ∧
      ∀ l, (∀ place ∈ l, place < shape.leaves) → ((shape.build u).evaluate h).opening l = ((shape.build v).evaluate h).opening l := by
    simp only [TreeShape.build, evaluate_bind, evaluate_mapM, List.map_congr_left fun i m => congrArg (fun y : _ × _ => (shape.rule.hash i y.1 y.2).evaluate h) (k i (List.mem_range.1 m))]
    split <;> simp only [evaluate_bind, evaluate_pure] <;> exact ⟨trivial, fun l m => congrArg (· ++ _) (List.flatMap_congr fun i j => by rw [k i (m i j)])⟩
  have one c s : ((filled (A.part c)).salted.release s ((A.prover c x (μ c).1 r.1 s).salted ((μ c).onto (half c r.2)))).evaluate h = ((filled (A.part c)).salted.release s ((A.prover c x (ν c).1 r.1 s).salted ((ν c).onto (half c r.2)))).evaluate h := by
    obtain ⟨a, b⟩ := build (u := (A.part c).anchor.2.salted (fun i => ([], A.word c x (ν c).1 s i)) (μ c).2.1) (v := (A.part c).anchor.2.salted (fun i => ([], A.word c x (ν c).1 s i)) (ν c).2.1) fun i m => congrArg (·, _) ((e c).2.2 i m)
    have run z second σ t more := (w c (ν c).1 s z second).run (h := h) σ t [] (T := ((A.part c).anchor.1, _) :: more) (T' := ((A.part c).anchor.1, _) :: more) fun name l u => by
      simp only [List.lookup_cons]; split; exacts [congrArg some (b l (u (beq_iff_eq.1 ‹_›))), rfl]
    unfold Committed.release Committed.sealLeaf Committed.Prover.salted Attempts.salted Attempts.write
    simp only [Life.prover, Master.onto, e, evaluate_bind, evaluate_pure, if_true, one_ne_zero, if_false, a, run, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, apply_ite (DeterministicOracleAlgorithm.evaluate h)]
  simp only [Life.made, evaluate_bind, evaluate_pure, one]
/-- The salts of a master, in their places. -/
def Master.into {Tail : Type} (μ : Master Tail) (leaves : ℕ) (σ : Salts) : Salts := fun i => if i.2.1 = 0 then if i.2.2 < leaves then μ.2.1 i.2.2 else σ i else if i.2.1 = 1 ∧ i.2.2 = 0 then μ.2.2 else σ i
end FlashProve.Compiler.Kits
namespace KL.Troupe
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits
open _root_.KL.Guarded (sides)
variable {p : ℕ} [Big p] {I : Type} (C : Troupe p I) (N : ℕ) (first : C.Mode) (blank : C.Secrets) (V : C.Secrets → Prop) (admits : C.Mode → List ClientRequest → Prop) (trees batches : ℕ) (link : Bool)
def forget {X : Type} (P : Committed ℕ X) : Committed ℕ Unit := { P with Randomness := Unit, leaf _ _ _ _ := ([], []), answer _ _ _ _ := ([], []) }
def tailed (t : Bool → Slot p N) (o : C.S.Both C.H) : C.S.Both C.H := (renew (t false).tape o.1, renew (t true).tape o.2)
def life : Life ℕ (Slot p N) := let Q m := (C.strings.at (T := C.kinds (C.S.Both C.H)) m).dress (C.laidAll m); let A := C.S.model; let B := C.S.safe; let H := C.S.plansOf C.H
  { T := C.kinds (C.S.Both C.H), Safeguard := _, Verdict := _, Secrets := _, Tape := _, Q, rounds m := (Q m).rounds, pieces := C.S.index.pieces, model := A.scheme.dress A.schemeLayout, guard := C.S.indexScheme.dress C.S.guardLayout
    bare := C.clad first blank V, told := (C.node ⟨⟨fun _ => [], C.H.view, 0⟩, ⟨fun _ => [], C.H.view, 0⟩, 0⟩ first blank trees ⟨0, 0⟩).told, admits, trees, leaves := 2 ^ 35, batches, put := C.tailed N
    part
      | false => forget ((A.renamed KL.given).dress (A.labelled (bif link then "link" else "weights") "" "sample"))
      | true => forget ((B.renamed guardWord).dress (B.labelled (bif link then "link2" else "safeguard") "" "sample2"))
    word
      | false, x, t, _ => column A.rows (A.wordOf (A.tailOf (H false) t.tape 0) x.1.1 false)
      | true, x, t, s => column B.rows (B.wordOf (B.tailOf (H true) t.tape 0) (C.W.load s x).2.1 false)
    answer
      | false, x, t, s => A.scheme.answer s x.1 (A.tailOf (H false) t.tape 0)
      | true, x, t, s => (C.S.at s).safe.scheme.answer s (C.W.load s x).2 (B.tailOf (H true) t.tape 0)
    copy
      | false, x, o, _ => column A.rows (A.wordOf (A.tailOf _ o.1 1) x.1.1)
      | true, x, o, s => column B.rows (B.wordOf (B.tailOf _ o.2 1) (C.W.load s x).2.1)
    tries
      | false, x, t, o, s, z => fun second => ([link.toUInt8, second.toUInt8], ((A.holder _ C.W.model KL.given "" "" "" x.1 (renew t.tape o.1)).attempts s [] z second).2)
      | true, x, t, o, s, z => fun second => ([link.toUInt8, second.toUInt8], (((C.S.at s).safe.holder _ (C.W.safe s) guardWord "" "" "" (C.W.load s x).2 (renew t.tape o.2)).attempts s [] z second).2)
    asked | false => A.askedOnce | true => B.askedOnce }
variable {C N first blank V admits trees batches link}
variable (C N) in
/-- Tails and salts of both masters, in the place of those that were drawn. -/
def written (μ : Bool → Master (Slot p N)) (r : C.S.Both C.H × Salts) : C.S.Both C.H × Salts := (C.tailed N (μ · |>.1) r.1, fun i => if i.1 = 0 then (μ false).into C.S.code.n r.2 i else if i.1 = 4 then (μ true).into C.S.guard.code.n r.2 i else r.2 i)
section
variable (L : PairLinks) (K : I → PairLinks) (budget) (h : Hash) (x : C.Secrets) (μ : Bool → Master (Slot p N)) (r : C.S.Both C.H × Salts)
theorem padded (yes : C.S.passes) (ρ) : let A := C.life N first blank V admits trees batches link
    (A.made x μ r).evaluate h = (A.made x (fun c => ((μ c).1, fun i => (C.written N μ ρ).2 (bif c then 4 else 0, 0, i), (μ c).2.2)) r).evaluate h := by
  have k {R : System p} {H W w d z second} (y : R.accepts) : Within KL.given R.code.n (Strategy.answer [dom] [0] false ((R.attemptOnce H W false w d second z).dress (R.layoutOf false (R.offline second).moves) 0 0 0 true)) :=
    And.intro (fun m => absurd (List.mem_singleton.1 m) (show KL.given ≠ dom by decide)) <| within_dress (shape := ⟨R.code.n, 0, .whole, false⟩) _ (f := true) (taken := 0) List.lookup_cons_self ((R.once_follows H W y w d second z).regular (fun j => (R.low' _ _ j).1) (R.trees_start y false (more := []) rfl fun _ _ => rfl))
  intro A
  refine Life.made_alike A (fun c t s z second => ?_) (fun c => ?_) h <;> cases c
  · exact k (W := C.W.model) (w := x.1) (d := renew t.tape r.1.1) (z := z) (second := second) (sides yes).1
  · exact k (R := (C.S.at s).safe) (W := C.W.safe s) (w := (C.W.load s x).2) (d := renew t.tape r.1.2) (z := z) (second := second) (sides yes).2
  · exact ⟨rfl, rfl, fun i (m : i < C.S.code.n) => (if_pos m).symm⟩
  · exact ⟨rfl, rfl, fun i (m : i < C.S.guard.code.n) => (if_pos m).symm⟩
theorem first_life (yes : C.S.passes) : let A := (C.node L first blank trees budget).narrow V admits; let B := C.life N first blank V admits trees batches false; let kept := (B.made x μ r).evaluate h; let ρ := C.written N μ r
    (A.honest.release A.honest.first x ρ).evaluate h = (kept.2.1.commitment, kept.files) ∧ ∀ m l, (once A x none ρ m l).run h = (B.once x (r, kept) m l).run h := by
  intro A B kept ρ
  have made m : ((drawString C.S.index.pieces).evaluate h, ((C.firstAt m).release (A.honest.committers m x ρ)).evaluate h) = kept := by
    simp only [kept, B, padded h x μ r yes r]
    simp only [Life.made, evaluate_bind, evaluate_pure, release_at (P := C.firstAt m) rfl]
    exact congrArg₂ (fun u v : DeterministicOracleAlgorithm (Release ℕ) => (_, u.evaluate h, v.evaluate h)) (release_same rfl rfl rfl rfl fun _ _ w => by cases w <;> rfl) (release_same rfl rfl rfl rfl fun _ _ w => by cases w <;> rfl)
  refine ⟨by simp only [← made first, Strategies.release, evaluate_bind, evaluate_pure]; rfl, fun m l => serve_same fun t => (prove_on (P := C.firstAt m) rfl _ _ ⟨rfl, rfl, rfl, rfl⟩ h).trans ?_⟩
  rw [← made m]; rfl
set_option maxHeartbeats 800000 in
theorem later_life (yes : (Spun.atLink C.S).passes) (j ρ) : let A := (C.node L first blank trees budget).narrow V admits; let B := (C.atLink L K).life N first blank V admits trees batches true; let kept := (B.made x μ r).evaluate h; let ρ := C.written N μ ρ
    ((renewal A x ρ j r).evaluate h).2 = kept.files ∧ ∀ m l, (once A x (some (j, r)) ρ m l).run h = (B.once x (r, kept) m l).run h := by
  intro A B kept ρ'
  have twice {a b} (t : Slot p N) (u v : Tape p a b) : renew (renew t.tape u) v = renew t.tape v := funext fun s => by simp only [renew]; split <;> rfl
  have a s : C.S.model.schemeLayout.proof true s = (Spun.atLink C.S).model.schemeLayout.proof false s := by
    show C.S.model.layoutOf false _ = (Spun.atLink C.S).model.layoutOf false _
    unfold System.layoutOf; erw [C.S.side_layout false s]; rfl
  have b s : C.S.guardLayout.proof true s = (Spun.atLink C.S).guardLayout.proof false s := by
    show C.S.safe.layoutOf false _ = (Spun.atLink C.S).safe.layoutOf false _
    unfold System.layoutOf; erw [C.S.side_layout true s]; rfl
  let side := A.honest.afterLink A.later j r
  let f {T : Type} (att : T → Iop.Prover ℕ (Bytes × (ℕ → Bytes))) (w : Bool) σ (d : T) lay : Bytes × Strategy ℕ _ := ([1, w.toUInt8], (Strategy.answer [dom] [0] false ((att d).dress lay 0 0 0 true)).salted σ)
  have made m : ((drawString C.S.index.pieces).evaluate h, ((A.later.after m).release (side.committers m x ρ')).evaluate h) = kept := by
    refine Eq.trans ?_ (padded (C := C.atLink L K) h x μ r yes ρ).symm
    change _ = (B.made ..).evaluate h
    simp only [Life.made, evaluate_bind, evaluate_pure, release_at (P := A.later.after m) rfl]
    rw [show (A.later.after m).randomString = C.S.index.pieces from rfl, show B.pieces = C.S.index.pieces from rfl]
    generalize (drawString _).evaluate h = s
    refine congrArg₂ (fun u v : DeterministicOracleAlgorithm (Release ℕ) => (s, u.evaluate h, v.evaluate h)) ?_ ?_ <;> refine release_same rfl rfl rfl rfl fun _ z w => ?_
    · exact (congrArg₂ (f ((Spun.atLink C.S).model.attemptOnce ((Spun.atLink C.S).plansOf (C.S.after C.H L) false) (C.W.atLink C.S).model false x.1 · w z) w (r.2 ⟨2 + w.toNat, ·⟩)) (twice ..) (a w)).trans (by cases w <;> rfl)
    · exact (congrArg₂ (f (((Spun.atLink C.S).at s).safe.attemptOnce ((Spun.atLink C.S).plansOf (C.S.after C.H L) true) ((C.W.atLink C.S).safe s) false (C.W.load s x).2 · w z) w (upper r.2 ⟨2 + w.toNat, ·⟩)) (twice ..) (b w)).trans (by cases w <;> rfl)
  refine ⟨by simp only [← made first, renewal, Strategies.release, evaluate_bind, evaluate_pure]; rfl, fun m l => serve_same fun t => (prove_on (P := A.later.after m) rfl _ _ ⟨rfl, rfl, rfl, rfl⟩ h).trans ?_⟩
  have e {u v : (A.later.after m).Prover} (a : u.copy = v.copy) (b : u.free = v.free) (c : u.seat = v.seat) (d : u.attempts = v.attempts) : u = v := by cases u; cases v; simp_all
  let q := B.honest.strategy m x r t (textsOf l)
  rw [← made m, e (u := side.strategy m x ρ' t _) (v := ⟨q.copy, q.free, q.seat, q.attempts⟩) (Eq.trans (b := 1) rfl rfl) (Eq.trans (b := littleEndian 32 0) rfl rfl)
    ((C.dressed_seat first blank V trees m x r t _).trans ((congrArg (seatOf t.2) (C.entry_atLink L K m x t.1 _)).trans ((C.atLink L K).dressed_seat first blank V trees m x r t _).symm))
    ((C.dressed_attempts first blank V trees m x r t _).trans ((congrArg₂ (clothed t.2) (C.room_atLink L K m.1) (C.attempt_atLink L K m x _ t.1 _)).trans ((C.atLink L K).dressed_attempts first blank V trees m x r t _).symm))]
  rfl
theorem written_drawn (yes : C.S.passes) (two : 2 ≤ trees) (drawn : ∀ c, μ c ∈ ((master _ (bif c then C.S.guard.code.n else C.S.code.n)).run h).support) : let law := (C.dressed first blank V trees).sample.run h
    r ∈ law.support → C.written N μ r ∈ law.support := by
  have quiet {α : Type} {a : RandomizedOracleAlgorithm α} (k : a.QueryBound 0) : a.run h = lawOf a := run_quiet h _ _ k
  have one {g n σ} {μ : Master (Slot p N)} (a : g = 0 ∨ g = 4) (b : n ≤ 2 ^ 35) (d : μ ∈ ((master _ n).run h).support) (m : σ ∈ (saltLaw trees (2 ^ 35) 32).support) : (fun i => if i.1 = g then μ.into n σ i else σ i) ∈ (saltLaw trees (2 ^ 35) 32).support := by
    obtain ⟨_, -, d⟩ := mem_bind d; obtain ⟨u, du, d⟩ := mem_bind d; obtain ⟨v, dv, rfl⟩ := mem_map_run d
    rw [quiet (Twin2.drawList_quiet ..)] at du; rw [quiet (Twin2.drawBytes_quiet _)] at dv
    rw [saltLaw, tableOver_fresh (mem_indices (group := g) (tree := 1) (place := 0) (by omega) two (by norm_num)), ← saltLaw, ite_self]
    refine (PMF.mem_support_bind_iff ..).2 ⟨_, (congrArg (_ ∈ PMF.support ·) (row_law (trees := trees) (g := g) (t := 0) (by omega) (by omega) (ite_self _) n b)).mpr ((PMF.mem_support_bind_iff ..).2 ⟨σ, m, (PMF.mem_support_map_iff ..).2 ⟨u, du, rfl⟩⟩), (PMF.mem_support_map_iff ..).2 ⟨v, dv, funext fun ⟨i, j, k⟩ => ?_⟩⟩
    simp only [update_apply, Master.into, Prod.mk.injEq]; split_ifs <;> first | rfl | omega
  rw [show (C.dressed first blank V trees).sample.run h = lawOf (withSalts (CodeToy.uniform (C.S.Both C.H)) trees (2 ^ 35) 32) from quiet (withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _)]
  refine fun m => mem_withSalts.2 ⟨law_uniform (C.S.Both C.H) ▸ PMF.mem_support_uniformOfFintype _, Eq.mp (congrArg (· ∈ _) (funext fun i => ?_))
    (one (.inl rfl) (C.S.model.sizes (sides yes).1).1 (drawn false) (one (.inr rfl) (C.S.safe.sizes (sides yes).2).1 (drawn true) (mem_withSalts.1 m).2))⟩
  refine ite_congr rfl (fun e => ?_) fun _ => rfl
  simp only [Master.into, e]; rfl
end
variable {w b n : ℕ} {g ε : ℝ≥0∞} (k : C.Steady w b n g ε)
include k
set_option maxHeartbeats 800000 in
theorem Steady.lifeGood {once asks moves : ℕ} (met : ∀ x m requests, V x ∧ admits m requests ∨ x = blank ∧ requests = [] → C.Met x m requests) (room : w + n + 2 ≤ trees) (long : 2 * w + 1 ≤ moves)
    (few : ∀ i second, effort ((C.room i).online second) ≤ asks) (le : C.S.toPair.sizes.start ≤ once) (serves : batches ≤ C.H.serves) (size : ∀ c, (C.S.plansOf C.H c).size ≤ N)
    (only : ∀ c, ∀ q ∈ (C.S.plansOf C.H c).viewOnce.answers, q.2.1 = KL.given → q.1 = givenAns) :
    Nonempty ((C.life N first blank V admits trees batches link).Good ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, once, b⟩ moves once asks) := by
  obtain ⟨h, u⟩ := Iop.Proof.laidOutHides (draws := C.even first blank V) (bounds := ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩) (k.hides first blank met) (k.noGuess first blank) (k.setApart first blank)
  have yes : C.S.passes := k.one.base.1.passes; have one := sides yes; have plans := k.one.sides
  have wide := C.S.lengths.imp (·.trans k.one.small.1) (·.1.trans k.one.small.1)
  have cheap : C.S.model.proverSizes.start ≤ once ∧ C.S.safe.proverSizes.start ≤ once ∧ C.S.index.counts.sum ≤ once := ⟨((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans le, ((Nat.le_add_left ..).trans (Nat.le_add_right ..)).trans le, (Nat.le_add_left ..).trans le⟩
  have light : C.S.toils false 32 := let ⟨_, _, h, _⟩ := k.one.base.2; h.light false
  have a x d s := System.neatOnce (H := C.S.plansOf C.H false) C.W.model one.1 KL.given "" "" "" x d s wide.1 (show w ≤ trees by omega) cheap.1
  have a' s x d := System.neatOnce (S := (C.S.at s).safe) (H := C.S.plansOf C.H true) (C.W.safe s) one.2 guardWord "" "" "" x d s wide.2 (show w ≤ trees by omega) cheap.2.1
  have more {s trees shapes} (k : Neat (N := ℕ) (α := Bytes × (ℕ → Bytes)) s none trees shapes (2 * w + 1) once) : Neat s none trees shapes moves once := { k with short τ y := (k.short τ y).imp (·.trans long) (·.trans long) }
  have law : lawOf (C.life N first blank V admits trees batches link).bare.sample = PMF.uniformOfFintype (C.S.Both C.H) := law_uniform (C.S.Both C.H)
  refine ⟨{
    hides := h
    rare _ := by rw [u]; exact le_rfl
    small := small_mono (k.cladSmall first blank) ⟨le_rfl, le_rfl, le_rfl, le_rfl, le, le_rfl⟩
    within := k.cladWithin first blank room
    same _ _ _ _ _ _ := rfl
    blind _ _ := ⟨fun _ _ => rfl, fun _ => law ▸ PMF.mem_support_uniformOfFintype (α := C.S.Both C.H) _⟩
    plain := ⟨show guardWord ≠ KL.given by decide, C.S.index.length_pieces.trans_le cheap.2.2, serves, fun
      | false => ⟨⟨nofun, nofun, rfl, rfl⟩, rfl, show KL.given ≠ dom by decide, (a blank.1 0 []).1⟩
      | true => ⟨⟨nofun, nofun, rfl, rfl⟩, rfl, show KL.given ≠ dom by decide, (a' [] (C.W.load [] blank).2 0).1⟩⟩
    neat := fun
      | false, x, t, o, s => (a x.1 (renew t.tape o.1) s).2.imp fun _ => .imp_right fun k z => ⟨more (k z).1, fun c => ⟨rfl, (k z).2 c⟩⟩
      | true, x, t, o, s => (a' s (C.W.load s x).2 (renew t.tape o.2)).2.imp fun _ => .imp_right fun k z => ⟨more (k z).1, fun c => ⟨rfl, (k z).2 c⟩⟩
    turn m x o t texts := ⟨rfl, fun s d d' c => ?_⟩
    long := fun
      | false, x, t, o, s, z => have k := C.S.model.named_small _ C.W.model KL.given "" "" "" one.1 x.1 (renew t.tape o.1) s z (x := 0) (y := 0) (z := 0) le_rfl; ⟨k.2.1, k.2.2.1, k.2.2.2.2.2 1 le_rfl le_rfl⟩
      | true, x, t, o, s, z => have k := (C.S.at s).safe.named_small _ (C.W.safe s) guardWord "" "" "" one.2 (C.W.load s x).2 (renew t.tape o.2) s z (x := 0) (y := 0) (z := 0) le_rfl; ⟨k.2.1, k.2.2.1, k.2.2.2.2.2 1 le_rfl le_rfl⟩
    inner := fun | false, _, _, m | true, _, _, m => ((System.mem_askedOnce _).1 m).2
    opened := fun
      | false, x, t, o, s, z => System.openedBy C.W.model one.1 plans.1 KL.given "" "" "" x.1 (renew t.tape o.1) s (k.one.once.1 _).1 ((of_decide_eq_true light).1 false) cheap.1 z
      | true, x, t, o, s, z => System.openedBy (S := (C.S.at s).safe) (C.W.safe s) one.2 plans.2 guardWord "" "" "" (C.W.load s x).2 (renew t.tape o.2) s ((k.1 s x).once.2 _).1 ((of_decide_eq_true light).1 true) cheap.2.1 z
    law s z seen answer := (C.S.model.lawOnce (C.S.plansOf C.H false) link.toUInt8 (z false) (seen false) (answer false)).bind fun u =>
      ((C.S.at s).safe.lawOnce (C.S.plansOf C.H true) link.toUInt8 (z true) (seen true) (answer true)).map fun v c => bif c then v else u
    beside x t s z places _ small := ?_
    drops c x s z starts := ?_ }⟩
  · have f := ((C.crew s x).at m.1).both_follows (C.plan m.1) ((C.crew s x).wit m.1) (k.one.each m.1).passes m.2 (C.W.load s x) o t texts d.1 d'.1 c
    cases c <;> exact ⟨f.aside, fun _ _ _ => few_le (f.runs' (fun x => by rw [Nat.zero_add]; rfl) _ _ _) (few ..)⟩
  · obtain ⟨u, eu, hu⟩ := System.besideOnce C.W.model one.1 plans.1 KL.given "" "" "" link.toUInt8 x.1 (t false).tape s (k.one.once.1 _).1 (only false) (z false) (small false)
    obtain ⟨v, ev, hv⟩ := System.besideOnce (S := (C.S.at s).safe) (C.W.safe s) one.2 plans.2 guardWord "" "" "" link.toUInt8 (C.W.load s x).2 (t true).tape s ((k.1 s x).once.2 _).1 (only true) (z true) (small true)
    refine dominated_seeds (seeds := fun (o : C.S.Both C.H) c => bif c then v o.2 else u o.1) ?_ fun o kept => funext fun | false => hu o.1 (kept false) | true => hv o.2 (kept true)
    refine Eq.trans ?_ (congrArg₂ (fun a b : PMF (Offline ℕ) => a.bind fun u => b.map fun v c => bif c then v else u) eu ev).symm
    rw [law]; simp only [uniform_pair, PMF.bind_map, PMF.map_bind, PMF.map_comp]; rfl
  have all := (h.abortOffline x s (fun _ => ⟨default, z, default⟩) starts).trans_eq (congrFun u s)
  have mean {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {put : Slot p N → A → A} (even : ((PMF.uniformOfFintype _).bind fun t => (PMF.uniformOfFintype A).map (put t)) = PMF.uniformOfFintype A)
      (f : A → ℝ≥0∞) {π : C.S.Both C.H → A} (e : (PMF.uniformOfFintype _).map π = PMF.uniformOfFintype A) : Prob.expect (PMF.uniformOfFintype _) (fun t => Prob.expect (PMF.uniformOfFintype _) fun o => f (put t (π o))) = Prob.expect (PMF.uniformOfFintype _) fun o => f (π o) := by
    rw [← Prob.expect_map _ π f, e]; conv_rhs => rw [← even, Prob.expect_bind]
    exact congrArg _ (funext fun t => by rw [Prob.expect_map, ← e, Prob.expect_map])
  erw [law] at all ⊢
  cases c
  · exact ((mean (B := Unit) (Slot.uniform (size false)) (fun d => ((C.S.model.holder _ C.W.model KL.given "" "" "" x.1 d).attempts s [] (digestBytes z) false).2.dropped) (uniform_fst (.refl _))).trans_le (Prob.expect_mono _ fun _ => le_self_add)).trans all
  · exact ((mean (B := Unit) (Slot.uniform (size true)) (fun d => (((C.S.at s).safe.holder _ (C.W.safe s) guardWord "" "" "" (C.W.load s x).2 d).attempts s [] (digestBytes z) false).2.dropped) (uniform_fst (.prodComm ..))).trans_le
      (Prob.expect_mono _ fun _ => le_self_add.trans le_add_self)).trans all
end KL.Troupe
