-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Batch.Papers
import Proofs.MasterSound.Check
import Proofs.Masters.Defs

/-! The release of a master matrix is the implementation's. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Masters
open Statements Proofs.Prover HashCore.F128
open FlashProve.Compiler (Star.Side Star.Posted)
open KL.Final (Footing JoinedBy)
open Top (tapeOf)

theorem near_eq {a b} (k : Writer.Near (2 ^ 26) a b) : b = a := funext fun i => k i (.inr rfl)

theorem length_column (n f) : (bytesOf 16 [n] f).length = 16 * (n + 1) := by
  simp [bytesOf, indicesWithin, littleEndian, List.length_flatMap, mul_comm]

theorem lies_of {C : CommitmentFormat} {half} (symbols : C.copySymbols = (copySize half).symbols) (rows : C.rows + C.spareRows = half.rows)
    (pos : 0 < half.rows) {g linking string secret plan M tables ρ salts fresh h name r'} (full : FlashProve.Compiler.Salts.Full fresh 32) :
    let r := (C.encoding.commitOutput g linking string secret (C.committer linking plan M tables ρ) salts fresh).evaluate h
    Writer.SameRelease h name C.copySymbols r r' → Lies r ((FlashProve.Compiler.Star.sideOf r').evaluate h) half := by
  intro r same
  obtain ⟨tree, e, t⟩ := same.trees
  have sent : r.sent = ((C.committer linking plan M tables ρ).copy string,
      ((C.oracle true).build (fun p => fresh (1, 1, p)) ((C.committer linking plan M tables ρ).copy string)).evaluate h) := by
    cases linking <;> simp only [r, Encoding.commitOutput, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure] <;> rfl
  have long p : ((C.committer linking plan M tables ρ).copy string p).length = 16 * half.rows := (length_column ..).trans (by omega)
  simp only [FlashProve.Compiler.Star.sideOf, Src.evaluate_bind, Src.evaluate_pure, e]
  refine ⟨same.statement, congrArg (·.1) same.data, symbols ▸ t, fun p lt => ?_⟩
  show r.sent.1 p = ((tree.opening [p]).drop 32).take (16 * half.rows)
  have salt : (fresh (1, 1, p)).length = 32 := (full _).trans (by simp [FlashProve.Compiler.zeroSalts, FlashProve.Compiler.littleEndian])
  rw [t.2 [p] (by simpa [symbols] using lt), sent]
  generalize (C.committer linking plan M tables ρ).copy string = copy at long
  simp only [OracleFormat.build, DeterministicAlgorithm.evaluate_bind]
  rw [if_neg (by simp [OracleFormat.InFours, CommitmentFormat.oracle])]
  simp only [DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, CommitmentFormat.oracle, List.flatMap_singleton,
    List.append_assoc, List.take_of_length_le salt.le, List.drop_left' salt, List.take_left' (long p)]

theorem key_empty {W} {S : Encoding W} (plain : S.index = none) {g l s w c a b h} : ((S.commitOutput g l s w c a b).evaluate h).key = {} := by
  simp only [Encoding.commitOutput, Encoding.indexer, plain, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Option.elim]

theorem commits_at {W W' trees} {S : Encoding W} {w} {c : Committer S} {scheme : FlashProve.Iop.Scheme ℕ W'} {a : scheme.Prover} {s}
    (k : Writer.Commits trees S w (c.at []) a s) : Writer.Commits trees S w c a s := ⟨k.1, k.2, k.3, k.4⟩

theorem room_of {S : KL.System p128} {H : KL.Plans} (yes : S.accepts) (plans : H.accepts S.toPrograms) : KL.volume [S.tail - 1, S.rows - 1] ≤ H.size := by
  obtain ⟨tail, -, room, -⟩ := of_decide_eq_true plans
  have rows := (of_decide_eq_true yes).2.2.1
  exact le_of_eq_of_le (by simp only [KL.volume_cons]; erw [Nat.sub_add_cancel tail, Nat.sub_add_cancel rows]; exact congrArg _ (Nat.mul_one _)) room

theorem room {C l plan s} {S : KL.System p128} {H} (k : Plans.Ready C l plan s S H) : KL.volume [S.tail - 1, S.rows - 1] ≤ H.size := room_of k.yes k.plans

theorem stock_coupled {Z Both : Type} {D : KL.Ridden p128 Z Both} {Shared certs tails ε moves asks} (f : D.Each Shared certs tails ε moves asks)
    {g} (front : D.front = g) {C : CommitmentFormat} {plan c} (ready : Plans.Ready C false plan [] D.A D.plans)
    {frame} (format : C = Before.formatOf D.A 0 c (fun _ => D.A.onceData) frame) (plain : D.A.near false = none) {half} (symbols : C.copySymbols = (copySize half).symbols) (rows : D.A.rows = half.rows) (tail : D.A.tail = half.tail)
    (light : ∀ second j, (D.layout.proof false second).work j ≤ 32) (z blank : Z) {secret : C.Secret} {M σ} (own : ∀ r c, M [c.1, r.1] = secret.1 r c)
    (root : M = (D.root z).1) (branch : (D.once z).branch (D.root z) = 0) (once : (D.once z).once (D.root z) = Function.update σ 5 (D.root z).1) (h) :
    Coupled (fun (a : CommitOutput × RandomTape) (b : D.A.Drawn D.plans × Star.Posted × Star.Side) =>
        a.2.array 1 [half.tail - 1, half.rows - 1] = KL.tapeLeaf b.1 1 [half.tail - 1, half.rows - 1] ∧ (b.2.1 = (a.1.commitment, a.1.proof, a.1.copy) ∧ a.1.key = {}) ∧ Lies a.1 b.2.2 half)
      (RandomizedAlgorithm.run h do
        let ρ ← RandomTape.sample D.plans.slots D.plans.size
        let salts ← drawSalts 32
        let release ← withWorkFallback (C.encoding.commitOutput (!g) false [] secret
          (C.committer false plan (fun _ => M) (fun _ => Function.update σ 5 M) ρ) salts salts)
        pure (release, ρ))
      (((D.stockBy blank).make z).run (ruledHash h)) := by
  obtain ⟨_, f⟩ := f z
  subst root
  simp only [RandomizedAlgorithm.run_bind, run_ruled, PMF.pure_bind, RandomizedAlgorithm.run_pure, FlashProve.Compiler.Star.Stock.make,
    run_bind', Src.run_step, run_done]
  rw [salted_bind]
  refine (Writer.salted_near (R := fun a b => a = tapeOf b) (tape' := FlashProve.Compiler.CodeToy.uniform (D.A.Drawn D.plans))
    (Coupled.of_map_left tapeOf (by rw [Plans.run_sample, Plans.run_uniform]) fun _ _ => rfl) le_rfl 32).map ?_
  rintro ⟨_, salts⟩ - ⟨d, salts'⟩ - ⟨⟨⟩, near, full⟩
  obtain rfl : salts' = salts := near_eq near
  have m : C.encoding.Matches (!g) ((D.A.renamed D.name).dress D.layout).salted := by
    have k := (Iop.system_matches ready.yes ready.shape.pt format plain).1
    simp only [KL.Ridden.name, KL.Ridden.layout, front]
    cases g <;> exact ⟨⟨k.frame, rfl, rfl, k.anchor, Prod.ext rfl (congrArg Prod.snd k.copy :), rfl, k.indexLength, rfl, rfl,
      k.sampleFrame, rfl, rfl, k.answerLength, rfl⟩, k.noIndex, k.configuration, k.rounds, k.avoids⟩
  let a : (D.A.renamed D.name).Prover := ⟨D.root z, D.A.tailOf D.plans d 0, fun _ _ => D.word z d, fun _ => D.A.attemptOnce D.plans (D.once z) false (D.root z) d⟩
  have same := (Writer.release_eq (linking := false) (FlashProve.Compiler.searchesFind_on h) m nofun light (trees := 2 ^ 26) (by norm_num) (a := a)
    (commits_at (ready.commits d (D.once z) (D.root z) (secret := secret) (M := fun _ => (D.root z).1)
      (tables := fun _ => Function.update σ 5 (D.root z).1) own rfl branch once (.inr rfl) (x := []) fun a => by simp [ready.index, plain] at a)) (next := fun _ _ => True)
    (KL.System.once_accepts f.side.1 f.side.2.1 f.side.2.2.1 (f.side.2.2.2.1 ()) D.name [] (D.root z) d fun _ _ => trivial)
    (.refl _ salts') (.refl _ salts')).1
  simp only [FlashProve.Compiler.Star.Stock.release, Src.evaluate_bind, Src.evaluate_pure]
  exact ⟨Top.array_eq _ _ _ (rows ▸ tail ▸ room ready), ⟨Prod.ext same.commitment (Prod.ext same.proof same.copy), key_empty m.noIndex⟩,
    lies_of symbols (ready.shape.rows.trans rows) (rows ▸ ready.rows_pos) full same⟩

variable {files : ParsedVerifierDescription} {plans : KL.Klv.Scrolls} {setup : KL.Final.Setup} {F : Footing setup}
  {x : files.iop.Secrets → setup.Weights × setup.Safeguard} {T : Statements.Tables files} (G : Grounded plans F T x) (E : SameWeightsProverDescription files plans)

theorem honest : KL.Klv.honest E.sameWeights.joint.schedules E.joint E.sameWeights.contents.proofs (KL.Klv.tier E.sameWeights.joint.schedules.pair) :=
  (Bool.and_eq_true_iff.1 E.passes.1).1

include G in
theorem usable : Plans.Usable E.sameWeights.joint.schedules E.joint := by
  obtain rfl := G.base
  have meets := ((G.tie E 0 ([], [], [])).filled F.tables.model.blank).1.1
  refine ⟨⟨_, _, MasterSound.prepared E.sameWeights⟩, (KL.Klv.honest_plain (S := E.sameWeights.reading) (honest E) rfl rfl rfl).1.1, ?_⟩
  rintro (_ | _)
  · exact (Nat.zero_le _).trans_lt ((meets.1 ((G.tie E 0 ([], [], [])).W F.tables.model.blank).model.blank).1.trans_eq (List.length_map _))
  · exact (Nat.zero_le _).trans_lt ((meets.2.1 [] (((G.tie E 0 ([], [], [])).W F.tables.model.blank).safe []).blank).1.trans_eq (List.length_map _))

theorem index_empty (E : SameWeightsProverDescription files plans) : E.sameWeights.contents.papers.index = {} := ((of_decide_eq_true E.passes.2).2.2.2.2 rfl).1

theorem no_feed (E : SameWeightsProverDescription files plans) (s data) : E.sameWeights.reading.feed s data = data := by
  have : E.sameWeights.reading.index.made = [] := congrArg KL.Index.made (index_empty E)
  rw [KL.Guarded.feed, this]; rfl

abbrev formatAt (r : Bytes × Bytes × Bytes) : CommitmentFormat := { E.sameWeights.format with label := r.1, proofLabel := r.2.1 }
abbrev offline := oneTimeProgramOf E.sameWeights.joint E.joint true false (files.IsWeights, ⊤)
theorem unindexed : E.sameWeights.format.index = none := by
  have : E.sameWeights.joint.schedules.guard.part.near = none := Option.not_isSome_iff_eq_none.1 E.sameWeights.formed.2
  simp only [SameWeightsVerifierDescription.format, formatOf, halfOf, cond, this, Option.filter_none, Option.map_none]
theorem output_index {W} (S : Encoding W) {I} (e : I = S.index) (a b s w) (c : Committer S) : ({ S with index := I } : Encoding W).commitOutput a b s w { c with } = S.commitOutput a b s w c := by subst e; rfl
set_option maxRecDepth 20000 in
attribute [local irreducible] drawSalts withWorkFallback RandomTape.sample in
theorem release_eq (y : DomainSeparators) (r matrix σ) : E.release (y.withReference r) matrix σ = (do
    let ρ ← RandomTape.sample (offline E).lines (offline E).cells
    let salts ← drawSalts 32
    let release ← withWorkFallback ((formatAt E r).encoding.commitOutput true false [] ⟨matrix, trivial⟩
      ((formatAt E r).committer false (offline E) (fun _ => arrayOf matrix) (fun _ => Function.update σ 5 (arrayOf matrix)) ρ) salts salts)
    pure (release, ρ)) := by
  have none := unindexed E
  unfold SameWeightsProverDescription.release
  refine congrArg _ (funext fun ρ => congrArg _ (funext fun salts => congrArg (withWorkFallback · >>= _) ?_))
  have a : (formatAt E r).encoding.index = .none := congrArg (Option.map _) none
  have b : (E.sameWeights.iop.under (y.withReference r)).safeguard.index = .none := congrArg (Option.map _) (show E.sameWeights.iop.safeguard.index = .none from a)
  exact congrFun₂ (output_index (formatAt E r).encoding (b.trans a.symm) true false [] ⟨matrix, trivial⟩
    ((formatAt E r).committer false (offline E) (fun _ => arrayOf matrix) (fun _ => Function.update σ 5 (arrayOf matrix)) ρ)) salts salts
theorem ready_under {C l plan s} {S : KL.System p128} {H} (k : Plans.Ready C l plan s S H) (a b) : Plans.Ready { C with label := a, proofLabel := b } l plan s { S with bound := b, frame := a } H :=
  ⟨{ k.shape with }, k.yes, k.plans, k.arrays, k.index, k.schedule, k.instructs⟩

/-- What the release of a root asks. -/
structure Rooted {Z Both : Type} (D : KL.Ridden p128 Z Both) (g : Bool) (C : CommitmentFormat) (plan : ProverProgram) (half : KL.Klv.Half) (σ : Arrays Scalar) : Prop where
  front : D.front = g
  ready : Plans.Ready C false plan [] D.A D.plans
  format : ∃ frame, C = Before.formatOf D.A 0 (fun _ => True) (fun _ => D.A.onceData) frame
  plain : D.A.near false = none
  sizes : C.copySymbols = (copySize half).symbols ∧ D.A.rows = half.rows ∧ D.A.tail = half.tail
  light : ∀ second j, (D.layout.proof false second).work j ≤ 32
  once : ∀ z, (D.once z).branch (D.root z) = 0 ∧ (D.once z).once (D.root z) = Function.update σ 5 (D.root z).1
  tape : plan.lines = D.plans.slots ∧ plan.cells = D.plans.size
set_option maxHeartbeats 1000000 in
theorem rooted (σ r) : Rooted (G.tie E σ r).free false (formatAt E r) (offline E) (E.sameWeights.contents.half false) σ.1 := by
  have u := usable G E
  have := G.faithful
  have light := Plans.work_first (MasterSound.meaning E.sameWeights) (honest E)
  have bare := (G.tie E σ r).bare
  obtain rfl := G.base
  obtain ⟨X, W, meets, passes⟩ := F
  obtain rfl : X = _ := G.scrolls
  rw [offline, show files.IsWeights = _ from congrArg Prod.fst (files.conditions_eq 0)]
  let on (C : CommitmentFormat) : CommitmentFormat := { C with label := r.1, proofLabel := r.2.1 }
  exact ⟨rfl, ready_under (u.safe (E.sameWeights.contents.meant (files.contents 0).schedules false (files.rooms.setup 0).meaning.Format fun _ => True) (fun _ => True) []) ..,
      ⟨_, congrArg on ((MasterSound.safeguard_eq E.sameWeights (MasterSound.meaning E.sameWeights)).trans
        (congrArg (Before.formatOf _ 0 _ · _) (funext fun s => (no_feed E s _).trans (no_feed E [] _).symm)))⟩,
      congrArg (Option.filter _) bare, ⟨rfl, rfl, rfl⟩, fun a b => (light a b).2, fun _ => ⟨rfl, rfl⟩, rfl, rfl⟩

theorem release_coupled {z y σ σ' r} (l : DomainSeparators) (matrix : E.sameWeights.reference.Secret) (k : (G.tie E σ r).Matches z y) (same : y = arrayOf matrix) (fill : σ.1 = σ') (h : Hash) :
    let t := G.tie E σ r; let half := E.sameWeights.contents.half false
    Coupled (fun (a : CommitOutput × RandomTape) (b : t.free.A.Drawn t.free.plans × Star.Posted × Star.Side) =>
        a.2.array 1 [half.tail - 1, half.rows - 1] = KL.tapeLeaf b.1 1 [half.tail - 1, half.rows - 1] ∧ (b.2.1 = (a.1.commitment, a.1.proof, a.1.copy) ∧ a.1.key = {}) ∧ Lies a.1 b.2.2 half)
      ((E.release (l.withReference r) matrix σ').run h) (((t.free.stockBy t.blank).make (t.secret k)).run (ruledHash h)) := by
  subst fill
  obtain ⟨front, ready, ⟨_, format⟩, plain, ⟨a, b, c⟩, light, once, u, v⟩ := rooted G E σ r
  rw [release_eq, u, v]
  exact stock_coupled (G.tie E σ r).each front ready format plain a b c light _ _ (secret := ⟨matrix, trivial⟩) (Setup.arrayOf_apply matrix)
    (same.symm.trans ((G.tie E σ r).rootFacts (setup' := setup) k).2.1.symm) (once _).1 (once _).2 h

end Proofs.Masters
