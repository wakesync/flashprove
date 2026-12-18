-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceFormed.lean: what the one-time proof under a seal does at the form that a seal asks. After KL/PathsFormed and KL/PathsHonest. -/
import KL.OnceForm
import KL.PathsHonest
set_option linter.unusedSectionVars false
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference Paths Act Counted
open scoped ENNReal NNRat
variable {p : ℕ} [Big p]
namespace System
variable (S : System p)
/-- The true rows, their code word, and their answers at points. -/
def onceRows : List ℕ → ZMod p := Public.rowsOf S.onceDefined (S.seen false S.onceData 0 0)
def onceWord : List ℕ → ZMod p := encoded S.onceSizes.1 S.onceSizes.2.1 S.onceSizes.2.2 (domLeaf S.toGround) S.onceRows
def onceAnswers (points : List ℕ → ZMod p) : List ℕ → ZMod p := encoded 2 S.onceSizes.2.1 S.onceSizes.2.2 points S.onceRows
theorem points_tagged {tag : Bytes} (long : tag.length = 64) : (S.tagged tag).points = readLeaf [1] (tag.drop 32) := by
  rw [points, List.length_append, long, show S.bound.length + 64 - 32 = S.bound.length + 32 from rfl, List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_cancel_left]; rfl
end System
namespace Programs.FormedOnce
variable {S : System p} (F : S.FormedOnce)
include F
theorem parts : ∃ x ∈ S.once.near, S.near false = some x ∧ S.onceSizes = (x.2.n, x.2.len, x.1) ∧ Public.sizes S.onceDefined = some S.onceSizes ∧ (∀ b, Public.front (S.onceSteps b) = S.onceDefined) ∧
    (∀ i ∈ Public.reads S.onceDefined, i ∈ S.once.book.base ∧ i ∉ [dom, givenAns, givenZ, indexZ, indexErrors]) ∧ (indexZ ∉ S.once.book.base ∧ indexErrors ∉ S.once.book.base) ∧
    (x.2.johnson ∧ x.2.skip = 0 ∧ errSample (2 * x.1) x.2 ≤ 1 / 2 ^ 140) ∧ ∀ b, Public.deafTo S.onceSizes.1 S.onceSizes.2.2 (S.onceEnds b) (S.onceSteps b) := by
  obtain ⟨x, e, k⟩ := (Option.any_eq_true _ _).1 F; obtain ⟨a, b, c, d, f, g, h⟩ := of_decide_eq_true k
  have s : S.onceSizes = (x.2.n, x.2.len, x.1) := by rw [Programs.onceSizes, e]; rfl
  refine ⟨x, e, by rw [Programs.near, e]; exact if_pos (of_decide_eq_true f.1).1, s, s ▸ a, fun | false => rfl | true => b, c, d, f, fun y => ?_⟩
  rw [s]; cases y; exacts [g, h.elim (fun z => by rw [(Prod.mk.inj z).1, (Prod.mk.inj z).2]; exact g) id]
theorem has : S.once.near.isSome := let ⟨_, e, _⟩ := F.parts; Option.isSome_iff_exists.2 ⟨_, e⟩
theorem sizes : Public.sizes S.onceDefined = some (S.onceSizes.1, S.onceSizes.2.1, S.onceSizes.2.2) := let ⟨_, _, k⟩ := F.parts; k.2.2.1
theorem positive : 0 < S.onceSizes.1 ∧ S.onceSizes.1 ≤ 2 ^ 35 ∧ 0 < S.onceSizes.2.1 ∧ 0 < S.onceSizes.2.2 := (Public.sizes_ok (p := p) (σ := 0) (ρ := 0) F.sizes).1
theorem tagged (tag) : (S.tagged tag).FormedOnce := F
/-- The rows follow from the definitions and the data that they read. -/
theorem rows_of {σ} (same : ∀ i ∈ Public.reads S.onceDefined, σ i = S.onceData i) : Public.rowsOf S.onceDefined σ = S.onceRows :=
  Public.rows_congr (Public.sizes_rows F.sizes).1 (Public.sizes_rows F.sizes).2 fun i a => by
    obtain ⟨_, -, -, -, -, -, k, -⟩ := F.parts; obtain ⟨u, v⟩ := k i a; simp only [List.mem_cons, not_or] at v
    rw [same i a, System.seen, if_neg v.1, if_neg v.2.1, if_neg v.2.2.1]; exact (if_pos u).symm
theorem seen_reads (z ans) : ∀ i ∈ Public.reads S.onceDefined, S.seen false S.onceData z ans i = S.onceData i := fun i a => by
  obtain ⟨_, -, -, -, -, -, k, -⟩ := F.parts; obtain ⟨u, v⟩ := k i a; simp only [List.mem_cons, not_or] at v
  rw [System.seen, if_neg v.1, if_neg v.2.1, if_neg v.2.2.1]; exact if_pos u
theorem rows_eq {A : System p} (G : A.FormedOnce) (defined : A.onceDefined = S.onceDefined) (same : ∀ i ∈ Public.reads S.onceDefined, A.onceData i = S.onceData i) : A.onceRows = S.onceRows :=
  (congrArg (Public.rowsOf · _) defined).trans (F.rows_of fun i a => (G.seen_reads 0 0 i (defined ▸ a)).trans (same i a))
theorem rows_tagged (tag) : (S.tagged tag).onceRows = S.onceRows := F.rows_eq (F.tagged tag) rfl fun _ _ => rfl
theorem laid {σ} (d : σ dom = domLeaf S.toGround) (same : ∀ i ∈ Public.reads S.onceDefined, σ i = S.onceData i) :
    Public.lay 0 S.onceDefined σ indexWord = clip [S.onceSizes.1 - 1, S.onceSizes.2.2 - 1] (S.onceWord + σ indexErrors) ∧ Public.lay 0 S.onceDefined σ indexAns = S.onceAnswers (σ indexZ) := by
  have k := Public.sizes_ok (σ := σ) (ρ := 0) F.sizes
  rw [F.rows_of same, d] at k; exact k.2.2.2.2
theorem off {i} (a : i ∈ Public.reads S.onceDefined) : i ≠ indexZ ∧ i ≠ indexErrors := by
  obtain ⟨_, -, -, -, -, -, k, -⟩ := F.parts; have v := (k i a).2; simp only [List.mem_cons, not_or] at v; exact ⟨v.2.2.2.1, v.2.2.2.2.1⟩
theorem onceAt (sample) : S.onceIndex sample indexWord = S.onceWord ∧ S.onceIndex sample indexAns = S.onceAnswers (readLeaf [1] sample) := by
  have k := F.laid (σ := update (update (S.seen false S.onceData 0 0) indexZ (readLeaf [1] sample)) indexErrors 0) rfl fun i a => by
    rw [update_of_ne (F.off a).2, update_of_ne (F.off a).1, F.seen_reads 0 0 i a]
  rw [update_self, add_zero, update_of_ne (by decide), update_self] at k
  exact ⟨k.1.trans (clip_clip _ _), k.2⟩
theorem start (z ans) : S.seen false S.onceData z ans indexZ = S.points ∧ S.seen false S.onceData z ans indexErrors = 0 := by
  obtain ⟨_, -, n, -, -, -, -, k, -⟩ := F.parts
  exact ⟨(if_neg k.1).trans ((S.beyond_eq ..).trans (if_pos ⟨rfl, by rw [n]; rfl⟩)), (if_neg k.2).trans ((S.beyond_eq ..).trans (if_neg fun e => absurd e.1 (by decide)))⟩
theorem steps (ans b) : ∃ o ∈ Public.keyed S.onceSizes.1 S.onceSizes.2.2 ans (S.onceSteps b), o.narrow ∧ o.asks ≤ 2 ^ 45 ∧
    ∀ σ x, o.verifier S.toGround (fun τ _ => S.index (S.offline b) τ) (update σ indexErrors x) 0 = o.verifier S.toGround (fun τ _ => S.index (S.offline b) τ) σ 0 := by
  obtain ⟨_, -, -, -, -, -, -, -, -, k⟩ := F.parts
  obtain ⟨o', e', k⟩ := (Option.any_eq_true _ _).1 (k b); replace k := of_decide_eq_true k
  obtain ⟨o, e⟩ := Option.isSome_iff_exists.1 ((Public.keyed_some (ans := ans)).trans (Option.isSome_iff_exists.2 ⟨_, e'⟩))
  obtain ⟨u, v, w⟩ := Public.keyed_alike (keep := Need.add {} (S.onceEnds b) []) e e'
  refine ⟨o, e, u ▸ k.1, v ▸ k.2.1, fun σ x => Ops.verifier_congr (keep := Need.add {} (S.onceEnds b) []) (fun τ τ' ρ a => ?_) fun i a => update_of_ne (fun z => k.2.2 (by rw [← w, ← z]; exact a)) ..⟩
  rw [System.index, System.index, a _ (by simp [add_ids, Programs.onceEnds]), a _ (by simp [add_ids, Programs.onceEnds])]
/-- The steps under any seal are calm and cheap. -/
theorem calm (sealed b σ) : Calm indexWord S.onceSizes.1 (S.onceFrom sealed b σ) true ∧ ∃ v, S.onceFrom sealed b σ = v.dress (S.layoutOf false (S.offline b).moves) 0 0 0 ∧ Costs v (2 ^ 45) ∧ Wide v := by
  obtain ⟨o, e, a, c, -⟩ := F.steps (answersIn S.onceSizes.2.2 sealed) b
  rw [System.onceFrom, show _ = some o from e]
  exact ⟨Public.keyed_calm (fun _ => rfl) F.positive.1 e, _, rfl, (Ops.costs a (c.trans (by norm_num))).imp_left (·.mono c)⟩
theorem calm_rounds (sealed o clear) : Calm indexWord S.onceSizes.1 (S.onceRounds sealed o) clear := by
  unfold System.onceRounds; split; swap; · trivial
  exact ⟨by rw [if_neg (by decide)]; decide, fun _ => (F.calm ..).1⟩
/-- **With the word read in the place of its opening, the steps under a seal with the true answers are the one-time proof's.** -/
theorem inlined {sealed : Bytes} {g E} (true' : readLeaf [1, S.onceSizes.2.2 - 1] (sealed.drop 64) = S.onceAnswers S.points) (spelt : Public.Spells S.onceSizes.1 S.onceSizes.2.2 g (S.onceWord + E)) (b point answer) :
    inline indexWord g (S.onceFrom sealed b (update (S.seen false S.onceData (samplePoints p point) (readLeaf [1, S.rows - 1] answer)) indexErrors E)) =
      (S.proofNear (S.offline b) E point answer).dress (S.layoutOf false (S.offline b).moves) 0 0 0 := by
  obtain ⟨o, e, -⟩ := F.steps (answersIn S.onceSizes.2.2 sealed) b
  obtain ⟨_, -, -, -, -, fronts, -⟩ := F.parts
  unfold System.proofNear; generalize hσ : update (S.seen false S.onceData (samplePoints p point) (readLeaf [1, S.rows - 1] answer)) indexErrors E = σ
  have l := F.laid (σ := σ) (hσ ▸ rfl) fun i a => by rw [← hσ, update_of_ne (F.off a).2, F.seen_reads _ _ i a]
  have k := Public.sizes_ok (σ := σ) (ρ := 0) F.sizes
  rw [show σ indexErrors = E from hσ ▸ update_self .., show σ indexZ = S.points from hσ ▸ (update_of_ne (by decide) ..).trans (F.start ..).1] at l
  rw [System.onceFrom, show _ = some o from e, Option.elim_some, inline_dress indexWord g (fun _ => rfl) _ 0 0 0 0, Public.keyed_spelt k.1.1 e, verifier_ops]
  · rfl
  · rw [fronts, k.2.2.2.1, l.2, ← true']
    intro u v a
    have := k.1.2.2.2
    rw [readLeaf, clip_in _ a, answersIn, Int.cast_natCast, List.drop_drop, show flat [1, S.onceSizes.2.2 - 1] [u, v] = u * S.onceSizes.2.2 + v by simp [flat, volume, Nat.sub_add_cancel this]]
  · rw [fronts, l.1]
    exact fun i a j c => (spelt i a j c).trans (clip_in _ (In.pair (by omega) (by omega))).symm
theorem near_zero (t point answer) : S.proofNear t 0 point answer = S.proofOnce t point answer := by
  rw [System.proofNear, update_eq_self_iff.2 (F.start ..).2.symm]; rfl
/-- The same for the honest word. -/
theorem inlined_plain {sealed : Bytes} (true' : readLeaf [1, S.onceSizes.2.2 - 1] (sealed.drop 64) = S.onceAnswers S.points) (s o) :
    inline indexWord (column S.onceSizes.2.2 S.onceWord) (S.onceRounds sealed o) = (S.scheme.dress S.schemeLayout).rounds s o := by
  show _ = ite _ _ _
  unfold System.onceRounds; split; swap; · rfl
  rw [Paths.inline, if_neg (by decide)]
  refine congrArg (Rounds.query _ _ _) (funext fun found => ?_)
  have k := F.inlined (E := 0) (g := column S.onceSizes.2.2 S.onceWord) true' (fun i _ j c => by
    rw [column, readLeaf_writeLeaf, clip_in _ (In.single (by omega))]; exact (add_zero _).symm) (Iop.isSecond o) ((found.flatten.flatten.drop 32).take 32) (found.flatten.flatten.drop 64)
  rwa [F.near_zero, update_eq_self_iff.2 (F.start ..).2.symm] at k
/-- **The steps under such a seal enforce, at any word under its root, what the one-time proof enforces at this word's errors.** -/
theorem enforces {sealed : Bytes} {z : Oracle} (true' : readLeaf [1, S.onceSizes.2.2 - 1] (sealed.drop 64) = S.onceAnswers S.points) (holds : z.length = S.onceSizes.1) (b point answer) {P : Bytes → Prop} {os es}
    (others : ∀ q ∈ os, q.1 ≠ indexWord) (k : (S.proofNear (S.offline b) (oracleLeaf S.onceSizes.1 S.onceSizes.2.2 z - S.onceWord) point answer).Enforces P os es) :
    (S.onceFrom sealed b (S.seen false S.onceData (samplePoints p point) (readLeaf [1, S.rows - 1] answer))).Enforces P (os ++ [(indexWord, z)]) ((S.layoutOf false (S.offline b).moves).credit es) := by
  have apart : (S.layoutOf false (S.offline b).moves).Distinct := fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj
  have one := enforces_inline (word := (z.getD · [])) (z := z) (fun q a => by simp [holds, a]) _ (F.calm sealed b _).1 others ((F.inlined (g := (z.getD · [])) (E := oracleLeaf S.onceSizes.1 S.onceSizes.2.2 z - S.onceWord) true' (fun i a j c => by
    rw [add_sub_cancel]; unfold oracleLeaf; rw [clip_in _ (In.pair (by omega) (by omega))]; rfl) b point answer).symm ▸ (Iop.Proof.enforcesDressed apart).2 k)
  obtain ⟨o, e, -, -, deaf⟩ := F.steps (answersIn S.onceSizes.2.2 sealed) b
  rw [System.onceFrom, show _ = some o from e, Option.elim_some] at one ⊢
  rwa [deaf] at one
/-- The errors of a word have the index's shape. -/
theorem errors_clip (z) : let E := oracleLeaf S.onceSizes.1 S.onceSizes.2.2 z - S.onceWord; clip [S.onceSizes.1 - 1, S.onceSizes.2.2 - 1] E = E := funext fun l => by
  simp only [oracleLeaf, System.onceWord, encoded, clip, Pi.sub_apply]; split <;> simp
/-- **The sample makes any word near, but for 2^-140.** -/
theorem near (E : List ℕ → ZMod p) : chance (List.range 1) (fun point => ¬ ∀ q ∈ S.once.near, Public.Near S.pt E (readLeaf [1] point.flatten) q.1 q.2) ≤ up (1 / 2 ^ 140) := by
  have pos := F.positive.2.2.2
  obtain ⟨x, m, -, s, -, -, -, -, ⟨j, skip, le⟩, -⟩ := F.parts; rw [s] at pos
  refine (Iop.Proof.chance_mono fun point n y => n fun q m' => ?_).trans ((sample_both S.distinct j 0 E x.1).trans (up_mono le))
  cases m.symm.trans m'
  rw [show readLeaf [1] point.flatten = samplePoints p point.flatten from clip_congr fun l a => by rcases a with _ | ⟨_, _ | _⟩; simp [flat, volume]]
  exact Public.near_of_pinned (of_decide_eq_true j).1 skip pos y.1 y.2
/-- **once_enforces under a seal**, at any word that is near. -/
theorem once_enforces (yes : S.accepts) (far : Certified S.toGround S.certs) (one : S.OneSetting) (forcing : S.Forcing) {sealed : Bytes} {z : Oracle} (true' : readLeaf [1, S.onceSizes.2.2 - 1] (sealed.drop 64) = S.onceAnswers S.points)
    (holds : z.length = S.onceSizes.1) (near : ∀ q ∈ S.once.near, Public.Near S.pt (oracleLeaf S.onceSizes.1 S.onceSizes.2.2 z - S.onceWord) S.points q.1 q.2) (b) {word point} (answer other)
    (apart : outsideF S.pt (oracleLeaf S.code.n S.rows word) (samplePoints p point) S.rows S.code) {claim : Bytes → Prop}
    (h : ∀ index, let w := S.load word (readLeaf [1, S.rows - 1] answer) (samplePoints p point) false; S.Format w → S.Fixes index other w → claim index) :
    (S.proofNear (S.offline b) (oracleLeaf S.onceSizes.1 S.onceSizes.2.2 z - S.onceWord) point answer).Enforces claim [(given, word)] ((S.tossesOf false (S.offline b).moves).map (up ·.2)) := by
  have c := F.errors_clip z; have _ := true'; have _ := holds
  obtain ⟨x, m, n, s, -⟩ := F.parts
  exact System.once_enforces_near yes far one forcing ((of_decide_eq_true yes).2.2.2.2.2 b).2.2.1 answer other n (by rw [s] at c ⊢; exact c) (near x m) apart fun i a => h i (a rfl)
variable (frame : Bytes)
/-- **The indexer's seal is taken, and its key fits** at each system with these programs and rows. -/
theorem honest (h : Hash) : let made := (S.indexerOnce frame).evaluate h
    made.sealed.length = 64 + 32 * S.onceSizes.2.2 ∧ Check.at h (S.unsealsOnce frame made.tag made.sealed) = some () ∧
    ∀ (R : List Bytes → System p) s, (R s).toPrograms = S.toPrograms → (R s).pt = S.pt → (∀ i ∈ S.once.book.base, (R s).onceData i = S.onceData i) → ∀ {A} (part : Committed ℕ A), part.anchor.1 = given → part.sealName = dom →
      Once.Honest part h s (some (S.onceKey R made.tag.1 made.sealed)) (some (S.onceDirect R made.tag.1)) made.word made.tree := by
  obtain ⟨-, -, -, pos⟩ := F.positive
  simp only [System.indexerOnce, evaluate_bind, evaluate_pure, (F.onceAt _).1, (F.onceAt _).2]
  generalize e : (Paths.treeOf _ _).evaluate h = tree
  have a : tree.root.length = 32 := e ▸ TreeShape.length_root ..
  generalize u : (sampleOf frame tree.root).evaluate h = sample
  have b : sample.length = 32 := by rw [← u, sampleOf, evaluate_bind]; exact (congrArg _ (evaluate_hash ..)).trans (HashCore.Dig.length_bytes _)
  generalize w : writeLeaf [1, S.onceSizes.2.2 - 1] _ = answers
  have c : answers.length = 32 * S.onceSizes.2.2 := by rw [← w, writeLeaf_length]; simp [volume]; omega
  generalize v : (idOf frame (tree.root ++ sample ++ answers)).evaluate h = id
  have d : id.length = 32 := by rw [← v, idOf, evaluate_bind]; exact (congrArg _ (evaluate_hash ..)).trans (HashCore.Dig.length_bytes _)
  have tag : (id ++ sample).takeD 64 0 = id ++ sample := by rw [List.takeD_eq_take _ (by simp [b, d]), List.take_of_length_le (by simp [b, d])]
  have x : (tree.root ++ sample ++ answers).take 32 = tree.root := by simp [a]
  have y : ((tree.root ++ sample ++ answers).drop 32).take 32 = sample := by simp [a, b]
  have z : readLeaf [1, S.onceSizes.2.2 - 1] ((tree.root ++ sample ++ answers).drop 64) = S.onceAnswers (readLeaf [1] sample) := by
    rw [List.drop_left' (by simp [a, b]), ← w, readLeaf_writeLeaf]; exact clip_clip ..
  refine ⟨by simp [a, b, c]; omega, ?_, fun R s same pt data A part anchor name => ⟨_, rfl, ⟨rfl, rfl⟩, fun o => ?_, by rw [anchor, name]; exact (by decide : given ≠ indexWord ∧ dom ≠ indexWord ∧ given ≠ dom),
    ⟨⟨8 * S.onceSizes.2.2, by show 16 * _ = _; omega⟩, rfl, fun _ _ => column_length pos _ _⟩, x.trans (e ▸ TreeShape.build_root ..), e.symm⟩⟩
  · simp only [System.unsealsOnce, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, x, y, u, v, tag, List.take_left' d, List.drop_left' d, and_self, if_true, true_and]
    rw [if_pos (by simp [a, b]; omega), Option.bind_some]; erw [y]
    exact if_pos ⟨(congrArg _ tag).trans (List.drop_left' d), by simp [a, b, c]; omega, z.trans (F.onceAt ..).2.symm⟩
  dsimp only [System.onceKey, System.onceDirect]; erw [tag]
  generalize R s = B at same pt data
  have G : B.FormedOnce := by rw [same]; exact F
  have rows : (B.tagged (id ++ sample)).onceRows = S.onceRows := (G.rows_tagged _).trans (F.rows_eq G (by rw [same]) fun i m => let ⟨_, _, k⟩ := F.parts; data i (k.2.2.2.2.1 i m).1)
  have sizes : (B.tagged (id ++ sample)).onceSizes = S.onceSizes := show B.onceSizes = _ by rw [same]
  have word : (B.tagged (id ++ sample)).onceWord = S.onceWord := by simp only [System.onceWord, rows, sizes, domLeaf, pt]
  have k := (G.tagged (id ++ sample)).inlined_plain (sealed := tree.root ++ sample ++ answers) (by
    rw [System.points_tagged _ (by simp [b, d]), List.drop_left' d, System.onceAnswers, rows, sizes]; exact z) s o
  rw [sizes, word] at k
  refine ⟨k, sizes ▸ (G.tagged _).calm_rounds .., ?_⟩
  unfold System.onceRounds; split; exacts [.inr ⟨_, by rw [name]⟩, .inl rfl]
theorem few_indexer : Few (S.indexerOnce frame) (41 * 2 ^ 35 + 4) Any := by
  obtain ⟨-, le, -⟩ := F.positive
  refine Counted.step (a := S.onceSizes.1 * 41) (build_few (one := indexShape S.onceSizes.1 S.onceSizes.2.2) ⟨Nat.clog_le_of_le_pow le, nofun⟩ rfl _) (fun _ _ => ?_) (by omega)
  refine Counted.step (a := 2) (P := Any) (Counted.step (few_chain ..) (fun _ _ => few_cell _ _) (by omega)) (fun _ _ => Counted.step (a := 2) (P := Any) (Counted.step (few_hash _) (fun _ _ => few_hash _) (by omega)) (fun _ _ => done trivial) ?_) ?_ <;> omega
/-- The rounds under a seal ask few hashes. -/
theorem few_rounds (sealed o t roots) (small : ∀ e ∈ roots, Small 35 (e : ℕ × TreeShape × Bytes).2.1) : Few ((S.onceRounds sealed o).run t roots) (47 + 2 ^ 45) Any := by
  unfold System.onceRounds; split; swap; · exact failR
  refine few_query small fun _ _ => ?_
  obtain ⟨v, e, k, -⟩ := (F.calm sealed (Iop.isSecond o) _).2
  dsimp only; rw [e]; exact few_le (k.few small) (by omega)
end Programs.FormedOnce
end KL
