-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Writer.Run
import Proofs.Writer.Salts

/-! `Encoding.commitOutput` gives the files of the implementation's `Committed.release`. -/

noncomputable section
namespace Proofs.Writer
open Statements Proofs.Prover Proofs.Compiler
open FlashProve.Compiler (Coins SearchesFind Committed)
open DeterministicAlgorithm (evaluate_bind evaluate_pure)
variable {α β γ Secret Secret' : Type} {h : Hash}

/-- A release of the page is copy 1 of the implementation's. The copy is the oracle `name`, with `n` symbols. -/
structure SameRelease (h : Hash) (name n : ℕ) (r : CommitOutput) (r' : FlashProve.Compiler.Release ℕ) : Prop where
  commitment : r'.commitment = r.commitment
  proof : r'.weightsFile = r.proof
  copy : r'.namesFile 1 = r.copy
  statement : (r'.statement 1).evaluate h = r.statement
  data : r'.data 1 = (r.sample, [])
  trees : ∃ tree, r'.trees 1 = [(name, tree)] ∧ SameTree n r.sent.2 tree

theorem levels_one (x : Bytes) : (FlashProve.Compiler.levels [x]).evaluate h = [[x]] := by
  simp [FlashProve.Compiler.levels, FlashProve.Compiler.levelsAbove]

theorem length_seal (S : Encoding Secret) (salt symbol) : ((S.saltedCommitment.build salt symbol).evaluate h).root.length = 32 := by
  simp [OracleFormat.build, Encoding.saltedCommitment, OracleFormat.InFours, over_eq, levels_one, FlashProve.Compiler.top, LeafRule.hash, length_hash]

theorem length_point (S : Encoding Secret) (g root) : ((S.point g root).evaluate h).length = 32 := by
  simp only [Encoding.point, evaluate_bind, length_hash]

theorem flush_chain (state label data) : ((chain state label data).evaluate h).flush.evaluate h = (chain state label data).evaluate h := by
  rw [Transcript.flush, if_pos]; rfl
  simp only [chain, evaluate_bind, evaluate_pure]

theorem toUInt8_eq (b : Bool) : (if b then 1 else 0 : UInt8) = b.toUInt8 := rfl

theorem shaped_release (S : Encoding Secret) (g linking string secret c salts fresh) : let r := (S.commitOutput g linking string secret c salts fresh).evaluate h
    r.sample.length = 32 + S.answerLength → Shaped S h r := by
  simp only [Encoding.commitOutput, evaluate_bind, evaluate_pure]
  intro long
  have one := length_seal (h := h) S
  generalize (twoAttempts _).evaluate h = y at long ⊢
  refine ⟨?_, ?_, rfl, long⟩ <;> dsimp only
  · rw [List.take_left' (by simp only [List.length_append, long, length_seal, length_hash, List.length_cons, List.length_nil]; omega)]
  · rw [List.append_assoc, List.drop_left' (l₁ := _ ++ _ ++ _) (by simp only [List.length_append, length_seal, length_hash, List.length_cons, List.length_nil]), List.take_left' long]

theorem opened_release (S : Encoding Secret) (g linking string secret c salts) {fresh : Salts} (full : ∀ i, (fresh (1, 1, i)).length = 32) :
    Opened h S.copy ((S.commitOutput g linking string secret c salts fresh).evaluate h).sent := by
  simp only [Encoding.commitOutput, evaluate_bind, evaluate_pure]
  exact opened_build _ (.inr full) _

/-- At the level of the compiler, given that each attempt ends alike. -/
theorem release_same {S : Encoding Secret} {g linking : Bool} {part : Committed ℕ Secret'} (m : S.Matches g part)
    {link : FlashProve.Compiler.LinkProof ℕ} (label : linking → link.label = (roleTags g).link) {string secret} {c : Committer S}
    {salts fresh : Salts} (prover : (part.via link linking).Prover) {good : Bytes → Prop} {size : FlashProve.Iop.Size} {symbols}
    (sized : size.symbols = S.word.symbols) (word : ∀ p < S.word.symbols, S.encode string secret c.randomness p = symbols p)
    (encodes : S.Encodes part string secret (c.randomness, salts) prover.secret prover.randomness)
    (copy : ∀ place < S.copy.symbols, prover.copy string 1 place = (fresh (1, 1, place), c.copy string place))
    (attempts : ∀ root point second, point.length = 32 → ∃ st,
      prover.attempts string root point second = ([linking.toUInt8, second.toUInt8], .answer [0] [0] false st) ∧
      ∀ (t : Transcript) sent trees file, t.state.length = 32 → Holds [(1, size, symbols)] sent trees →
        Ends (¬second) (fun b a => b.1 = a ∧ a.length = 32 + S.answerLength ∧ b.2 1 = [] ∧ good a)
          ((((if linking then S.link else S.offline) second string point
            (S.honestOutOfDomainAnswer string secret c.randomness point) []).write (fun index => fresh (2 + second.toNat, index))
              (c.prover second string point []) 0 t sent file).evaluate h) ((st.run t.toSrc trees file).evaluate h)) :
    let r := (S.commitOutput g linking string secret c salts fresh).evaluate h
    SameRelease h (bif g then 8 else 1) S.copy.symbols r (((part.via link linking).release string prover).evaluate h) ∧
      r.sent.1 = c.copy string ∧ r.sample.length = 32 + S.answerLength ∧ good r.sample := by
  have tw := build_same (h := h) S.word _ _ _ encodes.leaf
  have tc := build_same (h := h) S.copy _ _ _ copy
  dsimp only at tw
  generalize hw : (S.word.build _ _).evaluate h = w at tw
  generalize hw' : (S.word.toShape.build _).evaluate h = w' at tw
  generalize hc : (S.copy.build _ _).evaluate h = k at tc
  generalize hc' : (S.copy.toShape.build _).evaluate h = k' at tc
  have lp := length_point (h := h) S g w.root
  have hp' : ((part.via link linking).point w.root).evaluate h = (S.point g w.root).evaluate h := by
    simp only [Committed.point, Committed.via, m.sampleLabel, m.sampleFrame]; rfl
  generalize hp : (S.point g w.root).evaluate h = point at lp hp'
  have shape : (part.via link linking).sealShape = S.saltedCommitment.toShape := by
    simp only [Committed.sealShape, Committed.via, m.answerLength, m.sealTree]; rfl
  have ts := build_same (h := h) S.saltedCommitment (fun _ => salts (0, 1, 0))
    (fun _ => w.root ++ point ++ S.honestOutOfDomainAnswer string secret c.randomness point)
    ((part.via link linking).sealLeaf string prover.secret prover.randomness w.root point) fun _ _ => by
      simp only [Committed.sealLeaf, Committed.via, encodes.answer point lp]
  have ls := length_seal (h := h) S (fun _ => salts (0, 1, 0))
    (fun _ => w.root ++ point ++ S.honestOutOfDomainAnswer string secret c.randomness point)
  generalize hs : (S.saltedCommitment.build _ _).evaluate h = s at ts ls
  generalize hs' : (S.saltedCommitment.toShape.build _).evaluate h = s' at ts
  have files : (part.via link linking).fileHashes.evaluate h = [] := by
    simp only [Committed.fileHashes, Committed.via, m.publicFiles]; rfl
  have commitment : ((part.via link linking).commitment s.root).evaluate h = (S.ofSaltedCommitment s.root).evaluate h := by
    simp only [Committed.commitment, Src.evaluate_bind, files, List.append_nil]
    simp only [Committed.via, m.frame]; rfl
  have named : (part.via link linking).label = if linking then (roleTags g).link else (roleTags g).commit := by
    cases linking; exacts [m.label, label rfl]
  have lk := length_hash (h := h) (tagged 21 k.root)
  have hk' : (FlashProve.Compiler.hash (FlashProve.Compiler.tagged 21 k.root)).evaluate h = (Statements.hash (tagged 21 k.root)).evaluate h := rfl
  generalize hk : (Statements.hash (tagged 21 k.root)).evaluate h = kh at lk hk'
  obtain ⟨second, file, a, ⟨index, values⟩, kept, ours, theirs, rfl, len, empty, ok⟩ := twoAttempts_eq (h := h)
    (agree := fun (b : Bytes × (ℕ → Bytes)) a => b.1 = a ∧ a.length = 32 + S.answerLength ∧ b.2 1 = [] ∧ good a)
    (attempt := fun second => do
      ((if linking then S.link else S.offline) second string point (S.honestOutOfDomainAnswer string secret c.randomness point) []).write
        (fun index => fresh (2 + second.toNat, index)) (c.prover second string point []) 0
        (← chain (littleEndian 32 0) (if linking then (roleTags g).link else (roleTags g).commit)
          (S.proofLabel ++ S.label ++ ([linking.toUInt8, second.toUInt8] ++ s.root ++ kh)))
        [(1, S.encode string secret c.randomness, w)] (s.opening [0]))
    (attempts := prover.attempts string w.root point) (label := if linking then (roleTags g).link else (roleTags g).commit)
    (statement := (S.proofLabel ++ S.label ++ · ++ s.root ++ kh)) (trees := [(1, w'), (0, s')]) fun second => by
      obtain ⟨st, e, ends⟩ := attempts w.root point second lp
      have opened : (([0].filterMap ([(1, w'), (0, s')].lookup ·)).flatMap (·.opening [0])) = s.opening [0] := by
        simpa [List.lookup] using ts.2 [0] (by simp [Encoding.saltedCommitment])
      simp only [e, FlashProve.Compiler.Strategy.run, Src.evaluate_bind, evaluate_bind, Bool.false_eq_true, if_false, chain_eq,
        flush_eq, flush_chain, opened, List.nil_append, List.append_assoc]
      exact ends _ _ _ _ (length_chain ..) (Holds.nil.cons 1 (sized ▸ word) (sized ▸ tw))
  have pair (s a b) : (if linking then S.link s string a b [] else S.offline s string a b []) = (if linking then S.link else S.offline) s string a b [] := by
    cases linking <;> rfl
  have bare : S.indexer.evaluate h = {} := by rw [Encoding.indexer, m.noIndex]; rfl
  have v : (part.via link linking).anchor = (1, S.word.toShape) ∧ (part.via link linking).copy = (bif g then 8 else 1, S.copy.toShape) ∧
      (part.via link linking).copies = 1 ∧ (part.via link linking).configuration = S.proofLabel ++ S.label ∧
      (part.via link linking).sealName = 0 ∧ (part.via link linking).indexLength = 32 + S.answerLength ∧
      (part.via link linking).leaf = part.leaf := ⟨m.anchor, m.copy, m.copies, m.configuration, m.sealName, m.indexLength, rfl⟩
  have top : FlashProve.Compiler.top [[kh]] = kh := rfl
  simp only [Encoding.commitOutput, evaluate_bind, evaluate_pure, bare, IndexKey.tagBytes, IndexKey.sample, List.drop_nil, List.take_nil, List.append_nil, ite_self, pair, toUInt8_eq, hw, hc, hp, hs, hk, ours]
  refine ⟨?_, trivial, len, ok⟩
  simp only [Committed.release, Src.evaluate_bind, Src.evaluate_pure, FlashProve.Compiler.evaluate_mapM, v, named, shape, hw', tw.1, hp',
    List.range_one, List.map_cons, List.map_nil, Nat.zero_add, hc', tc.1, hk', levels_one, top, hs', ts.1, files, commitment,
    List.append_nil, theirs]
  obtain ⟨st, e, -⟩ := attempts w.root point second lp
  dsimp only at empty len
  refine ⟨rfl, by simp only [e, Option.getD_some], ?_, ?_, by simp only [empty, Option.getD_some], k', rfl, tc⟩
  · simp [empty, FlashProve.Compiler.neighbours, tc.1]; rfl
  · simp only [e, Src.evaluate_bind, Src.evaluate_pure, empty, List.append_nil, Nat.sub_self, List.getD_cons_zero, tc.1]
    rw [List.take_left' (by simp [ls, lk, len]; omega)]; rfl

variable (scheme : FlashProve.Iop.Scheme ℕ Secret') (layout : FlashProve.Iop.SchemeLayout ℕ) (linking : Bool)

/-- A scheme as the compiler sees it, at the setup or at a link. -/
abbrev partOf : Committed ℕ Secret' := (scheme.dress layout).salted.via ⟨layout.linkLabel, scheme.rounds layout true⟩ linking

variable {scheme} in
/-- A committer as the compiler sees it. `salts` are the word's, and `fresh` those of the copy and the proof. -/
def proverOf (a : scheme.Prover) (salts fresh : Salts) : (partOf scheme layout linking).Prover :=
  ⟨a.secret, (a.randomness, salts), fun string copy place => (fresh (1, copy, place), a.copy string copy place),
    fun string _ point second => ([linking.toUInt8, second.toUInt8], .answer [layout.sealName] [0] false
      (((a.attempt string second point).dress (layout.proof linking second) 0 0 0 true).salted (fresh ⟨2 + second.toNat, ·⟩)))⟩

variable {scheme layout linking}

theorem dress_of_rounds {S : Encoding Secret} {string} {second : Bool}
    (e : scheme.rounds layout linking string [0, second.toUInt8] = S.rounds linking string [0, second.toUInt8])
    {point : Bytes} (len : point.length = 32) (answer) :
    ((if linking then S.link else S.offline) second string point answer []).toRounds id =
      ((bif linking then scheme.link else scheme.offline) string second point answer).dress (layout.proof linking second) 0 0 0 := by
  injection e with _ _ _ e
  have e := congrFun e [[point ++ (point ++ answer)]]
  have s : FlashProve.Iop.isSecond [0, second.toUInt8] = second := by cases second <;> rfl
  have d : (point ++ (point ++ answer)).drop 64 = answer := by rw [← List.append_assoc, List.drop_left' (by simp [len])]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.drop_left' len, List.take_left' len, d, s] at e
  rw [← e]; cases linking <;> rfl

/-- One secret's release. Whatever the implementation's acceptance passes on holds of the page's sample. -/
theorem release_eq (finds : SearchesFind h) {S : Encoding Secret} {g} (m : S.Matches g (scheme.dress layout).salted)
    (lm : linking → S.LinkMatches g ⟨layout.linkLabel, scheme.rounds layout true⟩)
    (light : ∀ second j, (layout.proof linking second).work j ≤ 32) {trees} (two : 2 ≤ trees) {string secret} {c : Committer S}
    {a : scheme.Prover} (commits : Commits trees S secret c a string) {next} (accepts : Accepts scheme linking string a next)
    {salts salts' fresh fresh'} (near : Near trees salts salts') (near' : Near trees fresh fresh') :
    let r := (S.commitOutput g linking string secret c salts fresh).evaluate h
    SameRelease h (bif g then 8 else 1) S.copy.symbols r
        (((partOf scheme layout linking).release string (proverOf layout linking a salts' fresh')).evaluate h) ∧
      r.sent.1 = c.copy string ∧ r.sample.length = 32 + S.answerLength ∧
      next [(scheme.copy.1, scheme.copy.2, a.copy string 1)] (r.sample, []) := by
  have sealName : layout.sealName = 0 := m.sealName
  have wordName : scheme.word.1 = 1 := congrArg (·.1) m.anchor
  refine release_same m (fun l => (lm l).label) (proverOf layout linking a salts' fresh')
    (good := fun sample => next [(scheme.copy.1, scheme.copy.2, a.copy string 1)] (sample, []))
    (size := scheme.word.2) (congrArg (·.2.leaves) m.anchor) (fun p lt => (commits.word p lt).symm)
    ⟨fun p lt => Prod.ext (near (0, 0, p) (.inl (by dsimp; omega))) (commits.word p lt),
      fun point len => Prod.ext (near (0, 1, 0) (.inl two)) (commits.answer point len)⟩
    (fun p lt => Prod.ext (near' (1, 1, p) (.inl two)) (commits.copy p lt)) fun root point second len => ?_
  refine ⟨_, by simp only [proverOf, sealName]; rfl, fun t sent trees' file long holds => ?_⟩
  have plays := commits.plays second point len
  have accepted := (accepts.2.2 point second len).2
  dsimp only at accepted
  rw [wordName, commits.answer point len] at accepted
  rw [plays.same]
  refine (write_ends finds (light second) _ _ _ _ 0 0 0 _ t _ sent trees' file (dress_of_rounds ?_ len _) accepted plays.robust plays.sends
    (fun n place o => near' (2 + second.toNat, n, place) o) long holds).imp id fun ⟨x, e, k⟩ => ⟨x, e, ?_⟩
  · cases linking
    · exact m.rounds string [0, second.toUInt8]
    · exact (lm rfl).rounds _ _
  · obtain ⟨e, l, v, -, n⟩ := k
    have v := List.eq_nil_of_length_eq_zero (v.trans m.valuesLength)
    dsimp only [id] at e
    rw [v, ← e] at n
    exact ⟨e.symm, e ▸ l.trans m.indexLength, v, n⟩

theorem steady_once (finds : SearchesFind h) {S : Encoding Secret} {g} (m : S.Matches g (scheme.dress layout).salted)
    (light : ∀ second j, (layout.proof false second).work j ≤ 32) {trees string secret} {c : Committer S}
    {a : scheme.Prover} (commits : Commits trees S secret c a string) {next} (accepts : Accepts scheme false string a next) : SteadyOnce S h string secret c := by
  intro tree point fresh second t symbols opened len full long
  have plays := commits.plays second point len
  have accepted := (accepts.2.2 point second len).2
  dsimp only at accepted ⊢
  rw [show scheme.word.1 = 1 from congrArg (·.1) m.anchor, commits.answer point len] at accepted
  rw [plays.same]
  refine ⟨by rw [← commits.answer point len]; exact (accepts.2.2 point second len).1.trans m.answerLength, ?_⟩
  exact write_steady finds (light _) full _ _ _ 0 0 0 _ _ _ _ (dress_of_rounds (linking := false) (m.rounds string [0, second.toUInt8]) len _) accepted plays.robust long
    (Reads.nil.cons 1 (congrArg (·.2.leaves) m.anchor) (congrArg (·.2.leafLength) m.anchor) (fun p lt => (commits.word p lt).symm) opened)

end Proofs.Writer
