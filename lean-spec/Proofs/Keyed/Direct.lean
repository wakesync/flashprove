-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keyed.Paste

/-! Encodings whose verifier holds the index of the commit proof, and the releases under the indexer's key. -/

noncomputable section
namespace Statements
open FlashProve KL.Paths
variable {Secret Secret' : Type}

/-- The encoding at a key, whose verifier reads the index's word in the place of each query to it. -/
@[reducible] def Encoding.direct (S : Encoding Secret) (key : IndexKey) : Encoding Secret :=
  { S.under key with
    offline second string point answer _ := let v := S.offline second string point answer key.sample
      S.index.elim v fun I => v.inline indexOracle (I.word []) }

@[reducible] def Committer.direct {S : Encoding Secret} (c : Committer S) (key : IndexKey) : Committer (S.direct key) :=
  ⟨c.randomness, c.copy, fun second string point _ => c.prover second string point (key.sample.take 32)⟩

@[reducible] def HolographicProtocol.direct (P : HolographicProtocol) (keys : IndexKey × IndexKey) : HolographicProtocol :=
  { P with weights := P.weights.direct keys.1, safeguard := P.safeguard.direct keys.2 }

@[reducible] def HonestProvers.direct {P : HolographicProtocol} (H : HonestProvers P) (keys : IndexKey × IndexKey) : HonestProvers (P.direct keys) :=
  { H with
    modelCommitter w ρ ρ' := (H.modelCommitter w ρ ρ').direct keys.1
    safeguardCommitter secrets ρ ρ' := (H.safeguardCommitter secrets ρ ρ').direct keys.2 }

/-- The indexers' keys for both commit proofs. -/
def HolographicProtocol.commitKeys (P : HolographicProtocol) (h : Hash) : IndexKey × IndexKey :=
  ((P.weights.indexer.evaluate h).key, (P.safeguard.indexer.evaluate h).key)

/-- The page's indexer makes what fits the implementation's key, word and tree. -/
structure Encoding.Stamped (S : Encoding Secret) (g : Bool) (part : Compiler.Committed ℕ Secret') (link : Compiler.LinkProof ℕ) (h : Hash)
    (K : Option (Once ℕ)) (D : Option (Direct ℕ)) (word : ℕ → Bytes) (tree : Compiler.Tree) : Prop where
  keyed : S.Keyed g part link (S.indexer.evaluate h).key K
  honest : ∀ string, Once.Honest part h string K D word tree
  word : ∀ I ∈ S.index, word = I.word []
  passes : Check.at h (S.checkKey (S.indexer.evaluate h).key) = some ()
end Statements

namespace Proofs.Keyed
open Statements Proofs.Prover Proofs.Compiler Proofs.Writer KL.Paths
open DeterministicAlgorithm (evaluate_bind evaluate_pure)
variable {Secret Secret' : Type} {S : Encoding Secret} {g : Bool} {part : FlashProve.Compiler.Committed ℕ Secret'} {link} {h : Hash} {K D word tree}

theorem avoids_inline {α} {n name w} (v : Verifier α) (k : v.Avoids n) : (v.inline name w).Avoids n := by
  induction v with
  | query own places next ih =>
    simp only [Verifier.inline]; split
    exacts [ih _ (k.2 _), ⟨k.1, fun f => ih f (k.2 f)⟩]
  | message _ _ ih | toss _ _ _ ih => exact fun m => ih m (k m)
  | oracle _ _ _ ih => exact ih k
  | _ => trivial

theorem inStep_append {α} {salts} (extra) (v : Verifier α) : ∀ s i t sent roots, InStep h salts v s i t sent roots → InStep h salts v s i t sent (roots ++ extra) := by
  induction v with
  | query own places next ih =>
    intro s i t sent roots k
    simp only [InStep] at k ⊢
    obtain ⟨x, a, y, b, c, k⟩ := k
    exact ⟨x, a, y, by rw [List.lookup_append, show roots.lookup own = some y from b]; rfl, c, ih _ _ _ _ _ _ k⟩
  | message _ _ ih => intro s i t sent roots k; cases s <;> simp only [InStep] at k ⊢; exact ⟨k.1, ih _ _ _ _ _ _ k.2⟩
  | oracle _ _ _ ih => intro s i t sent roots k; cases s <;> simp only [InStep] at k ⊢; exact ih _ _ _ _ (_ :: roots) k
  | toss _ _ _ ih => intro s i t sent roots k; cases s <;> simp only [InStep] at k ⊢; exact ⟨k.1, ih _ _ _ _ _ _ k.2⟩
  | _ => intro s i t sent roots k; cases s <;> simp only [InStep] at k ⊢

/-- The direct encoding matches the commitment with the direct rounds. -/
theorem direct_matches (k : S.Stamped g part link h K D word tree) : let key := (S.indexer.evaluate h).key
    (S.direct key).Matches g (Direct.part D part) ∧ (S.direct key).LinkMatches g (Direct.links D link) := by
  obtain ⟨keyed, honest, word, -⟩ := k
  generalize (S.indexer.evaluate h).key = key at *
  cases K with
  | none =>
    obtain ⟨m, l, rfl⟩ := keyed
    obtain rfl : D = none := honest []
    have u := under_empty m
    refine ⟨{ u with rounds := fun s o => (m.rounds s o).trans ?_, avoids := fun a b c d => ?_ }, ⟨l.label, l.rounds, l.avoids⟩⟩
    · simp only [Encoding.rounds, m.noIndex, Option.elim_none, Bool.false_eq_true, if_false]; rfl
    · simp only [m.noIndex, Option.elim_none]; exact m.avoids ..
  | some K =>
    obtain ⟨⟨I, index, name, -⟩, m, l⟩ := keyed
    obtain ⟨d, ⟨⟩, same, -⟩ := honest []
    replace index : S.index = some I := index
    refine ⟨{ m with configuration := same.1.trans m.configuration, rounds := fun s o => ?_, avoids := fun a b c d => ?_ }, ⟨l.label, fun s o => (congrFun₂ same.2 s o).trans (l.rounds s o), l.avoids⟩⟩
    · obtain ⟨_, ⟨⟩, -, fits, -⟩ := honest s
      refine (fits o).1.symm.trans ?_
      rw [show K.rounds s o = _ from m.rounds s o, name, word I index]
      split; swap; · rfl
      simp only [Encoding.rounds, index, Option.elim_some, Bool.false_eq_true, if_false, Verifier.toRounds_inline]
      exact if_neg (by simp [indexOracle])
    · simp only [index, Option.elim_some]; exact avoids_inline _ (m.avoids ..)

theorem indexer_direct (S : Encoding Secret) (key) : (S.direct key).indexer.evaluate h = {} := rfl

/-- A link under the indexer's key is the direct one. -/
theorem release_link (S : Encoding Secret) (g string secret c salts fresh) : let key := (S.indexer.evaluate h).key
    (S.commitOutput g true string secret c salts fresh).evaluate h =
      { ((S.direct key).commitOutput g true string secret (c.direct key) salts fresh).evaluate h with key } := by
  simp only [Encoding.commitOutput, evaluate_bind, evaluate_pure, indexer_direct, if_true, IndexKey.tagBytes, IndexKey.sample, List.drop_nil, List.take_nil, List.append_nil]
  rfl

theorem checkFile_link (S : Encoding Secret) (g string key C file) :
    Check.at h (S.checkString g true string key C file) = Check.at h ((S.direct key).checkString g true string {} C file) := by
  simp only [Encoding.checkString, Encoding.readProof, if_true, IndexKey.tagBytes, IndexKey.sample, List.drop_nil, List.take_nil, List.append_nil]
  rfl

/-- A commit file under the indexer's key is the direct one with the index's openings pasted in, and passes if that does. -/
theorem release_pasted (k : S.Stamped g part link h K D word tree) {string secret} {c : Committer S} {salts : Salts} (full : ∀ i, (salts i).length = 32) :
    let key := (S.indexer.evaluate h).key; let r := (S.commitOutput g false string secret c salts salts).evaluate h
    let r' := ((S.direct key).commitOutput g false string secret (c.direct key) salts salts).evaluate h
    SteadyOnce (S.direct key) h string secret (c.direct key) → Shaped (S.direct key) h r' →
    r = { r' with proof := (K.elim (pure r'.proof) fun K => K.paste part string r'.commitment r'.proof word tree).evaluate h, key } ∧
      r.proof.take (98 + S.answerLength) = r'.proof.take (98 + S.answerLength) ∧
      ∀ q, Check.at h ((S.direct key).checkString g false string {} r'.commitment r'.proof) = some q → Check.at h (S.checkString g false string key r'.commitment r.proof) = some q := by
  have direct := (direct_matches k).1
  obtain ⟨keyed, honest, word', -⟩ := k
  replace honest := honest string
  intro key r r' steady shaped
  cases K with
  | none =>
    obtain ⟨m, -, e⟩ := keyed
    have bare : S.indexer.evaluate h = {} := by rw [Encoding.indexer, m.noIndex]; rfl
    have same : r = { r' with key } := by
      simp only [r, r', key, Encoding.commitOutput, evaluate_bind, evaluate_pure, indexer_direct, bare, m.noIndex, Option.elim_none, IndexKey.tagBytes, IndexKey.sample, List.drop_nil, List.take_nil, List.append_nil]
      rfl
    obtain rfl : D = none := honest
    refine ⟨same, by rw [same], fun q yes => ?_⟩
    rw [same, show key = {} from e, checkFile_eq m, ← yes, checkFile_eq direct]; rfl
  | some K =>
    obtain ⟨⟨I, index, name, shape, root⟩, m, -⟩ := keyed
    replace index : S.index = some I := index
    suffices same : r = { r' with proof := (K.paste part string r'.commitment r'.proof word tree).evaluate h, key } ∧ r.proof.take (98 + S.answerLength) = r'.proof.take (98 + S.answerLength) by
      refine ⟨same.1, same.2, fun q yes => ?_⟩
      rw [checkFile_eq direct] at yes
      rw [same.1, checkFileWith_eq m, index, ← (Once.paste_passes honest yes).1, Once.first, name, shape, root]; rfl
    obtain ⟨d, -, -, fits, -, fills, -, treeK⟩ := honest
    obtain rfl := word' I index
    have tr := build_same (h := h) I.format (fun _ => []) (I.word []) (fun i => ([], I.word [] i)) fun _ _ => rfl
    have opens := opened_build (h := h) I.format (salt := fun _ => []) (.inl (by have := fills.bare; rwa [shape] at this)) (I.word [])
    rw [show (I.format.toShape.build _).evaluate h = tree by rw [treeK, shape]; rfl] at tr
    have sent : (S.indexer.evaluate h).sent = [(indexOracle, I.word [], (I.format.build (fun _ => []) (I.word [])).evaluate h)] := by
      simp only [Encoding.indexer, index, Option.elim_some, PublicIndex.commit, evaluate_bind, evaluate_pure]
    generalize (I.format.build _ _).evaluate h = T at tr opens sent
    have long := shaped.long
    have wo := opened_build (h := h) S.word (salt := fun place => salts (0, 0, place)) (.inr fun _ => full _) (S.encode string secret c.randomness)
    replace steady := fun point second t => steady _ point (fun index => salts (2 + second.toNat, index)) second t wo
    clear shaped direct
    simp only [r, r', Encoding.commitOutput, evaluate_bind, evaluate_pure, indexer_direct, sent, index, Option.elim_some, Bool.false_eq_true, if_false,
      show IndexKey.tagBytes {} = [] from rfl, List.append_nil, toUInt8_eq, show (S.indexer.evaluate h).key = key from rfl] at long steady ⊢
    change (S.under key).Matches g _ at m
    clear_value r r' key
    have rounds (b : Bool) : K.rounds string [0, b.toUInt8] = _ := (m.rounds string _).trans (if_pos rfl)
    have calm (b : Bool) (leaf) := by
      have := (fits [0, b.toUInt8]).2.1
      rw [rounds, name, shape, Encoding.rounds] at this
      exact this.2 [[leaf]]
    have second (b : Bool) : FlashProve.Iop.isSecond [0, b.toUInt8] = b := by cases b <;> rfl
    simp only [show (S.direct key).saltedCommitment = S.saltedCommitment from rfl, show (S.direct key).point g = S.point g from rfl, show (S.direct key).ofSaltedCommitment = S.ofSaltedCommitment from rfl] at long ⊢
    have lw := build_length (h := h) S.word (fun place => salts (0, 0, place)) (S.encode string secret c.randomness)
    generalize (S.word.build _ _).evaluate h = w at long steady lw ⊢
    have lp := length_point (h := h) S g w.root
    generalize hp : (S.point g w.root).evaluate h = point at long lp ⊢
    have la := (steady point false ⟨littleEndian 32 0, []⟩ lp (fun _ => full _) (Serves.littleEndian_length ..)).1
    replace steady := fun b t l => (steady point b t lp (fun _ => full _) l).2
    generalize S.honestOutOfDomainAnswer string secret c.randomness point = answer at long steady la ⊢
    have so := opened_build (h := h) S.saltedCommitment (salt := fun _ => salts (0, 1, 0)) (.inr fun _ => full _) (fun _ => w.root ++ point ++ answer) [0]
      (by simp [Encoding.saltedCommitment, lw, lp, la]; omega)
    have ls := build_length (h := h) S.saltedCommitment (fun _ => salts (0, 1, 0)) (fun _ => w.root ++ point ++ answer)
    generalize (S.saltedCommitment.build _ _).evaluate h = s at long so ls ⊢
    generalize (S.copy.build _ _).evaluate h = k at long ⊢
    have lk := length_hash (h := h) (tagged 21 k.root)
    generalize (Statements.hash (tagged 21 k.root)).evaluate h = kh at long lk ⊢
    have cut : ((w.root ++ point ++ answer).drop 32).take 32 = point ∧ (w.root ++ point ++ answer).drop 64 = answer ∧ (w.root ++ point ++ answer).take 32 = w.root :=
      ⟨by rw [List.append_assoc, List.drop_left' lw, List.take_left' lp], List.drop_left' (by simp [lw, lp]), by rw [List.append_assoc, List.take_left' lw]⟩
    replace calm (b : Bool) : Calm indexOracle I.format.symbols ((S.offline b string point answer key.sample).toRounds id) true := by
      have := calm b (w.root ++ point ++ answer)
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, cut, second, Bool.false_eq_true, if_false] at this
      exact this
    generalize v : (twoAttempts _).evaluate h = V
    revert long
    generalize u : (twoAttempts _).evaluate h = U
    intro long
    obtain ⟨b, x, y, out, rfl, rfl, x', y', rfl, rfl, z⟩ := twoAttempts_alike (Q := fun b x y out => ∃ x' y', x = s.opening [0] ++ x' ∧ y = s.opening [0] ++ y' ∧
        FlashProve.Compiler.Reading.at h (recode indexOracle (pasting (I.word []) tree) ((S.offline b string point answer key.sample).toRounds id)
          ((chain (littleEndian 32 0) (roleTags g).commit (S.proofLabel ++ key.tagBytes ++ S.label ++ ([0, b.toUInt8] ++ s.root ++ kh))).evaluate h).toSrc
          [(1, S.word.toShape, w.root), (0, S.saltedCommitment.toShape, s.root)]) x' = some ((out, y'), [])) u v
      (by simp only [evaluate_bind]; exact write_alike _ _ _ _ [_] _ _ _ (calm false) (fun _ => rfl) (by simp [indexOracle]))
      fun b => (steady b _ (length_chain ..)).imp (And.imp_right fun d y e => d (s.opening [0]) y ((evaluate_bind ..).symm.trans e)) fun k => by
        obtain ⟨x, y, out, kept, _, u, v, z⟩ := write_pasted (word := I.word []) tr (fun places lt => opens places fun i m => ⟨lt i m, by
          have := fills.long i (by rw [shape]; exact lt i m); rwa [shape] at this⟩) _ _ _ _ _ _ (s.opening [0]) (s.opening [0]) _ (calm b) (fun _ => rfl) (by simp [indexOracle]) (by simp [indexOracle])
          (inStep_append [(0, S.saltedCommitment, s.root)] _ _ _ _ _ _ k)
        exact ⟨_, _, out, kept, (evaluate_bind ..).trans u, (evaluate_bind ..).trans v, x, y, rfl, rfl, by have := (z []).1; rw [List.append_nil] at this; exact this⟩
    clear u v steady
    dsimp only [Option.getD_some] at long ⊢
    have l : ([0, b.toUInt8] : Bytes).length = 2 := rfl
    refine ⟨?_, by rw [List.take_left' (by simp [ls, lk, long]; omega), List.take_left' (by simp [ls, lk, long]; omega)]⟩
    congr 1
    have seen (rest) := (opening_same (h := h) S.saltedCommitment s.root [0] _).symm.trans (so rest)
    have front : FlashProve.Compiler.Reading.at h (ahead (K.keyed part) ((S.ofSaltedCommitment s.root).evaluate h)) ([0, b.toUInt8] ++ s.root ++ kh ++ out ++ (s.opening [0] ++ x')) =
        some ((([0, b.toUInt8], s.root, kh, out), ((chain (littleEndian 32 0) (roleTags g).commit (S.proofLabel ++ key.tagBytes ++ S.label ++ ([0, b.toUInt8] ++ s.root ++ kh))).evaluate h).toSrc,
          [(1, S.word.toShape, w.root), (0, S.saltedCommitment.toShape, s.root)]), s.opening [0] ++ x') := by
      have un : FlashProve.Compiler.Reading.at h ((K.keyed part).unseal s.root) (s.opening [0] ++ x') = some (w.root, s.opening [0] ++ x') :=
        unseal_at.2 ⟨rfl, ([w.root ++ point ++ answer], x'), by rw [sealShape_eq m.toShaped]; exact seen x', by
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil, cut]; exact (point_eq m.toShaped w.root).trans hp,
          by simp only [List.flatten_cons, List.flatten_nil, List.append_nil, cut]⟩
      at_simp [ahead, List.append_assoc, FlashProve.Compiler.Reading.at_read_append h l, FlashProve.Compiler.Reading.at_read_append h ls, FlashProve.Compiler.Reading.at_read_append h lk,
        FlashProve.Compiler.Reading.at_read_append h (long.trans m.indexLength.symm), commitment_eq m.toShaped, fileHashes_eq m.toShaped, un, m.configuration, m.label, m.anchor, m.sealName, sealShape_eq m.toShaped, chain_eq, List.append_nil]
      rw [if_pos ⟨by cases b <;> rfl, rfl⟩, Option.bind_some, un, show part.label = _ from m.label, show K.configuration = _ from m.configuration,
        show part.anchor = _ from m.anchor, show part.sealName = _ from m.sealName]
      simp only [List.append_assoc, List.nil_append]; rfl
    rw [Once.paste, Once.rewrite, Src.evaluate_bind, Src.evaluate_pure]
    refine (congrArg (Option.getD · _) (show FlashProve.Compiler.Check.at h _ = some _ from ?_)).symm
    have look : FlashProve.Compiler.Reading.at h (spent (openAll [(1, S.word.toShape, w.root), (0, S.saltedCommitment.toShape, s.root)] [0] [0])) (s.opening [0] ++ x') =
        some (([[w.root ++ point ++ answer]], s.opening [0]), x') := spent_at (by
      at_simp [openAll, List.mapM_cons, List.mapM_nil]; exact congrArg (Option.bind · _) (seen x'))
    at_simp [front, rounds, name, Encoding.rounds, recode, if_neg (show ¬[0] = [indexOracle] by simp [indexOracle]), look, Bool.false_eq_true, if_false, flush_eq, flush_chain,
      List.flatten_cons, List.flatten_nil, List.append_nil, cut, second]
    erw [z]; rfl

end Proofs.Keyed
