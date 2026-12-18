-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsHonest.lean: the indexer's seal is taken and fits, and all steps with a seal ask few hashes. -/
import KL.PathsFormed
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference Paths Counted
namespace Paths
variable {α β W G V : Type}
theorem few_spent {x : Reading β} {n} (h : Few x n Any) : Few (spent x) n Any := fun file => Counted.step (m := Check) (h file) (fun _ _ => done trivial) le_rfl
theorem few_recode {name own cards work} (few : ∀ places : List ℕ, Few (own places) (places.length * 46) Any) {v : Iop.Verifier ℕ α} : ∀ {n i j k t roots}, Costs v n → (∀ e ∈ roots, Small 35 e.2.1) →
    Few (recode name own (v.dress (treed cards work) i j k) t roots) n Any := by
  induction v with
  | accept => exact fun _ _ => done trivial
  | reject => exact fun _ _ => failR
  | message _ _ ih => exact fun h small => Counted.step (few_read _) (fun _ _ => Counted.step (ih _ (h _) small) (fun _ _ => done trivial) le_rfl) (Nat.zero_le _)
  | oracle _ _ _ ih =>
    exact fun h small => Counted.step (few_read _) (fun _ _ => Counted.step (liftR (few_absorb _ _ _)) (fun _ _ =>
      Counted.step (ih h.2.2 (List.forall_mem_cons.2 ⟨small_rule h.1, small⟩)) (fun _ _ => done trivial) le_rfl) h.2.1) (Nat.zero_le _)
  | query names places _ ih =>
    intro n i j k t roots h small; have le := h.2.1
    unfold Iop.Verifier.dress recode; split
    · rename_i e; subst e; rw [List.length_singleton] at le
      exact Counted.step (few _) (fun _ _ => Counted.step (ih _ (h.2.2 _) small) (fun _ _ => done trivial) (by simp only [List.length_singleton]; omega)) (by omega)
    · refine Counted.step (few_spent (n := names.length * (places.length * 46)) (mono (few_mapM (c := places.length * 46) fun name _ => ?_) (fun _ _ => trivial) le_rfl)) (fun _ _ => Counted.step (liftR (few_flush t)) (fun _ _ => Counted.step (ih _ (h.2.2 _) small) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)
      split
      · rename_i shape root known
        obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 known
        exact few_opening (small (name, shape, root) (by simp)) _ _
      · exact failR
  | toss count next ih =>
    intro n i j k t roots h small
    have le := h.2.1
    have toss (t) : Few (recode name own (Rounds.draw ((List.range count).map .place) fun coins => (next coins).dress (treed cards work) i (j + 1) k) t roots) (n - 3) Any := by
      unfold recode
      refine Counted.step (liftR (few_flush t)) (fun t e => Counted.step (few_mapM (c := 1) fun _ _ => liftR (few_cell _ _)) (fun c _ =>
        Counted.step (liftR (few_absorb_flushed t e _ _)) (fun _ _ => few_le (ih c (h.2.2 c) small) ?_) ?_) ?_) ?_ <;>
        (try simp only [List.length_map, List.length_range]) <;> omega
    unfold Iop.Verifier.dress
    dsimp only
    split
    · exact few_le (toss t) (by omega)
    · unfold recode
      exact Counted.step (liftR (few_flush t)) (fun t e => Counted.step (few_read _) (fun _ _ => Counted.step (liftR (few_hash _))
        (fun _ _ => Counted.step (guardR _) (fun _ _ => Counted.step (liftR (few_absorb_flushed t e _ _)) (fun _ _ => Counted.step (toss _) (fun _ _ => done trivial) (by omega))
          (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
theorem light_of {P : Protocol W G V} {n} (h : P.Sized n) (a : Small 35 P.model.copy.2) (b : ∀ part ∈ P.safeguard, Small 35 part.copy.2) : Light P n :=
  let ⟨x, y, _, d, _, model, _, guard, _, le⟩ := h; ⟨x, y, d, model, a, fun part m => ⟨(guard part m).1, (guard part m).2.1, b part m⟩, by omega⟩
end Paths
namespace Guarded
variable {p : ℕ} [Big p] {S : Guarded p} (F : S.Formed) (front : ℕ) (frame : Bytes) (U : ServiceTypes) (proof : U.Package → ProofFiles)
include F
theorem Formed.positive : 0 < S.indexSizes.1 ∧ S.indexSizes.1 ≤ 2 ^ 35 ∧ 0 < S.indexSizes.2.1 ∧ 0 < S.indexSizes.2.2 := (Public.sizes_ok (p := p) (σ := 0) (ρ := 0) F.sizes).1
/-- **One run of the indexer serves all modes.** -/
theorem Formed.honest (h : Hash) (first mode : S.Mode) : (S.sealing front frame U proof).Honest h ((S.indexer frame first).evaluate h) mode := by
  obtain ⟨-, -, -, pos⟩ := F.positive
  let s := (drawString S.index.pieces).evaluate h
  have same : (S.at s).trueRows first = (S.at s).trueRows mode := F.rows_alike s ..
  simp only [indexer, evaluate_bind, evaluate_pure, (F.indexAt _ _ _).1, (F.indexAt _ _ _).2, trueWord, trueAnswers]
  erw [same]
  generalize e : (Paths.treeOf _ _).evaluate h = tree
  have a : tree.root.length = 32 := e ▸ TreeShape.length_root ..
  generalize u : (sampleOf frame tree.root).evaluate h = sample
  have b : sample.length = 32 := by rw [← u, sampleOf, evaluate_bind]; exact (congrArg _ (evaluate_hash ..)).trans (HashCore.Dig.length_bytes _)
  generalize w : writeLeaf [1, S.indexSizes.2.2 - 1] _ = answers
  have c : answers.length = 32 * S.indexSizes.2.2 := by rw [← w, writeLeaf_length]; simp [volume]; omega
  generalize v : (idOf frame (tree.root ++ sample ++ answers)).evaluate h = id
  have d : id.length = 32 := by rw [← v, idOf, evaluate_bind]; exact (congrArg _ (evaluate_hash ..)).trans (HashCore.Dig.length_bytes _)
  have tag : (id ++ sample).takeD 64 0 = id ++ sample := by rw [List.takeD_eq_take _ (by simp [b, d]), List.take_of_length_le (by simp [b, d])]
  have x : (tree.root ++ sample ++ answers).take 32 = tree.root := by simp [a]
  have y : ((tree.root ++ sample ++ answers).drop 32).take 32 = sample := by simp [a, b]
  have z : readLeaf [1, S.indexSizes.2.2 - 1] ((tree.root ++ sample ++ answers).drop 64) = (S.at s).trueAnswers mode (readLeaf [1] sample) := by
    rw [List.drop_left' (by simp [a, b]), ← w, readLeaf_writeLeaf]; exact clip_clip ..
  have t : ((id ++ sample).takeD 64 0).drop 32 = sample := by rw [tag, List.drop_left' d]
  have apart : given ≠ indexWord ∧ guardWord ≠ indexWord := by decide
  refine ⟨?_, ⟨fun o x y => ?_, fun _ _ _ => (F.calm ..).1, apart.1, by rintro _ ⟨⟩; exact apart.2⟩,
    ⟨⟨8 * S.indexSizes.2.2, by show 16 * _ = _; omega⟩, rfl, fun _ _ => column_length pos _ _⟩, x.trans (e ▸ TreeShape.build_root ..), e.symm⟩; swap
  · exact F.inlined_plain (points := fun tag : Tag => readLeaf [1] (tag.1.drop 32)) s (mode, ⟨_, List.takeD_length ..⟩) (z.trans (congrArg _ (congrArg _ t.symm))) (Iop.isSecond o) x.1 y.1
  simp only [sealing, unseals, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, x, y, u, v, tag, List.take_left' d, List.drop_left' d, and_self, if_true, true_and]
  rw [if_pos (by simp [a, b]; omega), Option.bind_some]; erw [y]
  exact if_pos ⟨List.drop_left' d, by simp [a, b, c]; omega, z.trans (F.indexAt ..).2.symm⟩
variable (yes : S.passes)
theorem Formed.few_indexer (first) : Few (S.indexer frame first) (S.index.pieces.length + 41 * 2 ^ 35 + 4) Any := by
  obtain ⟨-, le, -⟩ := F.positive
  refine Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => Counted.step (a := S.indexSizes.1 * 41) (build_few (one := indexShape S.indexSizes.1 S.indexSizes.2.2) ⟨Nat.clog_le_of_le_pow le, nofun⟩ rfl _) (fun _ _ => ?_) ?_) (by omega)
  · refine Counted.step (a := 2) (P := Any) (Counted.step (few_chain ..) (fun _ _ => few_cell _ _) (by omega)) (fun _ _ => Counted.step (a := 2) (P := Any) (Counted.step (few_hash _) (fun _ _ => few_hash _) (by omega)) (fun _ _ => done trivial) ?_) ?_ <;> omega
  · omega
omit F in
open Classical in
theorem few_unseals (m sealed) : Few (S.unseals frame m sealed) (S.index.pieces.length + 4) Any :=
  Counted.step (guardC _) (fun _ _ => Counted.step (a := 2) (P := Any) (liftC (Counted.step (few_hash _) (fun _ _ => few_hash _) (by omega))) (fun _ _ => Counted.step (a := 2) (P := Any) (liftC (Counted.step (few_chain ..) (fun _ _ => few_cell _ _) (by omega)))
    (fun _ _ => Counted.step (guardC _) (fun _ _ => Counted.step (liftC (few_mapM (c := 1) fun _ _ => few_hash _)) (fun _ _ => few_le (guardC _) (Nat.zero_le _)) (by omega)) (Nat.zero_le _)) (by omega)) (by omega)) (Nat.zero_le _)
include yes
theorem Formed.few_parts (m sealed) : let X := S.sealing front frame U proof; let P := (S.taggedModes front U proof).at m
    ∃ a n, a + n ≤ 2 * S.calls + 4 ∧ Light P n ∧ (∀ cs files links, Few (X.front cs (m, sealed, files, links)) a Any) ∧ Small 35 (X.key m sealed).shape ∧
      ∀ s o d d', ∃ v cards work, (X.key m sealed).rounds s o d d' = Iop.Verifier.dress (treed cards work) v 0 0 0 ∧ Costs v (2 ^ 47) := by
  intro X P
  obtain ⟨n, l, a, b, c⟩ := (S.tagged front).spun_sized U proof m yes
  have : S.index.pieces.length ≤ n := by obtain ⟨_, _, _, _, _, -, -, -, -, le⟩ := a; exact le_trans (by show _ ≤ 32 + S.index.pieces.length + _ + _ + _ + _ + _ + _; omega) le
  refine ⟨S.index.pieces.length + 4 + (n + 2 * l + 12), n, by change _ ≤ S.calls at c; omega, light_of a (small_salted (S.model.sizes (sides yes).1 true).1) (by rintro _ ⟨⟩; exact small_salted (S.safe.sizes (sides yes).2 true).1), fun _ _ _ => Counted.step (few_unseals ..) (fun _ _ => few_le (a.resolve b ..) (by omega)) (by omega),
    ⟨Nat.clog_le_of_le_pow F.positive.2.1, nofun⟩, fun _ _ _ _ => ?_⟩
  obtain ⟨v, e, k, -⟩ := (F.calm sealed _ _).2
  exact ⟨v, _, _, e, k⟩
theorem Formed.few_rewrite (cs π own) (few : ∀ places : List ℕ, Few (own places) (places.length * 46) Any) : Few ((S.sealing front frame U proof).rewrite cs π own) (2 * S.calls + 4 + 2 ^ 47) Any := by
  obtain ⟨a, n, le, light, x, small, y⟩ := F.few_parts front frame U proof yes π.1 π.2.1
  refine FewAlg.bind (x cs π.2.2.1 π.2.2.2) (fun o _ => ?_) (by omega)
  split; · trivial
  refine FewAlg.bind (P := Any) (a := n + 2 ^ 47) (FewAlg.bind (few_by light (c := 2 ^ 47) (fun s o d d' t roots k => ?_) ..) (fun _ _ => trivial) (by omega)) (fun _ _ => trivial) (by omega)
  obtain ⟨v, _, _, e, z⟩ := y s o d d'
  rw [e]; exact few_recode few z k
theorem Formed.few_paste (made cs mode files links) : Few ((S.sealing front frame U proof).paste made cs mode files links) (2 * S.calls + 4 + 2 ^ 47) Any :=
  F.few_rewrite front frame U proof yes _ _ _ fun _ => done trivial
end Guarded
end KL
