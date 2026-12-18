-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IopIndexedServes.lean: the compiler of KL/IopIndexed keeps completeness and zero knowledge of the direct family. After KL/PathsHonest. -/
import KL.IopIndexed
import KL.PathsHonest
import KL.PathsRecast
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open scoped ENNReal Classical
section
variable {Name α : Type} [DecidableEq Name] {name : Name} {layout : Iop.Layout}
theorem ReadsAlone.calm {n} (plain : ∀ k, layout.marked k = false) {v : Iop.Verifier Name α} : ∀ {c i j k}, ReadsAlone name n v c → Calm name n (v.dress layout i j k) c := by
  induction v with
  | accept | reject => exact fun _ => trivial
  | message _ _ ih => exact fun h m => ih m (h m)
  | oracle _ _ _ ih => exact fun h => ⟨h.1, ih h.2⟩
  | toss _ _ ih => intro c i j k h; simp only [Iop.Verifier.dress]; cases layout.cells j <;> split <;> exact fun x => ih x (h x)
  | query names _ _ ih => exact fun h => ⟨by have := h.1; split <;> simp_all, fun x => ih x (h.2 x)⟩
/-- So many hashes pay for the verifier's oracles, coins and queries. As Costs, for any names. -/
def Spends : Iop.Verifier Name α → ℕ → Prop
  | .accept _, _ | .reject, _ => True
  | .message _ next, n => ∀ m, Spends (next m) n
  | .oracle _ size next, n => size.symbols ≤ 2 ^ 35 ∧ 2 ≤ n ∧ Spends next (n - 2)
  | .toss count next, n => count + 5 ≤ n ∧ ∀ c, Spends (next c) (n - (count + 5))
  | .query names places next, n => names.length * (places.length * 46) + 1 ≤ n ∧ ∀ c, Spends (next c) (n - (names.length * (places.length * 46) + 1))
theorem Costs.spends {v : Iop.Verifier ℕ α} : ∀ {n}, Costs v n → Spends v n := by
  induction v with
  | accept | reject => exact fun _ => trivial
  | message _ _ ih => exact fun h m => ih m (h m)
  | oracle _ _ _ ih => exact fun h => ⟨h.1, h.2.1, ih h.2.2⟩
  | toss _ _ ih | query _ _ _ ih => exact fun h => ⟨h.2.1, fun c => ih c (h.2.2 c)⟩
theorem Spends.pasting {word tree} (plain : ∀ k, layout.marked k = false) (parts : ∀ i c, (layout.tree i).1 = .parts c → c ≤ 8) {v : Iop.Verifier Name α} : ∀ {n i j k t roots}, Spends v n → (∀ e ∈ roots, Small 35 e.2.1) →
    Few (recode name (pasting word tree) (v.dress layout i j k) t roots) n Any := by
  induction v with
  | accept => exact fun _ _ => done trivial
  | reject => exact fun _ _ => failR
  | message _ _ ih => exact fun h small => Counted.step (few_read _) (fun _ _ => Counted.step (ih _ (h _) small) (fun _ _ => done trivial) le_rfl) (Nat.zero_le _)
  | oracle _ _ _ ih =>
    exact fun h small => Counted.step (few_read _) (fun _ _ => Counted.step (liftR (few_absorb _ _ _)) (fun _ _ =>
      Counted.step (ih h.2.2 (List.forall_mem_cons.2 ⟨⟨Nat.clog_le_of_le_pow h.1, parts _⟩, small⟩)) (fun _ _ => done trivial) le_rfl) h.2.1) (Nat.zero_le _)
  | query names places _ ih =>
    intro n i j k t roots h small; have le := h.1
    unfold Iop.Verifier.dress recode; split
    · exact Counted.step (a := 0) (P := Any) (done trivial) (fun _ _ => Counted.step (ih _ (h.2 _) small) (fun _ _ => done trivial) (by omega)) (by omega)
    · refine Counted.step (few_spent (n := names.length * (places.length * 46)) (mono (few_mapM (c := places.length * 46) fun name _ => ?_) (fun _ _ => trivial) le_rfl)) (fun _ _ => Counted.step (a := 1) (P := (·.pending = [])) (by rw [plain]; exact liftR (few_flush t)) (fun _ _ => Counted.step (ih _ (h.2 _) small) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)
      split
      · rename_i shape root known
        obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 known
        exact few_opening (small (name, shape, root) (by simp)) _ _
      · exact failR
  | toss count next ih =>
    intro n i j k t roots h small; have le := h.1
    have toss (t) : Few (recode name (Paths.pasting word tree) ((layout.cells j).elim (.coins count fun coins => (next coins).dress layout i (j + 1) k) fun cell => .draw ((List.range count).map cell) fun coins => (next coins).dress layout i (j + 1) k) t roots) (n - 3) Any := by
      cases layout.cells j <;> rw [Option.elim] <;> unfold recode
      · exact Counted.step (liftR (few_flush t)) (fun t e => Counted.step (few_mapM (c := 1) fun _ _ => liftR (few_cell _ _)) (fun c _ => few_le (ih c (h.2 c) small) (by rw [List.length_range]; omega)) (by rw [List.length_range]; omega)) (by omega)
      refine Counted.step (liftR (few_flush t)) (fun t e => Counted.step (few_mapM (c := 1) fun _ _ => liftR (few_cell _ _)) (fun c _ =>
        Counted.step (liftR (few_absorb_flushed t e _ _)) (fun _ _ => few_le (ih c (h.2 c) small) ?_) ?_) ?_) ?_ <;> (try simp only [List.length_map, List.length_range]) <;> omega
    unfold Iop.Verifier.dress; dsimp only; split
    · exact few_le (toss t) (by omega)
    · unfold recode
      exact Counted.step (liftR (few_flush t)) (fun t e => Counted.step (few_read _) (fun _ _ => Counted.step (liftR (few_hash _))
        (fun _ _ => Counted.step (guardR _) (fun _ _ => Counted.step (liftR (few_absorb_flushed t e _ _)) (fun _ _ => Counted.step (toss _) (fun _ _ => done trivial) (by omega))
          (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
end
namespace IndexedIop.Layout
variable {Mode W G V : Type} {X : IndexedIop Mode W G V} (L : X.Layout) (U : ServiceTypes) (proof : U.Package → ProofFiles)
/-- No query is marked, and the index's tree has no salts. -/
structure Plain : Prop where
  unmarked : ∀ m options k, ((L.batch m).online options).marked k = false
  regular : ∀ mode, (L.shape mode).Regular
  bare : L.rule.1.saltLength = 0
/-- At each mode the run gives what the indexer makes at some mode with this frame. -/
def Makes (N : Indexing Mode Tag) : Prop := ∀ h mode, ∃ first, L.frame first = L.frame mode ∧ N.at (N.run.evaluate h) mode = (L.make first).evaluate h
/-- Bounds on trees and hashes: the index's, the keyed verifier's, and those of the direct family's one-time checks and links. -/
structure Counts (once links online : ℕ) : Prop where
  index : ∀ mode, Small 35 (L.shape mode) ∧ (X.size mode).symbols ≤ 2 ^ 35 ∧ L.rule.2 = false
  parts : ∀ m options i c, (((L.batch m).online options).tree i).1 = .parts c → c ≤ 8
  keyed : ∀ m answers string options data data', Spends (X.keyed m answers string options data data') online
  light : ∀ m, Light ((L.modes U proof).at m) once
  resolves : ∀ m cs files given, Few (((L.modes U proof).at m).resolve ((L.modes U proof).linked m).links cs files given) links Any
variable {L U proof}
/-- **The indexer's seal is taken, and its key fits its word**, at each mode with this frame. -/
theorem honest (inlines : X.Inlines) (one : L.OneIndex) (plain : L.Plain) (h : Hash) {first mode : Mode} (same : L.frame first = L.frame mode) : (L.sealing U proof).Honest h ((L.make first).evaluate h) mode := by
  obtain ⟨size, word⟩ := one _ _ same
  simp only [make, evaluate_bind, evaluate_pure, same, word, show L.shape first = L.shape mode by rw [shape, size]; rfl]
  generalize s' : (drawString L.randomString).evaluate h = s
  generalize e : (Paths.treeOf _ _).evaluate h = tree
  have a : tree.root.length = 32 := e ▸ TreeShape.length_root ..
  generalize u : (sampleOf (L.frame mode) tree.root).evaluate h = point
  have b : point.length = 32 := by rw [← u, sampleOf, evaluate_bind]; exact (congrArg _ (evaluate_hash ..)).trans (HashCore.Dig.length_bytes _)
  have true' := inlines.answered s mode point
  generalize X.answers s mode point = answers at true' ⊢
  generalize v : (idOf (L.frame mode) (tree.root ++ point ++ answers)).evaluate h = id
  have d : id.length = 32 := by rw [← v, idOf, evaluate_bind]; exact (congrArg _ (evaluate_hash ..)).trans (HashCore.Dig.length_bytes _)
  have tag : (id ++ point).takeD 64 0 = id ++ point := by rw [List.takeD_eq_take _ (by simp [b, d]), List.take_of_length_le (by simp [b, d])]
  have x : (tree.root ++ point ++ answers).take 32 = tree.root := by simp [a]
  have y : ((tree.root ++ point ++ answers).drop 32).take 32 = point := by simp [a, b]
  have z : (tree.root ++ point ++ answers).drop 64 = answers := List.drop_left' (by simp [a, b])
  have t : sample ⟨(id ++ point).takeD 64 0, List.takeD_length ..⟩ = point := (congrArg (List.drop 32) tag).trans (List.drop_left' d)
  refine ⟨?_, ⟨fun o p q => ?_, fun _ _ _ => (inlines.reads ..).calm (plain.unmarked _ _), inlines.apart.1, by rintro _ ⟨⟩; exact inlines.apart.2⟩,
    ⟨plain.regular mode, plain.bare, fun _ _ => inlines.sized ..⟩, x.trans (e ▸ TreeShape.build_root ..), e.symm⟩
  · simp only [sealing, take, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, x, y, z, u, v, t, s', tag, List.take_left' d, true', and_self, if_true]
    rw [if_pos (by simp [a, b]; omega), Option.bind_some]; exact if_pos ⟨List.drop_left' d, trivial⟩
  · refine (inline_dress X.name _ (plain.unmarked _ o) _ 0 0 0 0).trans (congrArg (Iop.Verifier.dress _ · 0 0 0) ?_)
    erw [s']; exact inlines.same (mode, _) _ s o p q (by rw [z, t]; exact true')
variable {once links online : ℕ} (plain : L.Plain) (counts : L.Counts U proof once links online)
include plain counts in
/-- **Indexer and pasting ask few hashes.** -/
theorem asks : (∀ mode, Few (L.make mode) (L.randomString.length + 41 * 2 ^ 35 + 4) Any) ∧ ∀ made cs mode files given, Few ((L.sealing U proof).paste made cs mode files given) (L.randomString.length + 4 + links + once + online) Any := by
  refine ⟨fun mode => ?_, fun made cs mode files given => FewAlg.bind (P := fun o => ∀ u ∈ o, Any u) (a := L.randomString.length + 4 + links) (Counted.step (m := Check) (a := L.randomString.length + 4) (P := Any) ?_ (fun _ _ => few_le (counts.resolves ..) (by omega)) (by omega)) (fun o _ => ?_) (by omega)⟩
  · obtain ⟨small, le, twos⟩ := counts.index mode
    refine Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => Counted.step (a := (X.size mode).symbols * 41) (build_few small twos _) (fun _ _ => ?_) (by omega)) (by omega)
    refine Counted.step (a := 2) (P := Any) (Counted.step (few_chain ..) (fun _ _ => few_cell _ _) (by omega)) (fun _ _ => Counted.step (a := 2) (P := Any) (Counted.step (few_hash _) (fun _ _ => few_hash _) (by omega)) (fun _ _ => done trivial) ?_) ?_ <;> omega
  · exact Counted.step (guardC _) (fun _ _ => Counted.step (a := 2) (P := Any) (liftC (Counted.step (few_hash _) (fun _ _ => few_hash _) (by omega))) (fun _ _ => Counted.step (a := 2) (P := Any) (liftC (Counted.step (few_chain ..) (fun _ _ => few_cell _ _) (by omega)))
      (fun _ _ => Counted.step (guardC _) (fun _ _ => Counted.step (liftC (few_mapM (c := 1) fun _ _ => few_hash _)) (fun _ _ => few_le (guardC _) (Nat.zero_le _)) (by omega)) (Nat.zero_le _)) (by omega)) (by omega)) (Nat.zero_le _)
  · split; · trivial
    exact FewAlg.bind (P := Any) (a := once + online) (FewAlg.bind (few_by (counts.light _) (c := online) (fun s o d d' t roots k => (counts.keyed ..).pasting (plain.unmarked _ o) (counts.parts _ o) k) ..) (fun _ _ => trivial) (by omega)) (fun _ _ => trivial) (by omega)
variable {N : Indexing Mode Tag} {R : Type}
section
variable {T : ServiceTypes} {Z : Type} {Tape : T.Mode → Type} {X : IndexedIop Mode T.Weights G V} {L : X.Layout} {proof : U.Package → ProofFiles} {protocol : T.Mode → Protocol T.Weights G V} {named : T.Mode ≃ Mode × Tag}
  {direct : Compiler.Honest protocol Z Tape R} {later : LinkStrategies protocol Z Tape} {x : Z} {right' relation right slots} {a : Mode → List ClientRequest → Prop} {a' t q n} {Good : Hash → Prop} {Opens : Hash → Commitment → Commitment → Prop}
/-- **Completeness.** If the direct family's service serves all in every run, so does the service that seals the indexes and adds their openings: with links, and on one copy. -/
theorem completeness (inlines : X.Inlines) (one : L.OneIndex) (plain : L.Plain) (makes : L.Makes N) (same : ∀ m, (⟨protocol m, later.links m⟩ : LinkedProtocol _ _ _) = (L.modes U proof).linked (named m))
    (words : ∀ m, direct.relation x m = relation (named m).1 ∧ right' m = right (named m).1 ∧ (protocol m).slots = slots (named m).1) (keeps : ∀ m tag l, a m l → a' (named.symm (m, tag)) l) : let S := L.sealing U proof
    (∀ s budget, (HoldsInEveryRun s (Limits.withLinks ⟨a', t, q, n⟩) fun h u => Good h → ServesLinked direct later x right' h budget (Opens h) u) →
      HoldsInEveryRun (s.recast ((S.recast N named R).withLinks _)) (Limits.withLinks ⟨a, t, q, n⟩) fun h v => Good h → S.Serves relation right slots h budget (Opens h) v) ∧
    ∀ s : Service (proofsOnly T.Mode (List ProofFiles) R), (HoldsInEveryRun s ⟨a', t, q, n⟩ fun h u => Good h → ∃ first ∈ u.published.head?, Opens h u.commitment first.safeguardCommitment ∧ ∀ i y, u.batches[i]? = some y →
        OnFiles u.published y.2.1.1 ∧ ∃ bitCheck, KL.Passes direct later x right' h u.commitment first y bitCheck ∧ ∀ part, (i, (), part) ∈ u.parts → part = some bitCheck) →
      HoldsInEveryRun (s.recast (S.recast N named R)) ⟨a, t, q, n⟩ fun h v => Good h → S.ServesAlone relation right slots h (Opens h) v :=
  have good h mode : (L.sealing U proof).Honest h (N.at (N.run.evaluate h) mode) mode := let ⟨_, e, k⟩ := makes h mode; k ▸ honest inlines one plain h e
  ⟨fun _ _ => Sealing.holdsLinked same words good keeps, fun _ => Sealing.holdsAlone same words good keeps⟩
end
include plain counts in
/-- **Zero knowledge.** If the direct family's service hides, so does that service, where the leak doesn't read the tag. The hashes of indexer and pasting count as the adversary's. -/
theorem zeroKnowledge {M A B : Type} {named : M ≃ Mode × Tag} {start} (few : FewAlg N.run start Any) {a : Mode → List ClientRequest → Prop} {a' t q n ε} {leak : VerifiableInference.Batch M → PMF (A × B)} {told}
    (keeps : ∀ m tag l, a m l → a' (named.symm (m, tag)) l) (blind : ∀ m tag l, leak ⟨named.symm (m, tag), l⟩ = told ⟨m, l⟩) :
    let adds := (L.sealing U proof).recast N named R; let more := q + t * (L.randomString.length + 4 + links + once + online) + start
    (∀ s sim, ZeroKnowledgeBy sim s (leakWithLinks leak) (Limits.withLinks ⟨a', t, more, n⟩) ε → ZeroKnowledgeBy ((adds.withLinks (List ProofFiles)).simulator sim) (s.recast (adds.withLinks _)) (leakWithLinks told) (Limits.withLinks ⟨a, t, q, n⟩) ε) ∧
    ∀ s sim, ZeroKnowledgeBy sim s leak ⟨a', t, more, n⟩ ε → ZeroKnowledgeBy (adds.simulator sim) (s.recast adds) told ⟨a, t, q, n⟩ ε :=
  have k := Sealing.asks (X := L.sealing U proof) (N := N) (named := named) (R := R) few.queryBound fun _ _ _ _ _ => FewAlg.queryBound ((asks plain counts).2 ..)
  ⟨fun _ _ => Sealing.hidesLinked k keeps blind, fun _ _ => Recast.hides (limits := ⟨a', t, q, n⟩) (fun _ _ _ y => keeps _ _ _ y) (fun _ _ => blind ..) k⟩
include plain counts in
/-- **Zero knowledge on one copy, from hiding of the direct oracle proof** in the library's definitions. -/
theorem zeroKnowledge_ofIop {Z : Type} {Tape : Mode × Tag → Type} {provers : Iop.Honest (T := L.kinds U proof) (X.direct.at (T := L.kinds U proof)) Z Tape R} {draws : provers.Draws} {trees leaves sizes start} {bounds : HidingBounds} {leak told}
    {a : Mode → List ClientRequest → Prop} (few : FewAlg N.run start Any) : let layouts := L.toFamilyLayout.at (T := L.kinds U proof) X.direct; let laid := provers.laidOut layouts draws trees leaves; let adds := (L.sealing U proof).recast N (.refl _) R
    provers.Hides leak (a ·.1) bounds.opens bounds.serves bounds.spare bounds.abort → provers.LeavesUnguessable layouts (a ·.1) bounds.guess → provers.Apart layouts →
    (provers.dress layouts draws).Small (a ·.1) sizes → (provers.dress layouts draws).Within trees leaves →
    ∀ x, provers.Valid x → (∀ m tag l, leak x ⟨(m, tag), l⟩ = told ⟨m, l⟩) → ∀ t q n, ZeroKnowledgeBy (adds.simulator laid.simulator) ((laid.service x).recast adds) told ⟨a, t, q, n⟩
      (hidingError bounds sizes ((L.modes U proof).at provers.first).model.copies t (q + t * (L.randomString.length + 4 + links + once + online) + start)) := by
  intro layouts laid adds hides unguessable apart small within x valid blind t q n
  obtain ⟨⟨k, -⟩, form⟩ := Iop.Proof.laidOutHidesAndForm hides unguessable apart small within
  exact (zeroKnowledge plain counts (named := .refl _) few (a' := (a ·.1)) (fun _ _ _ => id) blind).2 _ _ (Final.compilerHides laid ⟨_, t, _, n⟩ k form (.inr rfl) x valid)
end IndexedIop.Layout
end KL
