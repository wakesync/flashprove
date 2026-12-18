-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysLinkLend.lean: the links of kits with one model side; they pass every kit's check. After KL/KeysLend. -/
import KL.KeysLinkServe
import KL.KeysLend
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 KL.Final
section
variable {p : ℕ} [Big p]
theorem relaid_eq {A B} {u : Iop.Scheme ℕ A} {v : Iop.Scheme ℕ B} {q : u.Prover} {q' : v.Prover} {a a' L L' s s'} (σ own) (laid : L = L')
    (k : (u.word, u.copy, u.copies, u.answerLength, u.indexLength) = (v.word, v.copy, v.copies, v.answerLength, v.indexLength) ∧ u.encode s q.secret q.randomness = v.encode s' q'.secret q'.randomness ∧
      u.answer s q.secret q.randomness = v.answer s' q'.secret q'.randomness ∧ a.copy s = a'.copy s' ∧ a.attempt s = a'.attempt s') : relaid u L q a s σ own = relaid v L' q' a' s' σ own := by
  subst laid; simp only [Prod.mk.injEq] at k
  unfold relaid Committed.release Committed.sealLeaf Committed.sealShape Committed.point Committed.commitment Committed.fileHashes Committed.Prover.via Committed.via Iop.LinkProver.laidOut Committed.Prover.salted Iop.Scheme.Prover.dress Iop.Scheme.dress
  simp only [k, Option.elim_some]
abbrev Stack.Link.prover {D : Stack p} (L : D.Link) (x : D.Root) (t : D.Drawn) : Iop.LinkProver ℕ := ⟨fun _ _ => D.word x t, fun _ => L.stack.A.attemptOnce L.stack.H L.W false (D.root x) t⟩
theorem Stack.Link.relaid {D : Stack p} (L : D.Link) (laid : D.layout.proof true = L.stack.layout.proof false) (x d f σ own) :
    relaid (D.A.renamed D.name) D.layout (D.bare x d) (L.prover x (renew d f)) [] σ own = L.renewal.store.release x ((d, f), mergeSalts σ own) := by
  have e : ((L.prover x (renew d f)).laidOut D.store.part.copy.2 D.layout own).attempts [] = ((L.renewal.store.committer x (d, f)).salted (mergeSalts σ own)).attempts [] := by
    unfold Iop.LinkProver.laidOut; rw [laid]; funext _ _ c; cases c <;> rfl
  unfold KL.relaid Keys.Store.release Committed.release
  erw [← e]; rfl
theorem System.SameOnce.words {A B : System p} (k : A.SameOnce B) : @System.wordOf _ _ A = @System.wordOf _ _ B := by
  obtain ⟨⟨⟩, ⟨⟩, rfl⟩ := A; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := B; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := k; rfl
theorem System.SameOnce.atLink {A B : System p} (k : A.SameOnce B) : A.atLink.SameOnce B.atLink := by
  have d := k.draws true
  obtain ⟨⟨⟩, ⟨⟩, rfl⟩ := A; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := B; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := k
  exact ⟨rfl, rfl, rfl, rfl, fun l s => by cases l <;> exact d s⟩
theorem Guarded.model_atLink (S : Guarded p) : S.atLink.model = S.model.atLink := by
  unfold Guarded.model System.atLink; congr 1; exact S.toPair.side_atLink false
namespace Troupe
variable {I : Type} (C : Troupe p I) (L : PairLinks)
def modelLink {Root : Type} (root : Root → C.S.model.Weights) (blank : Root) : (C.modelStack root blank).Link := ⟨(Spun.atLink C.S).model.toPrograms, (Spun.atLink C.S).plansOf (C.S.after C.H L) false, (C.W.atLink C.S).model⟩
def guardLink (blank : C.S.Bare) : (C.guardStack blank).Link := ⟨((Spun.atLink C.S).at []).safe.toPrograms, (Spun.atLink C.S).plansOf (C.S.after C.H L) true, (C.W.atLink C.S).safe []⟩
theorem link_laid {Root} (root : Root → _) (blank blank') : (C.modelStack root blank).layout.proof true = (C.modelLink L root blank).stack.layout.proof false ∧ (C.guardStack blank').layout.proof true = (C.guardLink L blank').stack.layout.proof false :=
  ⟨funext fun s => by
    show C.S.model.layoutOf false _ = (Spun.atLink C.S).model.layoutOf false _
    unfold System.layoutOf; erw [C.S.side_layout false s]; rfl, funext fun s => by
    show C.S.safe.layoutOf false _ = (Spun.atLink C.S).safe.layoutOf false _
    unfold System.layoutOf; erw [C.S.side_layout true s]; rfl⟩
variable {C L} {K : I → PairLinks} {w b n : ℕ} {g ε : ℝ≥0∞}
theorem Steady.lightLinks (r : (C.atLink L K).Steady w b n g ε) (second j) : (C.S.model.schemeLayout.proof true second).work j ≤ 32 ∧ (C.S.guardLayout.proof true second).work j ≤ 32 := by
  obtain ⟨_, _, begun, -⟩ := r.one.base.2; have light : ∀ second, (Spun.atLink C.S).toils second 32 := begun.light
  have a := ((Spun.atLink C.S).model.low' false _ j).2 _ ((of_decide_eq_true (light second)).1 false)
  have b := ((Spun.atLink C.S).safe.low' false _ j).2 _ ((of_decide_eq_true (light second)).1 true)
  erw [C.S.side_layout false] at a; erw [C.S.side_layout true] at b; exact ⟨a, b⟩
end Troupe
end
namespace Troupe
variable {I J : Type} {C : Troupe p128 I} {B : Troupe p128 J} {w b n : ℕ} {g ε : ℝ≥0∞} (r : C.Steady w b n g ε) (r' : B.Steady w b n g ε) {L L' K K'} (l : (C.atLink L K).Steady w b n g ε) (l' : (B.atLink L' K').Steady w b n g ε) (same : C.S.model.SameOnce B.S.model)
  {Root : Type} {root : Root → B.S.model.Weights} {blank : Root} {blank' : C.S.Bare} {x : Root} {y : C.Secrets} (one : y.1.1 = (root x).1) (deaf : ∀ s, (C.W.load s y).2.1 = (C.W.load [] (C.W.model.blank, y.2)).2.1)
  (d f : B.S.model.Drawn (B.S.plansOf B.H false)) (e f' : C.S.safe.Drawn (C.S.plansOf C.H true))
include r r' l l' same one deaf
set_option maxHeartbeats 1000000 in
theorem Steady.lent_links (unfed : ∀ i ∈ C.S.guard.once.book.base, C.S.index.made.lookup i = none) : let S : Spun p128 := C.S; let M := B.modelStack root blank; let G := C.guardStack blank'
    ∃ c a a', S.Hands C.H C.W c y (moved d, e) ∧ (∀ s, S.indexScheme.Accepts s (c.safeguard _ rfl) 1 fun _ _ => True) ∧ S.Relinks C.H C.W c a a' y (moved (renew d f), renew e f') ∧ ∀ s σ,
      (S.stack C.H c false s σ = M.store.release x (d, σ) ∧ S.stack C.H c true s σ = G.store.release y.2 (e, σ)) ∧ ∀ own,
      relaid S.model.scheme S.model.schemeLayout c.model a s σ own = (B.modelLink L' root blank).renewal.store.release x ((d, f), mergeSalts σ own) ∧
      relaid S.indexScheme S.guardLayout (c.safeguard _ rfl) a' s σ own = (C.guardLink L blank').renewal.store.release y.2 ((e, f'), mergeSalts σ own) := by
  intro S M G
  have k0 := r'.1 [] (root x, B.W.blank); have k1 := r.1 [] y; have yes := Guarded.sides k1.base.1.passes; have yes0 := (Guarded.sides k0.base.1.passes).1
  have j0 := l'.1 [] (root x, B.W.blank); have j1 := l.1 [] y; have yes' := Guarded.sides j1.base.1.passes
  have node := System.lent (A := C.S.model) (B := B.S.model) (H := B.S.plansOf B.H false) (W := B.W.model) same yes.1 yes0 k0.sides.1 ⟨k0.base.1.settled.1.1, nofun⟩ k0.once.1 KL.given one d
  have same' : (Spun.atLink C.S).model.SameOnce (Spun.atLink B.S).model := by erw [Guarded.model_atLink, Guarded.model_atLink]; exact same.atLink
  have node' := (System.lent (A := (Spun.atLink C.S).model) (B := (Spun.atLink B.S).model) (H := (Spun.atLink B.S).plansOf (B.S.after B.H L') false) (W := (B.W.atLink B.S).model) same' yes'.1 (Guarded.sides j0.base.1.passes).1 j0.sides.1
    ⟨j0.base.1.settled.1.1, nofun⟩ j0.once.1 KL.given (w := root x) (w' := y.1) one (renew d f)).1
  let q₁ := M.bare x d; let q : C.S.model.scheme.Prover := ⟨y.1, q₁.randomness, q₁.copy, q₁.attempt⟩
  let q₀ := G.bare y.2 e; let q' : C.S.indexScheme.Prover := ⟨y.2, (q₀.randomness, (C.W.index · y)), q₀.copy, q₀.attempt⟩
  have fed (s i) (m : i ∈ C.S.guard.once.book.base) : C.S.feed s C.S.guardData i = C.S.feed [] C.S.guardData i := by simp only [Guarded.feed, make, unfed i m]; rfl
  have first s next := System.lent_data (B := (C.S.at []).safe) (H := C.S.plansOf C.H true) (W := C.W.safe []) yes.2 k1.sides.2 k1.base.1.settled.2 k1.once.2 guardWord (data := C.S.feed s C.S.guardData) (F := (C.S.at s).Shaped)
      (fed s) (w' := (C.W.load s y).2) (deaf s) e s next
  have later s next := System.lent_data (B := ((Spun.atLink C.S).at []).safe) (H := (Spun.atLink C.S).plansOf (C.S.after C.H L) true) (W := (C.W.atLink C.S).safe []) yes'.2 j1.sides.2 j1.base.1.settled.2 j1.once.2 guardWord (data := C.S.feed s C.S.guardData) (F := (C.S.at s).Shaped)
      (fed s) (w := G.root y.2) (w' := (C.W.load s y).2) (deaf s) (renew e f') s next
  have start (g) : (C.S.toPair.atLink.side g).start false = (C.S.toPair.side g).start false := (congrArg (·.start false) (C.S.toPair.side_atLink g)).trans (Programs.atLink_start _ _)
  have e₁ : (Spun.atLink C.S).model.proofOnce = C.S.model.proofOnce := by funext t a b; unfold System.proofOnce; erw [start false]; rfl
  have e₂ (s) : ((Spun.atLink C.S).at s).safe.proofOnce = (C.S.at s).safe.proofOnce := by funext t a b; unfold System.proofOnce; erw [start true]; rfl
  have held (s) : C.S.indexScheme.encode s y.2 q'.randomness = ((C.S.at []).safe.renamed guardWord).encode [] q₀.secret q₀.randomness ∧ C.S.indexScheme.answer s y.2 q'.randomness = ((C.S.at []).safe.renamed guardWord).answer [] q₀.secret q₀.randomness :=
    ⟨congrArg (fun z => column C.S.safe.rows (C.S.safe.wordOf q₀.randomness z false)) (deaf s), congrArg (fun z point => writeLeaf [1, C.S.safe.rows - 1] (answersF C.S.safe.code C.S.safe.rows (samplePoints p128 point) (C.S.safe.rowsOf q₀.randomness z))) (deaf s)⟩
  refine ⟨⟨q, fun _ h => Option.some.inj h ▸ q'⟩, (B.modelLink L' root blank).prover x (renew d f), (C.guardLink L blank').prover y.2 (renew e f'), hands_of (S := C.S) (r.lent_tail same d) rfl node.1 first,
    fun s => have ⟨a, b, c⟩ := first s (fun _ _ => True) fun _ _ => trivial; ⟨a, b, c⟩, fun s next h => ?_, fun s σ => ⟨⟨node.2 _ _ _ s [] σ, Final.Proof.release_eq (q := q') (q' := q₀) σ rfl ⟨rfl, (held s).1, (held s).2, rfl, rfl⟩⟩, fun own => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨u, v, t⟩ := node' s (fun a u => (S.indexScheme.via true).Accepts s (q'.via (some ((C.guardLink L blank').prover y.2 (renew e f')))) 1 (next a u)) fun i ci => by
      obtain ⟨u, v, t⟩ := later s (next [_] (i, [])) fun j cj => h [_] [_] i j (congrArg (fun τ => [(KL.given, _, column _ (C.S.model.wordOf τ _)), _]) (r.lent_tail same (renew d f))) ⟨Eq.mpr (congrArg (C.S.model.CpIndex _ · i) (r.lent_tail same (renew d f))) ci, cj⟩
      refine ⟨u, v, fun point c z => ?_⟩
      have := t point c z
      erw [G.tail_renew e f'] at this
      refine ⟨this.1, ?_⟩
      replace this := this.2
      change Iop.Verifier.Accepts _ _ (((Spun.atLink C.S).at s).safe.proofOnce _ _ _) _ _ at this
      rw [e₂] at this; exact this
    refine ⟨u, v, fun point c z => ?_⟩
    have := t point c z
    erw [M.tail_renew d f] at this
    refine ⟨this.1, ?_⟩
    replace this := this.2
    change Iop.Verifier.Accepts _ _ ((Spun.atLink C.S).model.proofOnce _ _ _) _ _ at this
    rw [e₁] at this; exact this
  · refine .trans ?_ ((B.modelLink L' root blank).relaid (B.link_laid L' root blank B.W.blank).1 x d f σ own)
    obtain ⟨⟨c, rows, -⟩, -⟩ := same.word; have sizes := same.sizes; simp only [Prod.mk.injEq] at sizes
    refine relaid_eq (q := q) (q' := q₁) σ own (same.eq yes.1 yes0).2.1 ⟨?_, ?_, ?_, rfl, rfl⟩
    · show ((KL.given, (⟨C.S.model.code.n, 16 * C.S.model.rows⟩ : Iop.Size)), (KL.given, (⟨(C.S.model.codeAt true).n, 16 * C.S.model.rows⟩ : Iop.Size)), 1, 32 * C.S.model.rows, 32 + 32 * C.S.model.rows) = _
      rw [c, rows, sizes.1]; rfl
    · show column C.S.model.rows (C.S.model.wordOf _ y.1.1 false) = _
      rw [rows, same.words, one]; rfl
    · show (fun point => writeLeaf [1, C.S.model.rows - 1] (answersF C.S.model.code C.S.model.rows (samplePoints p128 point) (C.S.model.rowsOf _ y.1.1))) = _
      unfold System.rowsOf; rw [rows, sizes.1, sizes.2.2.2.1, one]; rfl
  · exact (relaid_eq (q := q') (q' := q₀) σ own rfl ⟨rfl, (held s).1, (held s).2, rfl, rfl⟩).trans ((C.guardLink L blank').relaid (C.link_laid L id C.W.model.blank blank').2 y.2 e f' σ own)
end Troupe
section
variable {last : ℕ} {I : Fin (last + 1) → Type} {C : ∀ k, Troupe p128 (I k)} {Root : Type} {root : ∀ k, Root → (C k).S.model.Weights} {blank : Root} {blanks : ∀ k, (C k).S.Bare} {trees w b n : ℕ} {g ε : ℝ≥0∞}
def Band.linksOf (L : Fin (last + 1) → PairLinks) : (Band.of C root blank blanks trees).Links := ⟨(C 0).modelLink (L 0) (root 0) blank, fun k => (C k).guardLink (L k) (blanks k)⟩
theorem Band.linksOf_lend {L} {K : ∀ k, I k → PairLinks} (r : ∀ k, (C k).Steady w b n g ε) (l : ∀ k, ((C k).atLink (L k) (K k)).Steady w b n g ε) (same : ∀ k, (C k).S.model.SameOnce (C 0).S.model) (one : ∀ k x, (root k x).1 = (root 0 x).1)
    (deaf : ∀ k s x, ((C k).W.load s x).2.1 = ((C k).W.load [] ((C k).W.model.blank, x.2)).2.1) (unfed : ∀ k, ∀ i ∈ (C k).S.guard.once.book.base, (C k).S.index.made.lookup i = none) :
    (Band.linksOf (C := C) (root := root) (blank := blank) (blanks := blanks) (trees := trees) L).Lend :=
  ⟨fun k => (l k).lightLinks, fun k x d f => (r k).lent_links (r 0) (l k) (l 0) (same k) (y := (root k x.1, x.2)) (one k x.1) (deaf k · _) d.1 f.1 d.2 f.2 (unfed k)⟩
theorem Band.linksOf_firm {L once} {K : ∀ k, I k → PairLinks} (l : ∀ k, ((C k).atLink (L k) (K k)).Steady w b n g ε) (cheap : ∀ k, (Spun.atLink (C k).S).toPair.sizes.start ≤ once) :
    (Band.linksOf (C := C) (root := root) (blank := blank) (blanks := blanks) (trees := trees) L).Firm w once ε :=
  ⟨((l 0).firm (cheap 0) (root 0) blank (blanks 0)).1, fun k => ((l k).firm (cheap k) (root k) blank (blanks k)).2⟩
end
end KL
