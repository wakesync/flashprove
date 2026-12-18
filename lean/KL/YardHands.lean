-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardHands.lean: first proofs and links of two foreign stacks pass a troupe's checks. After KL/KeysLinkLend. -/
import KL.YardLend
import KL.YardBand
import KL.YardDuo
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 KL.Final
theorem System.refed {p} [Big p] {B : System p} (b : B.accepts) (name) {data F} (same : ∀ i ∈ B.once.book.base, data i = B.onceData i) {w : B.Weights} {w' : System.Weights { B with onceData := data, Format := F }} (e : w'.1 = w.1) {s next t c a}
    (h : (B.renamed name).Accepts s ⟨w, t, c, a⟩ 1 next) : (System.renamed { B with onceData := data, Format := F } name).Accepts s ⟨w', t, c, a⟩ 1 next := by
  obtain ⟨w, _⟩ := w; obtain ⟨w', _⟩ := w'; cases e; obtain ⟨u, v, k⟩ := h
  refine ⟨u, v, fun point second l => ⟨(k point second l).1, ?_⟩⟩
  have := (k point second l).2
  change Iop.Verifier.Accepts _ _ (B.proofOnce (B.tie false second) _ _) _ _ at this
  rw [← System.proofOnce_data (F := F) (System.runs b) same false second] at this
  exact this
theorem System.lent_fed {p} [Big p] {A B : System p} (same : A.SameOnce B) (a : A.accepts) (b : B.accepts) {H W} (plans : H.accepts B.toPrograms) (one : B.OneSetting) (total : B.Total H W) (name) {data F} (fed : ∀ i ∈ A.once.book.base, data i = A.onceData i)
    {w : B.Weights} {w₀ : A.Weights} {w' : System.Weights { A with onceData := data, Format := F }} (e₀ : w₀.1 = w.1) (e : w'.1 = w.1) (d s next) : let A' : System p := { A with onceData := data, Format := F }; let τ := B.tailOf H d
    (∀ index, A'.CpIndex w' (τ 1) index → next [(name, ⟨(A'.codeAt true).n, 16 * A'.rows⟩, column A'.rows (A'.wordOf (τ 1) w'.1))] (index, [])) →
      (A'.renamed name).Accepts s ⟨w', τ 0, fun _ _ => column B.rows (B.wordOf (τ 1) w.1), fun _ => B.attemptOnce H W false w d⟩ 1 next := by
  intro A' τ h
  obtain ⟨w₀, u⟩ := w₀; obtain ⟨w', v⟩ := w'; obtain rfl : w' = w₀ := e.trans e₀.symm
  exact System.refed (B := A) a name (data := data) (F := F) fed (w := ⟨w', u⟩) (w' := ⟨w', v⟩) rfl ((System.lent same a b plans one total name (w := w) (w' := ⟨w', u⟩) e₀ d).1 s next fun i ⟨x, k⟩ => h i ⟨x, k⟩)
theorem Guarded.safe_atLink {p} [Big p] (S : Guarded p) : S.atLink.safe = S.safe.atLink := by
  unfold Guarded.safe System.atLink; congr 1; exact S.toPair.side_atLink true
namespace Troupe
variable {I J J' : Type} {C : Troupe p128 I} {B : Troupe p128 J} {G : Troupe p128 J'} {w b n : ℕ} {g ε : ℝ≥0∞} (r : C.Steady w b n g ε) (r' : B.Steady w b n g ε) (r'' : G.Steady w b n g ε) {L L' L'' K K' K''}
  (l : (C.atLink L K).Steady w b n g ε) (l' : (B.atLink L' K').Steady w b n g ε) (l'' : (G.atLink L'' K'').Steady w b n g ε) (same : C.S.model.SameOnce B.S.model) (same₀ : C.S.safe.SameOnce G.S.safe)
  {Root Safe : Type} {root : Root → B.S.model.Weights} {blank : Root} {kept : Safe → G.S.Bare} {blank' z : Safe} {x : Root} {y : C.Secrets} (one : y.1.1 = (root x).1) (deaf : ∀ s, (C.W.load s y).2.1 = (G.W.load [] (G.W.model.blank, kept z)).2.1)
  (d f : B.S.model.Drawn (B.S.plansOf B.H false)) (e f' : G.S.safe.Drawn (G.S.plansOf G.H true))
include r r' r'' l l' l'' same same₀ one deaf
set_option maxHeartbeats 400000 in
theorem Steady.lent_both (unfed : ∀ i ∈ C.S.guard.once.book.base, C.S.index.made.lookup i = none) (unfed' : ∀ i ∈ G.S.guard.once.book.base, G.S.index.made.lookup i = none) : let S : Spun p128 := C.S; let M := B.modelStack root blank; let A := G.wardStack kept blank'
    let far (t : G.S.safe.Drawn (G.S.plansOf G.H true)) : C.S.safe.Drawn (C.S.plansOf C.H true) := Tied.retape [G.S.safe.tail - 1, G.S.safe.rows - 1] t
    ∃ c a a', (c.model.secret = y.1 ∧ (c.safeguard _ rfl).secret = y.2) ∧ S.Hands C.H C.W c y (moved d, far e) ∧ (∀ s, S.indexScheme.Accepts s (c.safeguard _ rfl) 1 fun _ _ => True) ∧ S.Relinks C.H C.W c a a' y (moved (renew d f), far (renew e f')) ∧ ∀ s σ,
      (S.stack C.H c false s σ = M.store.release x (d, σ) ∧ S.stack C.H c true s σ = A.store.release z (e, σ)) ∧ ∀ own,
      relaid S.model.scheme S.model.schemeLayout c.model a s σ own = (B.modelLink L' root blank).renewal.store.release x ((d, f), mergeSalts σ own) ∧
      relaid S.indexScheme S.guardLayout (c.safeguard _ rfl) a' s σ own = (G.wardLink L'' kept blank').renewal.store.release z ((e, f'), mergeSalts σ own) := by
  intro S M A far
  have k0 := r'.1 [] (root x, B.W.blank); have k1 := r.1 [] y; have yes := Guarded.sides k1.base.1.passes; have yes0 := (Guarded.sides k0.base.1.passes).1
  have j0 := l'.1 [] (root x, B.W.blank); have j1 := l.1 [] y; have yes' := Guarded.sides j1.base.1.passes
  have k2 := r''.1 [] (G.W.model.blank, kept z); have j2 := l''.1 [] (G.W.model.blank, kept z); have yes2 := (Guarded.sides k2.base.1.passes).2
  have node := System.lent (A := C.S.model) (B := B.S.model) (H := B.S.plansOf B.H false) (W := B.W.model) same yes.1 yes0 k0.sides.1 ⟨k0.base.1.settled.1.1, nofun⟩ k0.once.1 KL.given one d
  have same' : (Spun.atLink C.S).model.SameOnce (Spun.atLink B.S).model := by erw [Guarded.model_atLink, Guarded.model_atLink]; exact same.atLink
  let X : System p128 := { (C.S.at []).safe with onceData := G.S.feed [] G.S.guardData }; let X' : System p128 := { ((Spun.atLink C.S).at []).safe with onceData := G.S.feed [] G.S.guardData }
  have same₂ : X.SameOnce (G.S.at []).safe := ⟨same₀.1, same₀.2, same₀.3, rfl, same₀.5⟩
  have same₄ : (Spun.atLink C.S).safe.SameOnce (Spun.atLink G.S).safe := by erw [Guarded.safe_atLink, Guarded.safe_atLink]; exact same₀.atLink
  have same₃ : X'.SameOnce ((Spun.atLink G.S).at []).safe := ⟨same₄.1, same₄.2, same₄.3, rfl, same₄.5⟩
  have node' := (System.lent (A := (Spun.atLink C.S).model) (B := (Spun.atLink B.S).model) (H := (Spun.atLink B.S).plansOf (B.S.after B.H L') false) (W := (B.W.atLink B.S).model) same' yes'.1 (Guarded.sides j0.base.1.passes).1 j0.sides.1
    ⟨j0.base.1.settled.1.1, nofun⟩ j0.once.1 KL.given (w := root x) (w' := y.1) one (renew d f)).1
  have ward := System.lent (A := X) (B := (G.S.at []).safe) (H := G.S.plansOf G.H true) (W := G.W.safe []) same₂ yes.2 yes2 k2.sides.2 k2.base.1.settled.2 k2.once.2 guardWord (w := A.root z) (w' := (C.W.load [] y).2) (deaf []) e
  have tail t : C.S.safe.tailOf _ (far t) 1 = G.S.safe.tailOf _ t 1 := by
    have := System.retaped (A := C.S.safe) (H := C.S.plansOf C.H true) yes.2 k1.sides.2 t
    erw [same₂.word.1.2.1, same₂.word.1.2.2] at this; exact this
  let q₁ := M.bare x d; let q : C.S.model.scheme.Prover := ⟨y.1, q₁.randomness, q₁.copy, q₁.attempt⟩
  let q₀ := A.bare z e; let q' : C.S.indexScheme.Prover := ⟨y.2, (q₀.randomness, (C.W.index · y)), q₀.copy, q₀.attempt⟩
  have fed (s i) (m : i ∈ C.S.guard.once.book.base) : C.S.feed s C.S.guardData i = G.S.feed [] G.S.guardData i := by
    have m' : i ∈ G.S.guard.once.book.base := (congrArg (fun t => i ∈ t.1.book.base) same₀.texts).mp m
    simp only [Guarded.feed, make, unfed i m, unfed' i m']; exact congrFun same₀.data i
  have vec s : (C.W.load s y).2.1 = (C.W.load [] y).2.1 := (deaf s).trans (deaf []).symm
  have first s next := System.lent_fed (A := X) (B := (G.S.at []).safe) (H := G.S.plansOf G.H true) (W := G.W.safe []) same₂ yes.2 yes2 k2.sides.2 k2.base.1.settled.2 k2.once.2 guardWord (data := C.S.feed s C.S.guardData) (F := (C.S.at s).Shaped)
    (fed s) (w := A.root z) (w₀ := (C.W.load [] y).2) (w' := (C.W.load s y).2) (deaf []) (deaf s) e s next
  have later s next := System.lent_fed (A := X') (B := ((Spun.atLink G.S).at []).safe) (H := (Spun.atLink G.S).plansOf (G.S.after G.H L'') true) (W := (G.W.atLink G.S).safe []) same₃ yes'.2 (Guarded.sides j2.base.1.passes).2 j2.sides.2
    j2.base.1.settled.2 j2.once.2 guardWord (data := C.S.feed s C.S.guardData) (F := (C.S.at s).Shaped) (fed s) (w := A.root z) (w₀ := (C.W.load [] y).2) (w' := (C.W.load s y).2) (deaf []) (deaf s) (renew e f') s next
  have start (g) : (C.S.toPair.atLink.side g).start false = (C.S.toPair.side g).start false := (congrArg (·.start false) (C.S.toPair.side_atLink g)).trans (Programs.atLink_start _ _)
  have e₁ : (Spun.atLink C.S).model.proofOnce = C.S.model.proofOnce := by funext t a b; unfold System.proofOnce; erw [start false]; rfl
  have e₂ (s) : ((Spun.atLink C.S).at s).safe.proofOnce = (C.S.at s).safe.proofOnce := by funext t a b; unfold System.proofOnce; erw [start true]; rfl
  have like {A B : System p128} (same : A.SameOnce B) {u v : List ℕ → ZMod p128} (one : u = v) (name : ℕ) τ : ((name, (⟨(A.codeAt true).n, 16 * A.rows⟩ : Iop.Size)), (KL.given, (⟨A.code.n, 16 * A.rows⟩ : Iop.Size)), 32 * A.rows, 32 + 32 * A.rows) =
        ((name, (⟨(B.codeAt true).n, 16 * B.rows⟩ : Iop.Size)), (KL.given, (⟨B.code.n, 16 * B.rows⟩ : Iop.Size)), 32 * B.rows, 32 + 32 * B.rows) ∧ column A.rows (A.wordOf τ u false) = column B.rows (B.wordOf τ v false) ∧
      (fun point => writeLeaf [1, A.rows - 1] (answersF A.code A.rows (samplePoints p128 point) (A.rowsOf τ u))) = fun point => writeLeaf [1, B.rows - 1] (answersF B.code B.rows (samplePoints p128 point) (B.rowsOf τ v)) := by
    obtain ⟨⟨c, rows, -⟩, -⟩ := same.word; have sizes := same.sizes; simp only [Prod.mk.injEq] at sizes
    refine ⟨by rw [c, rows, sizes.1], by rw [rows, same.words, one], ?_⟩; unfold System.rowsOf; rw [rows, sizes.1, sizes.2.2.2.1, one]
  have held s := like same₂ (deaf s) guardWord q₀.randomness
  have five {α β γ δ : Type} {a a' : α} {b b' : β} {c c' : γ} {d d' : δ} (e : (a, b, c, d) = (a', b', c', d')) : (b, a, 1, c, d) = (b', a', 1, c', d') := by cases e; rfl
  have laid : C.S.guardLayout = A.layout := congrArg ({ · with label := "safeguard", linkLabel := "link2", sampleLabel := "sample2" }) (same₂.eq yes.2 yes2).2.1
  refine ⟨⟨q, fun _ h => Option.some.inj h ▸ q'⟩, (B.modelLink L' root blank).prover x (renew d f), (G.wardLink L'' kept blank').prover z (renew e f'), ⟨rfl, rfl⟩, hands_of (S := C.S) (r.lent_tail same d) (tail e) node.1 first,
    fun s => have ⟨a, b, c⟩ := first s (fun _ _ => True) fun _ _ => trivial; ⟨a, b, c⟩, fun s next h => ?_, fun s σ => ⟨⟨node.2 _ _ _ s [] σ,
      (Final.Proof.release_eq (q := q') (q' := (⟨(C.W.load [] y).2, q₀.randomness, q₀.copy, q₀.attempt⟩ : (X.renamed guardWord).Prover)) σ rfl
        ⟨rfl, congrArg (fun z => column C.S.safe.rows (C.S.safe.wordOf q₀.randomness z false)) (vec s), congrArg (fun z point => writeLeaf [1, C.S.safe.rows - 1] (answersF C.S.safe.code C.S.safe.rows (samplePoints p128 point) (C.S.safe.rowsOf q₀.randomness z))) (vec s), rfl, rfl⟩).trans
        (ward.2 _ _ _ [] [] σ)⟩, fun own => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨u, v, t⟩ := node' s (fun a u => (S.indexScheme.via true).Accepts s (q'.via (some ((G.wardLink L'' kept blank').prover z (renew e f')))) 1 (next a u)) fun i ci => by
      obtain ⟨u, v, t⟩ := later s (next [_] (i, [])) fun j cj => h [_] [_] i j (congrArg₂ (fun τ τ' => [(KL.given, _, column _ (C.S.model.wordOf τ _)), (guardWord, _, column _ (C.S.safe.wordOf τ' _))]) (r.lent_tail same (renew d f)) (tail _))
        ⟨Eq.mpr (congrArg (C.S.model.CpIndex _ · i) (r.lent_tail same (renew d f))) ci, Eq.mpr (congrArg ((C.S.at s).safe.CpIndex _ · j) (tail _)) cj⟩
      refine ⟨u, v, fun point c z => ?_⟩
      have := t point c z
      erw [A.tail_renew e f'] at this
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
  · have k := like same one KL.given q₁.randomness
    exact (relaid_eq (q := q) (q' := q₁) σ own (same.eq yes.1 yes0).2.1 ⟨five k.1, k.2.1, k.2.2, rfl, rfl⟩).trans ((B.modelLink L' root blank).relaid (B.link_laid L' root blank B.W.blank).1 x d f σ own)
  exact (relaid_eq (q := q') (q' := q₀) σ own laid ⟨five (held s).1, (held s).2.1, (held s).2.2, rfl, rfl⟩).trans ((G.wardLink L'' kept blank').relaid (G.link_laid L'' id G.W.model.blank (kept blank')).2 z e f' σ own)
end Troupe
namespace Camp
variable {Site Guard : Type} {I : Site → Type} {C : ∀ i, Troupe p128 (I i)} {L : Site → PairLinks} {ward : Site → Guard} {first : Site} {keeper : Guard → Site} {Root : Type} {root : ∀ i, Root → (C i).S.model.Weights} {blank : Root}
  {Safe : Guard → Type} {safe : ∀ i, Safe (ward i) → (C i).S.Bare} {kept : ∀ g, Safe g → (C (keeper g)).S.Bare} {blanks : ∀ g, Safe g} {budget : Site → LinkBudget} {firsts links : Option Guard → ℕ} {masters copies size : ℕ}
  {w b n : ℕ} {g ε : ℝ≥0∞}
theorem sameWord_at {I J} {C : Troupe p128 I} {G : Troupe p128 J} (same : C.S.safe.SameOnce G.S.safe) (s) : (C.S.at s).safe.SameWord (G.S.at []).safe :=
  ⟨same.word.1, same.word.2.1, fun ⟨_, _⟩ w' τ i e h => by have := same.word; obtain ⟨⟨c, r, t⟩, -⟩ := this; have z := same.sizes; simp only [Prod.mk.injEq] at z; obtain ⟨y, h⟩ := h; refine ⟨y, h.trans ?_⟩; dsimp only at e; subst e; unfold System.rowsOf; erw [← r, ← z.1, ← t]; rfl⟩
theorem of_hands {K : ∀ i, I i → PairLinks} (r : ∀ i, (C i).Steady w b n g ε) (l : ∀ i, ((C i).atLink (L i) (K i)).Steady w b n g ε) (model : ∀ i, (C i).S.model.SameOnce (C first).S.model ∧ ∀ x, (root i x).1 = (root first x).1)
    (guard : ∀ i, let G := C (keeper (ward i)); (C i).S.safe.SameOnce G.S.safe ∧ ∀ s w y, ((C i).W.load s (w, safe i y)).2.1 = (G.W.load [] (G.W.model.blank, kept _ y)).2.1)
    (unfed : ∀ i, ∀ j ∈ (C i).S.guard.once.book.base, (C i).S.index.made.lookup j = none) : let B := Camp.of C L ward first keeper root blank safe kept blanks budget firsts links masters copies size; B.Lends ∧ B.Hands := by
  intro B
  have lends : B.Lends := of_lends r (fun i => ⟨(model i).1.word, (model i).2⟩) fun i s => ⟨sameWord_at (guard i).1 s, (guard i).2 s⟩
  have k (i : Site) (x : Root × Safe (ward i)) (d f : _ × _) := (r i).lent_both (r first) (r (keeper (ward i))) (l i) (l _) (l _) (model i).1 (guard i).1 (blank := blank) (blank' := blanks _) (y := (root i x.1, safe i x.2)) ((model i).2 x.1) ((guard i).2 · _ x.2) d.1 f.1 d.2 f.2 (unfed i) (unfed _)
  exact ⟨lends, fun i => ⟨⟨⟨rfl, fun _ => rfl⟩, fun _ => lends.copies i, fun _ => lends.index i, fun _ _ => rfl, fun _ x d => let ⟨c, _, _, s, h, _, _, e⟩ := k i x d d; ⟨c, h, s, fun s σ => (e s σ).1⟩⟩,
    fun _ => (l i).lightLinks, fun _ x d f => let ⟨c, a, b, _, h⟩ := k i x d f; ⟨c, a, b, h⟩⟩⟩
theorem of_apart (r : ∀ i, (C i).Steady w b n g ε) (model : ∀ i, (C i).S.model.SameOnce (C first).S.model ∧ ∀ x, (root i x).1 = (root first x).1)
    (guard : ∀ i, let G := C (keeper (ward i)); (C i).S.safe.SameOnce G.S.safe ∧ ∀ s w y, ((C i).W.load s (w, safe i y)).2.1 = (G.W.load [] (G.W.model.blank, kept _ y)).2.1) :
    (Camp.of C L ward first keeper root blank safe kept blanks budget firsts links masters copies size).Apart := fun i x d s =>
  have t := (of_lends (L := L) (blank := blank) (blanks := blanks) (budget := budget) (firsts := firsts) (links := links) (masters := masters) (copies := copies) (size := size) r (fun i => ⟨(model i).1.word, (model i).2⟩) fun i s => ⟨sameWord_at (guard i).1 s, (guard i).2 s⟩).tails i d
  ⟨fun a u => Eq.mpr (congrArg ((C i).S.model.CpIndex _ · a.1) t.1) ((model i).1.word.2.2 _ _ _ _ ((model i).2 _) u), fun a v => Eq.mpr (congrArg (((C i).S.at s).safe.CpIndex _ · a.1) t.2) ((sameWord_at (guard i).1 s).2.2 _ _ _ _ ((guard i).2 ..) v)⟩
end Camp
end KL
