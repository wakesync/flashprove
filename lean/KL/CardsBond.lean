-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsBond.lean: one ID for the weights and one for the safeguard, under several plans. A root is told once; a plan's own IDs come later, with a twin or a bond. -/
import KL.BondKlv
import KL.CardsTold
import Face.FileAlone
namespace KL.Cards.Rooted
open KL.Bond KL.Klv KL.Bridge Spec FlashProve FlashProve.Compiler VerifiableInference
open Thin (wider)
open Quick.Run (L)
open scoped ENNReal NNRat
/-- The plan's error, that of twin and bond, and a term for collisions. -/
noncomputable def bonded (q n : ℕ) : ℝ≥0∞ := wider (q + 1) n + (wider (q + 1) 1 + wider (q + 1) 1) + Compiler.collisionError q
theorem grows : Monotone (wider · 1) ∧ Monotone Compiler.collisionError := ⟨fun _ _ _ => by unfold wider Thin.narrow Compiler.collisionError; dsimp only; gcongr, fun _ _ _ => by unfold Compiler.collisionError; gcongr⟩
theorem numbers {q n : ℕ} (hq : q < 2 ^ 64) (hn : n ≤ 2 ^ 15) : bonded q n ≤ 4 * (1 / 2 ^ 64 + 1 / 2 ^ 104 + stringError) := by
  have a := (Thin.numbers (q := q + 1) hq).2 hn; have b := (Thin.numbers (q := q + 1) (n := 1) hq).2 (by norm_num)
  have c : Compiler.collisionError q ≤ wider (q + 1) 1 := le_add_right (le_add_right (le_add_left (grows.2 (by omega))))
  exact (add_le_add (add_le_add a (add_le_add b b)) (c.trans b)).trans_eq (by ring)

variable (T : Papers) (Y : Setup) (o : Option Bond.Root) (guard : Bool) (U : ServiceTypes) (proof : U.Package → ProofFiles)
/-- The stack whose ID is told: the root, or without one the plan's own. -/
def told : Half := o.elim (if guard then T.guard else T.model) (·.half guard)
/-- **The check** of a plan's ID against the one that was told, and its program. -/
noncomputable def check : Commitment → Commitment → Bond.Given → Test := o.elim (fun a b _ => itself a b ()) (·.check T Y guard U proof)
structure Files where
  shared : Shared
  later : Option ByteArray × Option ByteArray
  client : Client
  evidence : List ByteArray
def verifier (log : Bool) (root own : Commitment) (x : Files) : Bool := o.elim (root = own) (·.verifier T Y guard log root own x.shared x.later x.client x.evidence)
def Files.given (x : Files) (root own : Commitment) : Bond.Given := (x.client.1, x.client.2.1, (x.shared.files (order guard (root, own)).2 x.client.2.2, x.later.1.map L, x.later.2.map L), x.evidence.map L)
/-- **What is the same** under the told ID and the plan's. -/
def Weighs (x w : Rows) : Prop := o.elim (w = x) (·.Weighs T Y x w)
def Guards (y s : Rows) : Prop := o.elim (s = clip T.pair.bare y) (·.Guards T Y y s)
/-- **B1.** The program answers as the check does under BLAKE2b. With it the client's and the bit check's programs are those of card 1 at the plan's IDs, the bit check's only if both checks pass. -/
theorem answers (log root own x) : verifier T Y o guard log root own x = (check T Y o guard U proof root own (x.given guard root own)).evaluate blake2b := by
  cases o; exacts [rfl, Bond.Root.answers ..]

/-! ## B2 and B3, for any cards of a plan. The instances are in KL/FinalRoots. -/
section
variable {T F} (owed : Owed T F) {W S : Type} {e : Reader W} {e' : Reader S} {value : W → Rows} {value' : S → Rows} (k : Reads e value T.model T.model.shape) (k' : Reads e' value' T.guard T.pair.bare)
theorem own {h shape} (k : Reads e value h shape) {ε} : Holds (fun a b (_ : Bond.Given) => itself a b ()) (rowsOf h) e (fun x w => value w = clip shape x ∧ clip h.shape x = x) ε := fun _ _ _ => by
  refine le_trans (MeasureTheory.lintegral_mono (g := 0) fun h => ?_) (MeasureTheory.lintegral_zero.trans_le zero_le)
  simp only [ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done]
  refine (ManyProofsKit.ep_bind_zero fun x => ManyProofsKit.ep_pure_zero fun g => g.2 fun w m => ?_).le
  obtain ⟨y, a, b⟩ := k _ _ w m
  exact ⟨y, by rw [show x.1.1.1 = x.1.1.2 from of_decide_eq_true g.1]; exact a, b, rows_clip a⟩
theorem _root_.KL.Bond.Holds.imp {F R : Type} {hold : _ → _ → F → Test} {r : Reader R} {P Q : R → W → Prop} {ε} (j : Holds hold r e P ε) (h : ∀ x w, P x w → Q x w) : Holds hold r e Q ε := fun q a ha => by
  refine le_trans (MeasureTheory.lintegral_mono fun _ => ?_) (j q a ha)
  exact (PMF.toOuterMeasure _).mono fun _ k => ⟨k.1, fun all => k.2 fun w m => let ⟨x, a, b⟩ := all w m; ⟨x, a, h x w b⟩⟩
include owed
include k in
theorem weighs : Holds (check T Y o false U proof) (rowsOf (told T o false)) e (fun x w => Weighs T Y o x (value w)) (wider · 1) := by
  cases o; exacts [(own k).imp fun _ _ h => h.1.trans h.2, Bond.Root.twin U proof owed k]
end

/-! ## What a root fixes -/
variable {T Y}
theorem only_mixed {A B : Layout} {u v : Kind} (ne : v ≠ u) (n : A.laid.length = B.laid.length) (word) : let J : Layout := ⟨word, A.laid.zipWith (fun E E' => E.filter (·.n.kind ≠ u) ++ E'.filter (·.n.kind = u)) B.laid⟩
    J.only v = A.only v ∧ J.only u = B.only u := by
  have k (E E' : List Entry) : let j := E.filter (·.n.kind ≠ u) ++ E'.filter (·.n.kind = u); j.filter (·.n.kind = v) = E.filter (·.n.kind = v) ∧ j.filter (·.n.kind = u) = E'.filter (·.n.kind = u) := by
    simp only [List.filter_append, List.filter_filter]
    exact ⟨(congrArg₂ _ (List.filter_congr fun x _ => by by_cases e : x.n.kind = v <;> simp [e, ne]) (List.filter_eq_nil_iff.2 fun x _ => by by_cases e : x.n.kind = v <;> simp [e, ne])).trans (List.append_nil _),
      (congrArg₂ _ (List.filter_eq_nil_iff.2 fun x _ => by simp) (List.filter_congr fun x _ => by simp)).trans (List.nil_append _)⟩
  simp only [Layout.only, List.map_zipWith, k]
  generalize A.laid = a, B.laid = b at n
  induction a generalizing b <;> cases b <;> simp_all
theorem only_laid {R : Bond.Root} (n : Y.laid.length = R.layout.laid.length) : (R.laid Y).only .weight = Y.only .weight ∧ (R.laid Y).only .guard = R.layout.only .guard := only_mixed (by decide) n _
/-- **B4a.** With a bond, claim, format and verdict are those of the cards for the plan's texts with the root as their safeguard. So card 7 speaks of the root's ID: two plans under the same two IDs have one claim and verdict. -/
theorem means {R : Bond.Root} {y s} (h : R.Guards T Y y s) : let M := pairMeaning T Y; let N := pairMeaning (R.texts T) (R.laid Y)
    tied (R.texts T) (R.laid Y) ∧ M.claim = N.claim ∧ (M.Shaped s ↔ N.Shaped y) ∧ (∀ w, M.IsRight w s = N.IsRight w y) ∧
    ∀ w, logits T Y w = logits (R.texts T) (R.laid Y) w ∧ ∀ f, next T Y f w = next (R.texts T) (R.laid Y) f w := by
  obtain ⟨⟨t, raw⟩, n, h⟩ := h
  obtain ⟨a, b⟩ := only_laid n
  have len : (R.laid Y).laid.length = Y.laid.length := by simp [Bond.Root.laid, n]
  have p (B) : pairAt (R.texts T) (R.laid Y) B = pairAt T Y B := by rw [pairAt, pairAt, Setup.members, len]; rfl
  have g (d) : tensors .guard ((R.laid Y).laid.getD d []) y = tensors .guard (Y.laid.getD d []) s := (tensors_only b d y).trans (h d).symm
  have q : pair (R.texts T) (R.laid Y) = pair T Y := p _
  have wt (w : Rows) : (R.laid Y).at .weight w w = Y.at .weight w w := tensors_only a _ w
  refine ⟨t, ?_, ?_, fun w => ?_, fun w => ⟨by rw [logits, logits, q, wt]; rfl, fun f => funext fun _ => by rw [next, next, q, wt]; rfl⟩⟩
  · funext w; simp only [pairMeaning, meaning, q]; unfold Bridge.claim; rw [wt]; rfl
  · simp only [pairMeaning, meaning, Bridge.guards, Bridge.Guards, g, guarding, p, b, raw]
  · simp only [pairMeaning, meaning, q]; unfold Bridge.IsRight; rw [wt, show (R.laid Y).at .guard w y = Y.at .guard w s from g _]; rfl
theorem rows_same {h h' : Half} (f : h.frame = h'.frame) (c : h.code = h'.code) (r : h.rows = h'.rows) (t : h.tail = h'.tail) : Bond.rowsOf h = Bond.rowsOf h' := by
  simp only [Bond.rowsOf, Half.shape, c, r, t]; funext _ _; simp only [Committed.extractor, Half.committed, f, c, r]
/-- **B4c.** The same for the weights' root, with its layout. -/
theorem laid_same {T' Y'} {R R' : Bond.Root} (a : R.framed T Y) (b : R'.framed T' Y') (frame : R.papers.guard.frame = R'.papers.guard.frame) (apart : hexDigest (R.bytes T Y) = hexDigest (R'.bytes T' Y') → R.bytes T Y = R'.bytes T' Y') :
    Bond.rowsOf R.papers.guard = Bond.rowsOf R'.papers.guard ∧ R.layout.only .weight = R'.layout.only .weight ∧ R.layout.word = R'.layout.word := by
  have e := apart ((of_decide_eq_true a).1.symm.trans (frame ▸ (of_decide_eq_true b).1))
  simp only [Bond.Root.bytes, show R.alone = R'.alone by rw [Bond.Root.alone, frame]; rfl] at e; split at e
  · obtain ⟨c, r, t, -, o, word⟩ := Layout.bytes_inj e; exact ⟨rows_same frame c r t, o, word rfl⟩
  · obtain ⟨⟨c, r, t, -, o, word⟩, -⟩ := Layout.bytes_apart e; exact ⟨rows_same frame c r t, o, word rfl⟩
/-- The weights are the root's rows as its layout reads them, and its frame names the function. -/
structure Stands (R : Bond.Root) (T : Papers) (Y : Setup) (x w : Rows) : Prop where
  framed : let h := R.papers.guard; h.frame.drop (h.frame.length - 64) = hexDigest (Setup.reading ⟨R.layout, Y.lineup⟩ false h.code h.rows h.tail T.model.part.rules.length T.terms.toManner 0)
  tidy : R.layout.tidy.isEmpty ∨ Y.lineup matches .menu ..
  length : Y.laid.length = R.layout.laid.length
  branch : Y.branch w = R.layout.branch x
  tensors : Y.at .weight w w = R.layout.at .weight x x
theorem listed {R : Bond.Root} {x w} (a : R.Weighs T Y x w) (all : R.whole Y) : Y.branch w = R.layout.branch x ∧ Y.at .weight w w = R.layout.at .weight x x := by
  obtain ⟨all, word, -⟩ := of_decide_eq_true all
  have b : Y.branch w = R.layout.branch x := (em _).elim (fun e => by rw [Layout.branch, Layout.branch, e, word e]; rfl) a.2.2
  exact ⟨b, by rw [Layout.at, Layout.at, ← b]; exact (a.2.1 _).tensors (each all rfl _)⟩
/-- **B4d.** So it is under every root but one of rows alone, with a bond too. -/
theorem whole {R : Bond.Root} {x w} (a : R.Weighs T Y x w) (named : ¬R.alone) : Stands R T Y x w := by
  obtain ⟨f, all⟩ := of_decide_eq_true a.1; rw [if_neg named] at all; rw [Bond.Root.bytes, if_neg named] at f
  exact ⟨f, (of_decide_eq_true all).2.2, (of_decide_eq_true all).1.length_eq, (listed a all).1, (listed a all).2⟩
theorem Stands.bonded {R R' : Bond.Root} {x w} (a : Stands R T Y x w) (n : Y.laid.length = R'.layout.laid.length) : Stands R (R'.texts T) (R'.laid Y) x w :=
  ⟨a.1, a.2, .trans (by simp [Bond.Root.laid, n]) a.3, a.4, (tensors_only (only_laid n).1 _ w).trans a.5⟩
/-- **B4f.** Then function, claim and verdict are those of the cards for the plan's texts with the root as their weights. So card 7 speaks of the root's ID. -/
theorem Stands.means {R : Bond.Root} {x w} (a : Stands R T Y x w) (tie : tied T Y) : let M := pairMeaning T Y; let N := pairMeaning (R.named T) (R.read Y)
    tied (R.named T) (R.read Y) ∧ logits T Y w = logits (R.named T) (R.read Y) x ∧ (∀ f, next T Y f w = next (R.named T) (R.read Y) f x) ∧ M.claim w = N.claim x ∧ M.IsRight w = N.IsRight x := by
  obtain ⟨g, o⟩ : (R.read Y).only .guard = Y.only .guard ∧ (R.read Y).only .weight = R.layout.only .weight := only_mixed (by decide) a.3 _
  have t (L : Layout) : L.tidy = neat ((L.only .weight).headD []) := by
    unfold Layout.tidy Layout.only; cases L.laid; · rfl
    simp only [neat, List.headD_cons, List.map_cons, List.filterMap_filter]; congr 1; funext x; by_cases c : x.n.kind = .weight <;> simp [c]
  have q : pair (R.named T) (R.read Y) = pair T Y := by rw [pair, pairAt, Setup.members, show (R.read Y).laid.length = Y.laid.length by simp [Bond.Root.read, a.3]]; rfl
  have b : (R.read Y).branch x = Y.branch w := a.4.symm
  have wt : (R.read Y).at .weight x x = Y.at .weight w w := (tensors_only o _ x).trans a.5.symm
  refine ⟨decide_eq_true ⟨by rw [t, o, ← t]; exact a.2, fun guard => ?_⟩, by rw [logits, logits, q, b, wt], fun f => funext fun _ => by rw [next, next, q, b, wt], ?_, funext fun s => ?_⟩
  · cases guard
    · refine a.1.trans (congrArg _ ?_); simp only [reading, Setup.reading, Layout.bytes, Bool.false_eq_true, if_false, o]; rfl
    · refine ((of_decide_eq_true tie).2 true).trans (congrArg _ ?_); simp only [reading, Setup.reading, Layout.bytes, if_true, g]; rfl
  · simp only [pairMeaning, meaning, q]; unfold Bridge.claim; rw [wt, b]
  · simp only [pairMeaning, meaning, q]; unfold Bridge.IsRight; rw [wt, show (R.read Y).at .guard x s = Y.at .guard w s by rw [Layout.at, b]; exact tensors_only g _ s, b]
end KL.Cards.Rooted
