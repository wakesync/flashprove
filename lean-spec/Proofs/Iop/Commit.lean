-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Iop.Kernel

/-! Commitments. The page's padding may depend on the random string and the implementation's tails may
not, so the page's commitment is the implementation's at the tails that belong to the drawn string.
Binding for the page's is therefore proved again, from the implementation's general theorem. -/

noncomputable section
open scoped ENNReal
namespace Proofs.Iop
open Statements
open HashCore.F128 (p128)
open FlashProve.Iop (Scheme SchemeLayout)
open FlashProve.Compiler (endRule collisionError)

theorem system_encodes {S : KL.System p128} (yes : S.accepts) (pt : S.pt = KL.Word.point) {F : CommitmentFormat} {c arrays frame}
    (e : F = Before.formatOf S 0 c arrays frame) (layout string) {w : F.Secret} {w' : S.Weights} (same : arrayOf w.1 = w'.1)
    {padding : Padding} {τ : List ℕ → Scalar} (tails : ∀ r < S.rows, ∀ k < S.tail, padding string r k = τ [k, r]) (salts : Salts) :
    F.encoding.Encodes (S.scheme.dress layout).salted string w (padding, salts) w' (τ, salts) := by
  subst e
  have Z : Sized S 0 := sized yes pt (.inl rfl)
  have m := matrix_eq Z c arrays w (w := w'.1) tails (fun _ _ _ _ => congrFun same _) fun r a b => by omega
  exact ⟨fun i lt => Prod.ext rfl (symbol_eq Z c arrays m false lt).symm, fun point l => Prod.ext rfl (answer_eq Z c arrays m l.le).symm⟩

theorem safeguard_encodes {S : KL.Guarded p128} (yes : S.passes) (pt : S.pt = KL.Word.point) {F : CommitmentFormat} {c arrays frame}
    (e : F = Before.formatOf S.safe S.index.spare c arrays frame) (layout string) {g : F.Secret} {g' : S.Bare} (same : arrayOf g.1 = g'.1)
    {padding : Padding} {τ : List ℕ → Scalar} {rest : List Bytes → List ℕ → Scalar}
    (tails : ∀ r < S.guard.rows, ∀ k < S.guard.tail, padding string r k = τ [k, r])
    (spare : ∀ r < S.guard.rows, S.guard.rows - S.index.spare ≤ r → ∀ k < S.guard.code.len - S.guard.tail,
      padding string r (S.guard.tail + k) = rest string [k, r]) (salts : Salts) :
    F.encoding.Encodes (S.indexScheme.dress layout).salted string g (padding, salts) g' ((τ, rest), salts) := by
  subst e
  have lt := spare_lt yes
  have Z : Sized S.safe S.index.spare := sized (KL.Guarded.sides yes).2 pt (.inr lt)
  have full {r k} (a : r < S.guard.rows) (b : k < S.guard.code.len - S.guard.tail) :
      S.full g'.1 (rest string) [k, r] = if r < S.guard.rows - S.index.spare then g'.1 [k, r] else rest string [k, r] := by
    rw [KL.Guarded.full, KL.clip, if_pos (by simp [KL.Programs.shape]; omega)]
    exact if_congr (by simp [KL.In, KL.Pair.bare]; omega) rfl rfl
  have m := matrix_eq Z c arrays g (w := S.full g'.1 (rest string)) tails
    (fun r (a : r < S.guard.rows - S.index.spare) k b => (congrFun same _).trans ((full (by omega) b).trans (if_pos a)).symm)
    fun r a b k l => (spare r a b k l).trans ((full a l).trans (if_neg (not_lt.2 b))).symm
  exact ⟨fun i lt => Prod.ext rfl (symbol_eq Z c arrays m false lt).symm, fun point l => Prod.ext rfl (answer_eq Z c arrays m l.le).symm⟩

/-- The scheme whose randomness is picked after the string. -/
def later {Secret} (s : Scheme ℕ Secret) : Scheme ℕ Secret :=
  { s with Randomness := List Bytes → s.Randomness
           encode := fun string w r => s.encode string w (r string)
           answer := fun string w r => s.answer string w (r string) }

theorem later_commit {Secret} (s : Scheme ℕ Secret) (layout pieces w) (r : List Bytes → s.Randomness) (salts : Salts) (h : Hash) :
    (((later s).dress layout).salted.commit pieces w (r, salts)).evaluate h =
      ((s.dress layout).salted.commit pieces w (r ((FlashProve.Compiler.drawString pieces).evaluate h), salts)).evaluate h := by
  unfold FlashProve.Compiler.Committed.commit
  rw [Src.evaluate_bind h (FlashProve.Compiler.drawString pieces), Src.evaluate_bind h (FlashProve.Compiler.drawString pieces)]; rfl

theorem later_binds {Secret} {s : Scheme ℕ Secret} {layout : SchemeLayout ℕ} (decodes : s.Decodes) (word : layout.word = (.salted 1 false, false))
    (files : layout.publicFiles = []) (small : s.word.2.symbols ≤ 2 ^ 35) {pieces : List Bytes} {calls}
    (few : 41 * s.word.2.symbols + 46 + pieces.length ≤ calls) :
    VerifiableInference.Binds (fun w r => (((later s).dress layout).salted.commit pieces w r).underRule endRule)
      ((s.dress layout).salted.extractor s.extract) fun q => collisionError (q + calls) + 1 / 2 ^ 250 := by
  open KL FlashProve FlashProve.Compiler VerifiableInference Counted in
  exact (FlashProve.Iop.Proof.iopCompilerBinds (scheme := Proofs.Iop.later s) (one := layout) (fun string w r => decodes string w (r string))
    (by rw [word]; trivial) fun w r => FewAlg.queryBound (few_le (few_commit ((Proofs.Iop.later s).dress layout).salted
      (by show Small 35 (s.word.2.tree layout.word); rw [word]; exact small_salted small) (congrArg Prod.snd word)
      (by show layout.publicFiles.length ≤ 2; simp [files]) pieces w r) few)).underRule endRule_rare

/-- The page's commitment, for any format. `P.commit` and `P.commitSafeguard` unfold to it. -/
def commitOf (F : CommitmentFormat) (ofSafeguard : Bool) (pieces : List Bytes) (secret : F.Secret) (randomness : Padding × Salts) :
    DeterministicAlgorithm Commitment :=
  DeterministicAlgorithm.underOverride workFallback do
    F.encoding.commit ofSafeguard (← pieces.mapM fun name => Statements.hash (tagged 11 name)) secret randomness

/-- The random string that is drawn under the work rule. -/
def stringAt (pieces : List Bytes) (h : Hash) : List Bytes := (FlashProve.Compiler.drawString pieces).evaluate (ruledHash h)

theorem string_eq (pieces : List Bytes) (h : Hash) :
    (pieces.mapM fun name => Statements.hash (tagged 11 name)).evaluate h = (FlashProve.Compiler.drawString pieces).evaluate h := by
  induction pieces with
  | nil => rfl
  | cons a l ih =>
    simp only [FlashProve.Compiler.drawString, List.mapM_cons, DeterministicAlgorithm.evaluate_bind, Src.evaluate_bind] at ih ⊢
    rw [ih]; rfl

theorem commitOf_eq {F : CommitmentFormat} {g} {Secret} {part : FlashProve.Compiler.Committed ℕ Secret} (m : F.encoding.Shaped g part)
    {pieces h w r w' r'} (e : F.encoding.Encodes part (stringAt pieces h) w r w' r') :
    (commitOf F g pieces w r).evaluate h = ((part.commit pieces w' r').underRule endRule).evaluate h := by
  rw [commitOf, evaluate_workRuled, Src.evaluate_endRuled, DeterministicAlgorithm.evaluate_bind, string_eq]
  exact m.commit_eq _ rfl e

end Proofs.Iop
