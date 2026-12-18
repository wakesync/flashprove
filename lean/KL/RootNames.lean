-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RootNames.lean: verdicts by name where bit checks lie under several pairs of commitments. The proofs follow KL/NamedAny. -/
import KL.NamedAny
noncomputable section
namespace KL.ByName
open KL.AnyFiles FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game
open scoped Classical ENNReal
variable {N O V I : Type} [DecidableEq N] {h : Hash} {H : Game.Log} {M : I → AnyFiles.Member N O V} {round total : ℝ≥0∞} {fine more} {Known : I → AnyFiles.Step → Game.Log → Prop} (R : Roster M round total fine more Known)
  (tests : ∀ i j L, Game.Good (AnyFiles.places more) L → Known i none L → Known j none L → (M i).configuration = (M j).configuration → (M i).model.frame = (M j).model.frame → (M i).guard.frame = (M j).guard.frame →
    ∀ o s x p y, (M i).holds o s x p y → (M j).holds o s x p y)
include R in
theorem oneCommitment {c c' i j files files' links links' ps o y f f'} (good : Game.Good (AnyFiles.places more) H)
    (a : Logged h H (Compiler.asks h ((M i).once c files links ps o [] f))) (a' : Logged h H (Compiler.asks h ((M j).once c' files' links' [] [] y f'))) :
    let r := ((M i).once c files links ps o [] f).evaluate h; let r' := ((M j).once c' files' links' [] [] y f').evaluate h; r.1.isSome → r.1 = r'.1 → c = c' ∧ f = f' := by
  intro _ _ has eq
  obtain ⟨⟨root, outcome⟩, u, _, r, l, b, e, t, k⟩ := by_named ((M i).split ..) a has
  obtain ⟨⟨root', outcome'⟩, u', _, r', l', d, e', t', k'⟩ := by_named ((M j).split ..) a' ((congrArg Option.isSome eq).symm.trans has)
  have inner i {c x y z qs} (run : Check.Does h ((M i).ended c x y) z qs) (lg : Logged h H qs) : (∀ k ∈ (M i).key, k.Under H) ∧
      ∃ f kept qs, Check.Does h (endedWith (M i).protocol.toProtocol (M i).roots c f kept) z qs ∧ Logged h H qs := by
    rw [Member.ended, Check.does_bind] at run; obtain ⟨_, _, _, a, run, rfl⟩ := run
    rw [Check.does_bind] at run; obtain ⟨_, _, _, -, run, rfl⟩ := run
    simp only [logged_append] at lg; exact ⟨(Roster.under i a lg.1).1, _, _, _, run, lg.2.2⟩
  have form i {c x k y z u qs} := have p := R.priced i (pieceOf (short (fn h))); with_form good (h := h) (P := (M i).protocol.toProtocol) rfl (by rw [R.string_eq]; exact p.2.1.1) (p.1 false).1.2.1 (p.1 true).1.2.1
    ⟨lt_trans (by decide +kernel : "batch".length < 10) (by norm_num), by simp⟩ (more := (M i).roots) (fun e me => by obtain ⟨k, a, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 me); exact (R.keys i k a).1.1)
    (c := c) (files := x) (kept := k) (root := y) (outcome := z) (u := u) (qs := qs)
  obtain ⟨-, _, _, _, ran, lq⟩ := inner i r l; obtain ⟨-, _, _, _, ran', lq'⟩ := inner j r' l'
  obtain ⟨_, _, _, _, _, _, s, lo, lr, lf, x, w⟩ := form i ran lq e
  obtain ⟨_, _, _, _, _, _, s', lo', lr', lf', x', w'⟩ := form j ran' lq' e'
  obtain ⟨same, further⟩ := one_line good (x.long (length_littleEndian ..)) (x'.long (length_littleEndian ..)) t t' (k.symm.trans (eq.trans k'))
  obtain ⟨first, -⟩ := List.cons.inj (x.one good (same ▸ x'))
  exact ⟨(Prod.mk.inj (parts (lo.trans lo'.symm) (lr.trans lr'.symm) (lf.trans lf'.symm) (Prod.mk.inj first).2).2.1).1, further⟩
end KL.ByName
