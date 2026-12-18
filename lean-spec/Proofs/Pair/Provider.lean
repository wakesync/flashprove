-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.KeyedArgument
import Proofs.Pair.Read
import Proofs.Steps.CompleteRuns
import Proofs.Steps.SoundSteps

/-! The provider for blocks is read off the provider for a pair, under the separators in the keys. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Pair
open Statements Proofs.Core.At Proofs.Steps Proofs.Serves
variable {D : Type} (I : KeyedIOP D) {R} (read : RelationReader R) (s : R.Spec) (sep : DeterministicAlgorithm (Option DomainSeparators))
  (H : HonestProvers I.iop) (join : H.Tape → H.Tape → H.Tape) (own : Set I.iop.Secrets)
  {Spec : Type} {M C : Spec → Tensors → Prop} {V : Spec → Tensors → Tensors → ProofRequest → Prop} (spec : Spec)

abbrev old (x : DomainSeparators) := (I.under x).oldProvider (IsModel := M) (AreConstraints := C) (IsValid := V) spec (pure true) (H.under x) join own
abbrev oldIndex (x : DomainSeparators) : DeterministicAlgorithm (Option I.iop.Keys) := ((I.under x).oldCompiled (IsModel := M) (AreConstraints := C) (IsValid := V) spec (pure true)).index

theorem twice {α β γ δ} (a : RandomizedAlgorithm α) (b : α → RandomizedAlgorithm β) (f : α → β → γ) (g : γ → δ) :
    ((a >>= fun x => b x >>= fun y => pure (f x y)) >>= fun z => pure (g z)) = a >>= fun x => b x >>= fun y => pure (g (f x y)) := by simp only [bind_assoc, pure_bind]

def keysOf (x : DomainSeparators) (k : I.iop.Keys) : (I.compiled read s sep).Keys := (x.commitKeys k.1, fun p => ((x, (k.2 p).1), x, (k.2 p).2))
def back (p : I.iop.BatchLayout) (k : (I.compiled read s sep).Keys) : DomainSeparators × I.iop.Keys := ((k.2 p).1.1, (k.1.1.key, k.1.2.key), fun q => ((k.2 q).1.2, (k.2 q).2.2))

variable {I read s sep}
theorem made {h keys} (m : (I.compiled read s sep).index.evaluate h = some keys) : ∃ x k, sep.evaluate h = some x ∧ (oldIndex I (M := M) (C := C) (V := V) spec x).evaluate h = some k ∧ keys = keysOf I read s sep x k := by
  simp only [KeyedIOP.compiled, DeterministicAlgorithm.evaluate_bind] at m
  cases e : sep.evaluate h <;> rw [e] at m; · cases m
  rename_i x
  let y := (I.iop.under x).makeKeys.evaluate h
  refine ⟨x, (y.1, fun p => ((p, y.2 p), p, (y.2 p).key)), rfl, DeterministicAlgorithm.evaluate_bind h (I.iop.under x).makeKeys _, ?_⟩
  erw [DeterministicAlgorithm.evaluate_bind] at m
  exact (Option.some.inj m).symm

variable {H join own} (unwire : ProofRequest → R.Request)
  (valid : ∀ w g r, (w, g) ∈ own → R.IsValid s (read.model (I.weights w)) (read.constraints (I.safeguard g)) r → V spec (I.weights w) (I.safeguard g) (read.request r) ∧ unwire (read.request r) = r)

attribute [local irreducible] drawSalts withWorkFallback in
def reads (valid : type_of% valid) (x k) : Reads (Prod.map id read.request) (Prod.map id unwire) (fun _ => id) id (old I H join own (M := M) (C := C) (V := V) spec x).stateful
    (I.provider read s sep H join own).stateful k (keysOf I read s sep x k) where
  secrets := id
  witness := id
  state := id
  start z := (bind_pure _).symm
  step z l y u a := by
    obtain ⟨b, c⟩ := valid _ _ _ z.2 a.2
    exact ⟨⟨a.1, b⟩, Prod.ext rfl c, fun _ => (bind_pure _).symm⟩

include valid in
theorem hides (p : I.iop.BatchLayout) {S c N ε} (z : ∀ x, HidesAfter (old I H join own (M := M) (C := C) (V := V) spec x).stateful (S x) c (oldIndex I (M := M) (C := C) (V := V) spec x) N ε) :
    HidesAfter (I.provider read s sep H join own).stateful (named (Prod.map id read.request) (fun _ => id) id S (back I read s sep p)) c (I.compiled read s sep).index N ε :=
  hides_named (e := Prod.map id unwire) (fun h keys m => by
    obtain ⟨x, k, -, b, rfl⟩ := made (M := M) (C := C) (V := V) spec m
    have r := reads (sep := sep) (H := H) (join := join) (M := M) (C := C) spec unwire valid x k
    exact ⟨b, ⟨r⟩⟩) z

theorem reread {Secret Key Cm Pf A B} {S : CommitmentScheme Secret Key Cm Pf} {t : Secret → A} (f : A → B) {k cm a o h} (yes : ((S.onTensors t).opens k cm a o).evaluate h = true) :
    ((S.onTensors (f <| t ·)).opens k cm (f a) o).evaluate h = true := by
  simp only [CommitmentScheme.onTensors, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq] at yes ⊢
  exact ⟨congrArg f yes.1, yes.2⟩

include valid in
theorem complete (z : ∀ x, (old I H join own (M := M) (C := C) (V := V) spec x).Complete) : (I.provider read s sep H join own).Complete := by
  intro h keys m
  obtain ⟨x, k, -, b, rfl⟩ := made (M := M) (C := C) (V := V) spec m
  obtain ⟨c1, c2⟩ := z x h k b
  refine ⟨fun w g held a π st mu a' π' st' mv => ?_, fun n j session view mv => ?_⟩
  · have := c1 w g held a π st mu a' π' st' mv
    simp only [List.forall_mem_cons] at this ⊢
    exact ⟨reread (S := (I.iop.weights.keyedScheme false I.iop.drawString)) read.model this.1, reread (S := (I.iop.safeguard.keyedScheme true I.iop.drawString)) read.constraints this.2.1, this.2.2⟩
  · let rd := reads (sep := sep) (H := H) (join := join) (M := M) (C := C) spec unwire valid x k
    obtain ⟨w, mw, rfl⟩ := rd.real_support session mv
    intro key r proof shown
    obtain ⟨⟨⟨p, q⟩, π⟩, shown', e⟩ := List.mem_map.1 shown
    have last := c2 n j _ w mw p q π shown'
    obtain ⟨st, start, mw'⟩ := mem_bind.1 mw
    obtain ⟨-, all⟩ := steps_keep (hash := h) (Inv := fun _ => True) (Good := fun (y : I.iop.BatchLayout × ProofRequest) _ => read.request (unwire y.2) = y.2)
      (by
        rintro view y _ picked - out -
        obtain ⟨⟨y', u'⟩, d, c⟩ := Option.map_eq_some_iff.1 picked
        cases c
        exact ⟨congrArg (read.request ·.2) (rd.fair session _ _ _ d).2.1, trivial⟩) _ _ { key := st.1 } _ trivial ⟨rfl, fun _ _ => (List.not_mem_nil · |>.elim)⟩ w mw'
    cases e
    rw [← show _ = q from all _ _ shown'] at last
    exact last

end Proofs.Pair
