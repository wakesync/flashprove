-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.JudgedArgument
import Proofs.Pair.Both

/-! The provider with a judge, over its two providers. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Pair
open Statements Proofs.Core Proofs.Core.At Proofs.Steps Proofs.Serves Proofs.Prover Proofs.Pair.Steps Proofs.Keys
attribute [local irreducible] drawSalts withWorkFallback

section
variable {R} {A : PreprocessingArgument R} (P : A.Provider)
/-- Completeness, step by step, on the requests that are fine. -/
def Sure (Ok : P.Model → P.Constraints → R.Request → Prop) : Prop := ∀ h, ∀ keys ∈ A.index.evaluate h, ∀ w g, P.Holds w g → ∀ a ∈ ((P.commitModel keys.1.1 w).run h).support,
  ∀ b ∈ ((P.commitConstraints keys.1.2 a.2 g).run h).support,
    (∀ check ∈ [A.model.opens keys.1.1 a.1.1 (P.model w) (P.modelOpening a.2), A.constraints.opens keys.1.2 b.1.1 (P.constraints g) (P.constraintsOpening b.2),
      A.model.verify keys.1.1 a.1.1 a.1.2, A.constraints.verify keys.1.2 b.1.1 b.1.2], check.evaluate h = true) ∧
    ∀ p r, A.Serves p r → Ok w g r → ∀ π ∈ ((P.prove (keys.2 p).1 b.2 r).run h).support, (A.verify (keys.2 p).2 a.1.1 b.1.1 r π.1).evaluate h = true ∧ π.2 = b.2
variable {P}
theorem Sure.complete (k : Sure P fun w g => R.IsValid A.spec (P.model w) (P.constraints g)) : P.Complete := fun h keys made => by
  refine ⟨fun w g held C π s m C' π' s' m' => (k h keys made w g held _ m _ m').1, fun n j session view m => ?_⟩
  have := (Serve.real_keeps session (Inv := fun key s => (key, s) ∈ ((P.stateful.start keys session.secrets).run h).support)
    (Good := fun key y π => (A.verify (keys.2 y.1).2 key.1.1 key.2.1 y.2 π).evaluate h = true) (fun _ => id) (fun key _ y _ s ok started π m => ?_) view m).2
  · exact fun p r π => this (p, r) π
  obtain ⟨a, u, v⟩ := mem_bind.1 (id started)
  obtain ⟨b, w, e⟩ := mem_bind.1 v
  have e := mem_pure.1 e
  obtain ⟨rfl, rfl⟩ : key = (a.1, b.1) ∧ s = b.2 := Prod.mk.inj e
  obtain ⟨c, d⟩ := (k h keys made _ _ session.secrets.2 a u b w).2 y.1 y.2 ok.1 ok.2 π m
  exact ⟨c, d ▸ started⟩
theorem sure_of (k : P.Complete) (stays : ∀ h key s r, ∀ π ∈ ((P.prove key s r).run h).support, π.2 = s) : Sure P fun w g => R.IsValid A.spec (P.model w) (P.constraints g) := fun h keys made w g held a u b v => by
  refine ⟨(k h keys made).1 w g held _ _ _ u _ _ _ v, fun p r serves ok π m => ⟨?_, stays _ _ _ _ _ m⟩⟩
  refine (k h keys made).2 0 1 ⟨⟨(w, g), held⟩, 1, le_rfl, fun _ => .requestProof fun _ _ => .stop, fun _ _ _ => trivial, fun _ => some ((p, r), ()), by rintro _ _ _ ⟨⟩; exact ⟨serves, ok⟩⟩
    { key := (a.1, b.1), proofs := [((p, r), π.1)] } (mem_bind.2 ⟨((a.1, b.1), b.2), mem_bind.2 ⟨a, u, mem_bind.2 ⟨b, v, mem_pure.2 rfl⟩⟩, mem_bind.2 ⟨π, m, mem_pure.2 rfl⟩⟩) p r π.1 (.head _)
end

theorem keyed_sure {D} {I : KeyedIOP D} {R} {read : RelationReader R} {s sep H join own Spec M C} {V : Spec → _} {spec}
    (z : ∀ x, Sure (old I H join own (M := M) (C := C) (V := V) spec x) fun w g => V spec (I.weights w) (I.safeguard g)) :
    Sure (I.provider read s sep H join own) fun w g r => V spec (I.weights w) (I.safeguard g) (read.request r) := fun h keys m w g held a u b v => by
  obtain ⟨x, k, -, c, rfl⟩ := made (M := M) (C := C) (V := V) spec m
  obtain ⟨d, e⟩ := z x h k c w g held a u b v
  simp only [List.forall_mem_cons] at d ⊢
  exact ⟨⟨reread (S := (I.iop.weights.keyedScheme false I.iop.drawString)) read.model d.1, reread (S := (I.iop.safeguard.keyedScheme true I.iop.drawString)) read.constraints d.2.1, d.2.2⟩, fun p r => e p _⟩

variable {K L : ValidityChecker} {T : Translator K} {U : Translator L} {pp : JudgedParameters K L}
theorem judged_made {h keys} : (judgedArgument T U pp).index.evaluate h = some keys ↔ ∃ a ∈ (Statements.flashProveArgument T pp.served).index.evaluate h, ∃ b ∈ (judgeArgument U pp.judge).index.evaluate h,
    keys = (([a.1.1], [a.1.2, b.1.1, b.1.2]), fun (p, q) => (((a.2 p).1, (b.2 q).1), (a.2 p).2, (b.2 q).2)) := by
  simp only [judgedArgument, DeterministicAlgorithm.evaluate_bind]
  cases (Statements.flashProveArgument T pp.served).index.evaluate h; · simp [DeterministicAlgorithm.evaluate_pure]
  simp only [DeterministicAlgorithm.evaluate_bind]
  cases (judgeArgument U pp.judge).index.evaluate h; · simp [DeterministicAlgorithm.evaluate_pure]
  exact ⟨fun e => ⟨_, rfl, _, rfl, (Option.some.inj e).symm⟩, by rintro ⟨_, ⟨⟩, _, ⟨⟩, rfl⟩; rfl⟩

abbrev Takes (U : Translator L) (pp : JudgedParameters K L) := (pp.judge.spec.onTensors U.read).Takes
/-- What a valid request gives its two parts. -/
def Parts (U : Translator L) (pp : JudgedParameters K L) (r : Statements.Request) (first second : Prop) : Prop := let y := pp.split r
  first ∧ r.bits = KL.Eval.inOrder pp.served.spec.toSpec (KL.Eval.withOuterFlag pp.served.spec.toSpec ⊥ (y.1.bits ++ [(pp.name, y.2.2)])) ∧ (Takes U pp y.2.1 → second) ∧ (¬ Takes U pp y.2.1 → y.2.2 = true)

section
variable {P : (Statements.flashProveArgument T pp.served).Provider} {Q : (judgeArgument U pp.judge).Provider}
theorem judged_prove (key s r) : (judgedProvider P Q).prove key s r = P.prove key.1 s.1 (pp.split r).1 >>= fun x =>
    if Takes U pp (pp.split r).2.1 then Q.prove key.2 s.2.2 (pp.split r).2 >>= fun y => pure ((x.1, some y.1), x.2, s.2.1, y.2) else pure ((x.1, none), x.2, s.2) := rfl
theorem judged_verify {h key C C' D D' r π σ} : let y := pp.split r
    r.bits = KL.Eval.inOrder pp.served.spec.toSpec (KL.Eval.withOuterFlag pp.served.spec.toSpec ⊥ (y.1.bits ++ [(pp.name, y.2.2)])) → ((Statements.flashProveArgument T pp.served).verify key.1 C C' y.1 π).evaluate h = true →
    (if Takes U pp y.2.1 then σ.elim (pure false) ((judgeArgument U pp.judge).verify key.2 D D' y.2) else pure y.2.2 : DeterministicAlgorithm Bool).evaluate h = true →
    ((judgedArgument T U pp).verify key [C] [C', D, D'] r (π, σ)).evaluate h = true := by
  intro y a b c
  refine (DeterministicAlgorithm.evaluate_bind ..).trans ?_
  by_cases takes : Takes U pp y.2.1
  · rw [if_pos takes] at c; refine (congrArg _ (if_pos takes)).trans ((DeterministicAlgorithm.evaluate_bind ..).trans ?_)
    exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true a, b⟩, c⟩
  · rw [if_neg takes] at c; refine (congrArg _ (if_neg takes)).trans ((DeterministicAlgorithm.evaluate_bind ..).trans ?_)
    exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true a, b⟩, c⟩
theorem judged_few {n} (a : P.QueryBound n) (b : Q.QueryBound n) : (judgedProvider P Q).QueryBound (3 * n) := by
  refine ⟨fun _ _ => bound_mono (bound_before (a.1 ..) fun _ => bound_pure ..) (by omega), fun _ _ _ => bound_mono (At.bound_bind (a.2.1 ..) fun _ => At.bound_bind (b.1 ..) fun _ => bound_before (b.2.1 ..) fun _ => bound_pure ..) (by omega),
    fun _ _ _ => bound_mono (At.bound_bind (n := n) (a.2.2 ..) fun _ => ?_) (by omega)⟩
  dsimp only; split; exacts [bound_before (b.2.2 ..) fun _ => bound_pure .., bound_pure ..]

theorem judged_complete {Ok Ok'} (a : Sure P Ok) (b : Sure Q Ok') (parts : ∀ w g u v r, P.Holds w g → Q.Holds u v →
    specRelation.IsValid pp.served.spec (P.model w) { P.constraints g with judges := [(Q.model u, Q.constraints v)] } r → Parts U pp r (Ok w g (pp.split r).1) (Ok' u v (pp.split r).2))
    (inner : ∀ g, P.constraints g = ⟨(P.constraints g).set, []⟩) : (judgedProvider P Q).Complete := by
  refine Sure.complete ?_
  rintro h _ made w ⟨g, u, v⟩ held _ m _ m'
  obtain ⟨k, mk, k', mk', rfl⟩ := judged_made.1 made
  obtain ⟨s, ms, e⟩ := mem_bind.1 m; cases mem_pure.1 e
  obtain ⟨s', ms', m'⟩ := mem_bind.1 m'
  obtain ⟨t, mt, m'⟩ := mem_bind.1 m'
  obtain ⟨t', mt', e⟩ := mem_bind.1 m'; cases mem_pure.1 e
  obtain ⟨c, d⟩ := a h k mk w g held.1 s ms s' ms'
  obtain ⟨c', d'⟩ := b h k' mk' u v held.2 t mt t' mt'
  simp only [List.forall_mem_cons] at c c' ⊢
  rw [inner g] at c
  refine ⟨⟨c.1, ?_, c.2.2.1, ?_, nofun⟩, ?_⟩
  · simp only [judgedArgument, judgedProvider, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true]; exact ⟨⟨c.2.1, c'.1⟩, c'.2.1⟩
  · simp only [judgedArgument, judgedProvider, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true]; exact ⟨⟨c.2.2.2.1, c'.2.2.1⟩, c'.2.2.2.1⟩
  rintro ⟨p, q⟩ r serves ok π m
  obtain ⟨o, bits, o', one⟩ := parts w g u v r held.1 held.2 ok
  rw [judged_prove] at m
  obtain ⟨x, mx, m⟩ := mem_bind.1 m
  obtain ⟨e, same⟩ := d p _ serves.1 o x mx
  by_cases takes : Takes U pp (pp.split r).2.1
  · rw [if_pos takes] at m
    obtain ⟨y, my, m⟩ := mem_bind.1 m; cases mem_pure.1 m
    obtain ⟨e', same'⟩ := d' q _ (serves.2 takes) (o' takes) y my
    exact ⟨judged_verify bits e (by rw [if_pos takes]; exact e'), by rw [same, same']⟩
  · rw [if_neg takes] at m
    cases mem_pure.1 m
    exact ⟨judged_verify bits e (by rw [if_neg takes]; exact one takes), by rw [same]⟩
end

variable (T U pp)
abbrev first := T.translate pp.served.description
abbrev second := U.translate pp.judge.description
abbrev firstRequest (_ : Translator K) (pp : JudgedParameters K L) (r : Statements.Request) := encode pp.served.spec.resolvedText (pp.split r).1
abbrev secondRequest (r : Statements.Request) := (pp.judge.spec.onTensors U.read).judgeRequest (pp.split r).2.1 (pp.split r).2.2.toNat
def steps : Macro ((((Commitment × Bytes) × Bytes) × (Commitment × Bytes) × Bytes) × ((Commitment × Bytes) × Bytes) × (Commitment × Bytes) × Bytes)
    ((first T pp).iop.BatchLayout × ProofRequest ⊕ (second U pp).iop.BatchLayout × ProofRequest) RequestProof
    (judgedArgument T U pp).Published ((judgedArgument T U pp).KeyName × Statements.Request) (judgedArgument T U pp).Proof where
  begin c := (([c.1.1.1], [c.1.1.2]), [c.1.2.1, c.2.1.1, c.2.2.1], [c.1.2.2, c.2.1.2, c.2.2.2])
  pass y := .inl (y.1.1, firstRequest T pp y.2) :: if Takes U pp (pp.split y.2).2.1 then [.inr (y.1.2, secondRequest U pp y.2)] else []
  answer _ _ π := (π.headD ⟨[], [], [], [], []⟩, π[1]?)
def parted (p : (first T pp).iop.BatchLayout) (q : (second U pp).iop.BatchLayout) (k : (judgedArgument T U pp).Keys) :
    Σ _ : DomainSeparators × DomainSeparators, (first T pp).iop.Keys × (second U pp).iop.Keys :=
  let key (l : List CommitKey) i := (l.getD i ⟨[], [], none, {}⟩).key
  ⟨((k.2 (p, q)).1.1.1, (k.2 (p, q)).1.2.1), ((key k.1.1 0, key k.1.2 0), fun p => ((k.2 (p, q)).1.1.2, (k.2 (p, q)).2.1.2)), (key k.1.2 1, key k.1.2 2), fun q => ((k.2 (p, q)).1.2.2, (k.2 (p, q)).2.2.2)⟩

variable {T U pp} (V V' : Tensors → Tensors → ProofRequest → Prop) (H : HonestProvers (first T pp).iop) (join : H.Tape → H.Tape → H.Tape) (own : Set (first T pp).iop.Secrets)
  (H' : HonestProvers (second U pp).iop) (join' : H'.Tape → H'.Tape → H'.Tape) (own' : Set (second U pp).iop.Secrets)
abbrev below (N : ℕ) (x : DomainSeparators × DomainSeparators) := both (lone ((first T pp).under x.1) V (H.under x.1) join own).stateful (lone ((second U pp).under x.2) V' (H'.under x.2) join' own').stateful () () N
abbrev belowIndex (x : DomainSeparators × DomainSeparators) := bothIndex (loneIndex ((first T pp).under x.1) V) (loneIndex ((second U pp).under x.2) V')
abbrev above : (judgedArgument T U pp).Provider := judgedProvider ((first T pp).provider _ _ _ H join own) ((second U pp).provider _ _ _ H' join' own')

theorem judged_hides (p q) {S c t N ε} (le : N * 2 ≤ t) (parts : ∀ w g u v r, (w, g) ∈ own → (u, v) ∈ own' → specRelation.IsValid pp.served.spec ((above H join own H' join' own').model w)
      ((above H join own H' join' own').constraints (g, u, v)) r →
      Parts U pp r (V ((first T pp).weights w) ((first T pp).safeguard g) (firstRequest T pp r)) (V' ((second U pp).weights u) ((second U pp).safeguard v) (secondRequest U pp r)))
    (z : ∀ x, HidesAfter (below V V' H join own H' join' own' N x) (S x) c (belowIndex (T := T) (U := U) (pp := pp) V V' x) t ε) :
    HidesAfter (above H join own H' join' own').stateful (Macro.simulator (fun _ => steps T U pp) S (parted T U pp p q)) c (judgedArgument T U pp).index N
      fun n m k => ε n m (k * 2) := by
  have read {h keys} (m : (judgedArgument T U pp).index.evaluate h = some keys) : ∃ x x' k k', (belowIndex (T := T) (U := U) (pp := pp) V V' (x, x')).evaluate h = some (k, k') ∧
      let a := keysOf (first T pp) _ _ _ x k; let b := keysOf (second U pp) _ _ _ x' k'
      keys = (([a.1.1], [a.1.2, b.1.1, b.1.2]), fun (p, q) => (((a.2 p).1, (b.2 q).1), (a.2 p).2, (b.2 q).2)) := by
    obtain ⟨a, ma, b, mb, rfl⟩ := judged_made.1 m
    obtain ⟨x, k, -, u, rfl⟩ := made (M := ⊤) (C := ⊤) (V := fun _ : Unit => V) () ma
    obtain ⟨x', k', -, u', rfl⟩ := made (M := ⊤) (C := ⊤) (V := fun _ : Unit => V') () mb
    exact ⟨x, x', k, k', bothIndex_iff.2 ⟨u, u'⟩, rfl⟩
  refine hides_macro (Z := fun _ => below V V' H join own H' join' own' N) (index := belowIndex V V') le (fun h keys m => ?_) fun h keys m ⟨⟨w, g, u, v⟩, held⟩ j most => ?_
  · obtain ⟨x, x', k, k', e, rfl⟩ := read m
    exact ⟨e, fun _ => z _⟩
  obtain ⟨x, x', k, k', -, rfl⟩ := read m
  refine ⟨(⟨(w, g), held.1⟩, ⟨(u, v), held.2⟩), fun _ => (), fun l ⟨⟨p, q⟩, r⟩ _ lt ok => ?_, fun h _ => acts_of (fun s t => s.1 = t.2.1 ∧ s.2.2 = t.2.2) (fun β f g e => ?_) ?_⟩
  · obtain ⟨a, -, b, -⟩ := parts w g u v r held.1 held.2 ok.2
    have few (s : Bool) : (l.flatMap (steps T U pp).pass).countP (·.isLeft == s) < N := lt_of_le_of_lt (by
      clear lt ok; induction l with
      | nil => rfl
      | cons y l ih => rw [List.flatMap_cons, List.countP_append, List.length_cons, Nat.add_comm]; refine Nat.add_le_add ih ?_; unfold steps; dsimp only; split <;> cases s <;> simp) (lt.trans_le most)
    generalize l.flatMap _ = l' at few ⊢
    unfold steps; dsimp only; split
    exacts [⟨le_rfl, ⟨few _, ok.1.1, a⟩, ⟨(List.countP_append ..).trans_lt (few false), ok.1.2 ‹_›, b ‹_›⟩, trivial⟩, ⟨by simp, ⟨few _, ok.1.1, a⟩, trivial⟩]
  · simp only [PreprocessingArgument.Provider.stateful, above, below, judgedProvider, both, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, PMF.bind_bind, PMF.pure_bind]
    exact congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg _ (funext fun c => congrArg _ (funext fun d => e (b.2, c.2, d.2) (((a.1, b.1), c.1, d.1), b.2, d.2) ⟨rfl, rfl⟩))))
  rintro l ⟨⟨p, q⟩, r⟩ ⟨⟩ ⟨_, s, _⟩ ⟨c, a, b⟩ - ⟨rfl, rfl⟩ β f g e
  by_cases takes : Takes U pp (pp.split r).2.1 <;>
    simp only [PreprocessingArgument.Provider.stateful, above, below, judged_prove, both, steps, Macro.make, takes, if_true, if_false, runAll, Sum.elim_inl, Sum.elim_inr, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure,
      PMF.bind_bind, PMF.pure_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map]
  exacts [congrArg _ (funext fun _ => congrArg _ (funext fun _ => e _ _ _ ⟨rfl, rfl⟩)), congrArg _ (funext fun _ => e _ _ _ ⟨rfl, rfl⟩)]

end Proofs.Pair
