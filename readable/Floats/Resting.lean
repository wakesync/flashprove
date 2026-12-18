-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The states of a batch in bf16 between stages, for soundness. -/
import Floats.StageTwins
import Direct.RunStage
import Direct.StageBare
noncomputable section
open scoped Classical
namespace Readable.Direct
open Stand List
variable [Setting]
def _root_.Readable.Floats.V.rooted (s : Floats.V) : List Page.V := s.waiting ++ s.gathered
/-- The state with other links and more numbers. -/
abbrev All.more (w : All) (links : List Atom.V) (n : ℕ) : All := (w.1, w.2.b, { w.2.d with links }, w.2.i, w.2.o,
    { w.2.s with count := n })
/-- The pages have other numbers than those in lo. -/
structure Paged (lo : ℕ → Prop) (s : Floats.V) (γ : Ghost) (w : All) : Prop where
  newest : ∀ x ∈ s.newest, x.Made ∧ KL.largePrime x.modulus
  made : ∀ x ∈ s.rooted, x.Made ∧ ¬lo x.table.id ∧ x.table.id ≺ γ.base
  rooted : ∀ x ∈ s.rooted, Table.asHashed.V x.table ∈ w.2.b.hashed ∧ γ.θ x.table.id = x.table.under γ.Ω
  tested : ∀ x ∈ s.waiting, x.Tested (γ.θ x.table.id)
/-- The riders read tables and fixed secrets. -/
def Ridden (l : List Ride) (s : State) : Prop :=
  ∃ old, (∀ y ∈ l, ∃ ids, y.Fit old ids) ∧ ∀ x ∈ old, s.Fixed x.key ∧ Even x.key
/-- Further arrays under root C. -/
def Further {α} (more : List (ℕ × α)) (l : List SecretV) : Prop := Forall₂ (fun n x => x.entry = id ∧ Even x.key ∧
    x.shape = [n.1]) more l
def Provided (γ : Ghost) (d : Descent.V) (w : All) : Prop := ∀ n, ∀ q ∈ d.commitments n, Serves' (γ.θ n) q γ.μ γ.Ω w.2
/-- **Between stages.** The function has the numbers in lo. The claim reads only K and pages. -/
structure AtRest (lo : ℕ → Prop) (K : ℕ → Prop) (γ : Ghost) (s : Floats.V) (d : Descent.V) (w : All) : Prop where
  (fine : γ.Fine w) (between : Between γ w) (paged : Paged lo s γ w) (riders : s.riders = [])
  (low : ∀ i, lo i → i ≺ γ.base) (hard : ∀ i, K i → lo i) (terms : d.Fine) (alone : d.shared = [])
  (served : Provided γ d w) (weights : ∀ n, (d.commitments n).isSome → K n)
  reads : ∀ t ∈ d.waiting ++ d.large, ∀ f ∈ t.factors, ∀ i ∈ f.1.reads, K i
  rows : ∀ i, i ≺ γ.base → ∀ y, w.1.Has i y → K i ∨ ∃ x ∈ s.rooted, x.table.id = i
  carried : ∀ y ∈ s.carried, y.Fine ∧ w.2.s.Fixed (Number.words.V y.number cardCount).key
/-- What the caller of a stage owes on its tables and their references. -/
structure Refs (K : ℕ → Prop) (γ : Ghost) (w : All) (tables laid : List Table.V) (ref : Hashes → Tabs F) : Prop where
  (plain : ∀ t ∈ tables, t.Plain ∧ t.id ≺ γ.base ∧ (K t.id → t.hashed)) (laid : ∀ t ∈ laid, t.paged = none)
  refs : ∀ Ω : Hashes, (∀ h ∈ w.2.b.hashed, Ω.bits h = γ.Ω.bits h) → (∀ t ∈ tables, t.Refers Ω (ref Ω)) ∧ ∀ i, K i →
      ref Ω i = γ.θ i
/-- Root A has led from γ to γ'. -/
structure Switched (lo : ℕ → Prop) (γ : Ghost) (w : All) (tables laid : List Table.V) (ref : Hashes → Tabs F) (γ' : Ghost)
    (w' : All) : Prop where
  (past : w.2.Past γ.μ γ.Ω γ'.μ γ'.Ω w'.2) (laid : ∀ t ∈ laid, Table.asHashed.V t ∈ w'.2.b.hashed)
  refs : ∀ i, lo i → γ'.ref i = ref γ'.Ω i ∧ ((∀ t ∈ tables, t.id ≠ i) → γ'.θ i = ref γ'.Ω i)
/-- What a true claim behind root A gives. -/
structure Back (γ : Ghost) (r : F) (w : All) (tables : List Table.V) (ref θ : Tabs F) : Prop where
  clean : ∀ t ∈ tables ++ w.1.copies.map (·.pieces), t.Clean θ ∧ ∀ l, Bit (θ t.id l)
  hashed : ∀ t ∈ tables, t.hashed → θ t.id = ref t.id
  holds : (∀ y ∈ w.1.copies, y.source.isSome → y.Is w.last θ γ.ref) → γ.Holds w r

/-- Tables as bits, and weights as numbers. -/
def bitsOnly (θ : Tabs F) : Tabs F := fun i l => if l.length = 5 ∧ θ i l ≠ 1 then 0 else θ i l
def up (named : List Dy.Atom.V) (θ : Tabs F) : Tabs Dya := exactly named (bitsOnly θ)
def Limbed (named : List Dy.Atom.V) (θ : Tabs F) : Prop := ∀ w ∈ weightsOf named, ∀ n, if w.2.2 = 0
  then ∀ l < 4, |(θ w.1 [w.2.1, n, l]).valMinAbs| ≤ 2 ^ 71
  else (w.1, w.2.1, 0) ∉ weightsOf named ∧ |(θ w.1 [w.2.1, n]).valMinAbs| ≤ 128 * 257
/-- The carried numbers are right. -/
def _root_.Readable.Floats.V.Owes (s : Floats.V) (Θ : Tabs Dya) (μ : Meanings) : Prop :=
  ∀ y ∈ s.carried, y.number.Ranged μ ∧ y.Right Θ (numbersOf μ)
structure _root_.Readable.Due.V.Fine (x : Due.V) (lo : ℕ → Prop) (d : Descent.V) (w : All) : Prop where
  (held : x.held = []) (rules : ∀ a ∈ x.rules, a.Sound) (copies : x.copies ⊆ w.1.copies.map (·.pieces.id))
  inputs : ∀ masks returned queries, Masking masks → (∀ y ∈ returned, y.Fine) → (∀ q ∈ queries, q.Ok) →
    (∀ k : ℕ, ∀ q ∈ w.2.d.queries[k]?, ∃ l, queries[k]? = some { q with onCopies := l }) →
        LateInputs masks x.exact x.named returned queries
  stays : ∀ i, x.stays i ∨ (d.commitments i).isSome → lo i ∧ ∀ t ∈ x.closing, t.id ≠ i
variable {lo : ℕ → Prop} {K : ℕ → Prop} {γ : Ghost} {s : Floats.V} {d : Descent.V} {w : All}
/-- New numbers are the function's. -/
theorem AtRest.more [Unclassed] (h : AtRest lo K γ s d w) {n links} (le : w.2.s.count ≤ n) (ok : QueryState.V.Ok { w.2.d with links })
    (sub : w.2.d.links ⊆ links) :
    let w' : All := (w.1, w.2.b, { w.2.d with links }, w.2.i, w.2.o, { w.2.s with count := n }); let γ' := γ.grow (Set.Ico w.2.s.count n)
    AtRest lo K γ' s d w' ∧ w.2.Later γ.μ γ.Ω γ.μ γ.Ω w'.2 ∧ ∀ r, γ'.Holds w' r → γ.Holds w r := by
  intro w' γ'
  have step r : γ.Step w r γ w' r := have k := h.fine.gains (h.fine.low.o.state.1.more le) r
    (k.trans (k.fine.stepLow (r := r) (r' := r) (P := True) (v := w'.2)
      { Low.Later.refl with links := sub } rfl { k.fine.low with d := ⟨ok, k.fine.low.d.2⟩ } (⟨·, trivial⟩))).cast
          (add_zero r).symm rfl And.left
  have l := (step 0).later; have old := h.between.old (N := Set.Ico w.2.s.count n) fun _ => And.left
  exact ⟨{ h with
    fine := (step 0).fine.grow fun _ => And.right, between := (h.between.later h.fine l fun _ y m => .inr ⟨y, m⟩).grow old
    paged := { h.paged with made x m := (h.paged.made x m).imp_right (.imp_right .inl) }, low i m := .inl (h.low i m)
    served n q m := (h.served n q m).past l.low.past, carried y m := (h.carried y m).imp_right fun a => (l.low.keeps _ a).1
    rows i b y m := h.rows i (b.elim id fun b => (h.between.rows i y m).resolve_right fun ⟨Y, u, e⟩ => old.1 Y u (e ▸ b)) y m },
    l.low, fun r a => ((step r).holds a).1⟩
theorem Paged.later (h : Paged lo s γ w) {γ' w'} (l : w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2) (θ : γ'.θ = γ.θ)
    (base : γ'.base = γ.base) : Paged lo s γ' w' :=
  ⟨h.newest, base ▸ h.made, fun x m => let ⟨a, b⟩ := h.rooted x m; (l.hashed _ a).imp_right fun e => by
    rw [θ, b, under_congr (Hashes.bits_congr e)], θ ▸ h.tested⟩
theorem Provided.later (h : Provided γ d w) {γ' w'} (l : γ.Later w γ' w') : Provided γ' d w' := fun n q m => l.same.1 ▸
    (h n q m).past l.low.past
end Readable.Direct
