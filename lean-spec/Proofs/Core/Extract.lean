-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Bridge
import Proofs.Framing.Sound
import Proofs.Iop.Many

open scoped Proofs.Conditions

/-! The extractors for specs: what any picked files of any description of the spec give. -/

noncomputable section
open scoped Classical
set_option maxRecDepth 20000
namespace Proofs.Core
open Statements Proofs.Front Proofs.Picked

/-- Picked files hold a length variant of a description of the spec. -/
def Within (V : ParsedVerifierDescription) (x : KL.Final.Picked) : Prop := ∃ i, x.setup = V.rooms.setup i

def GivesModel (C : Commitment) (Q : Trace) (W : Tensors) : Prop :=
  ∃ V x w, Within V x ∧ arrayOf w.1 ∈ rows x C Q ∧ W = Front.weightsOf V w
def GivesSafeguard (C : Commitment) (Q : Trace) (G : Tensors) : Prop :=
  ∃ V x g, Within V x ∧ (∃ t ∈ x.safeguard C Q, t.1 = arrayOf g.1) ∧ G = safeguardOf V g

def modelExtractor : TensorExtractor := fun C Q => chosen (GivesModel C Q)
def safeguardExtractor : TensorExtractor := fun C Q => chosen (GivesSafeguard C Q)

variable {s s' : SpecOnTensors} {C : Commitment} {Q : Trace}

theorem GivesModel.one {W W'} (a : GivesModel C Q W) (b : GivesModel C Q W') : W = W' := by
  obtain ⟨V, x, w, ⟨i, e⟩, m, rfl⟩ := a
  obtain ⟨V', x', w', ⟨i', e'⟩, m', rfl⟩ := b
  obtain ⟨-, read, same⟩ := rows_agree m m'
  rw [e, e'] at read
  replace read : readingOf V 0 false = readingOf V' 0 false := (V.valid.alike i).reading.symm.trans (read.trans (V'.valid.alike i').reading)
  exact congr (of_reading read).2 same

theorem GivesSafeguard.one {G G'} (a : GivesSafeguard C Q G) (b : GivesSafeguard C Q G') : G = G' := by
  obtain ⟨V, x, g, ⟨i, e⟩, ⟨t, m, u⟩, rfl⟩ := a
  obtain ⟨V', x', g', ⟨i', e'⟩, ⟨t', m', u'⟩, rfl⟩ := b
  have read := (same_guard m m').2.1
  rw [e, e'] at read
  obtain ⟨manner, laid⟩ := of_guard_reading read
  have l (V : ParsedVerifierDescription) (i) : (V.rooms.setup i).layout.laid = (V.contents 0).layout.laid := congrArg (·.laid) (V.valid.alike i).layout
  rw [l, l] at laid
  exact congr laid (u.symm.trans ((one_safeguard m m').trans u'))

theorem chosen_iff {α : Type} {c : α → Prop} (one : ∀ a b, c a → c b → a = b) {a} : a ∈ chosen c ↔ c a :=
  ⟨chosen_spec, fun k => by
    have found : ∃ a, c a := ⟨a, k⟩
    unfold chosen; rw [dif_pos found]; exact congrArg some (one _ _ found.choose_spec k)⟩

theorem mem_model {W} : W ∈ modelExtractor C Q ↔ GivesModel C Q W := chosen_iff fun _ _ a b => a.one b
theorem mem_safeguard {G} : G ∈ safeguardExtractor C Q ↔ GivesSafeguard C Q G := chosen_iff fun _ _ a b => a.one b

section
variable {par V} (fits : Says s par V) {x : KL.Final.Picked} {i} (e : x.setup = V.rooms.setup i)
include fits e

theorem model_of {v} (m : v ∈ x.weights C Q) : ∃ w : V.iop.Weights, v.1 = arrayOf w.1 ∧ Front.weightsOf V w ∈ modelExtractor C Q := by
  obtain ⟨w, same⟩ : ∃ w : V.iop.Weights, v.1 = arrayOf w.1 := by
    obtain ⟨v, rfl⟩ := (weightsIn x).surjective v
    have key (S : KL.Final.Setup) (e : S = V.rooms.setup i) (v : S.Weights) : ∃ w : V.iop.Weights, v.1 = arrayOf w.1 := by
      subst e; exact ⟨_, (V.arrayOf_weightsOf ((Iop.weightsAt V i).symm v)).symm⟩
    exact key _ e v
  exact ⟨w, same, mem_model.2 ⟨V, x, w, ⟨i, e⟩, same ▸ mem_rows.2 m, rfl⟩⟩

theorem safeguard_of {t} (m : t ∈ x.safeguard C Q) : ∃ g : V.iop.Safeguard, t.1 = arrayOf g.1 ∧ safeguardOf V g ∈ safeguardExtractor C Q :=
  let ⟨g, _, same⟩ := Framing.guardOf_eq e m
  ⟨g, same, mem_safeguard.2 ⟨V, x, g, ⟨i, e⟩, ⟨t, m, same⟩, rfl⟩⟩

theorem meets_of {v} (m : v ∈ x.weights C Q) {r : ProofRequest} (listed : s.Permits r) (valid : x.files.ValidOutput v (r.score :: r.prompt) r.output) :
    s.WellFormed r (par.longest i) ∧ ∃ w, Front.weightsOf V w ∈ modelExtractor C Q ∧ s.MeetsScore (Front.weightsOf V w) r := by
  obtain ⟨w, same, found⟩ := model_of fits e m
  have key (S : KL.Final.Setup) (e : S = V.rooms.setup i) (a : S.Weights) (same : a.1 = arrayOf w.1) {x y} (valid : S.ValidOutput a x y) :
      (V.parameters i).WellFormed x y ∧ V.iop.ValidOutput w x y := by
    subst e
    obtain ⟨a, rfl⟩ := (Iop.weightsAt V i).surjective a
    exact ((V.full_outputsAgree.validOutput_room (w := w) (v := a) same i x y).1 valid).imp_left (V.full_outputsAgree.wellFormed_room i x y).2
  obtain ⟨v, rfl⟩ := (weightsIn x).surjective v
  rw [valid_in] at valid
  obtain ⟨a, b⟩ := key x.setup e v same valid
  exact ⟨(fits.takes i r).2 ⟨Nat.succ_pos _, a.2⟩, w, found, ((fits.meets w r).2 ⟨listed, b⟩).1⟩

/-- What is true of picked files holds for the spec. -/
theorem holds_of {C' v t} (m : v ∈ x.weights C Q) (m' : t ∈ x.safeguard C' Q) {r : ProofRequest} (listed : s.Permits r) (valid : x.files.ValidOutput v (r.score :: r.prompt) r.output)
    (right : x.files.IsVerdict v t (r.score :: r.prompt) r.output r.bits) :
    ∃ W ∈ modelExtractor C Q, ∃ g, safeguardOf V g ∈ safeguardExtractor C' Q ∧ SpecOnTensors.Holds s W (safeguardOf V g) r := by
  obtain ⟨w, same, found⟩ := model_of fits e m
  obtain ⟨g, same', found'⟩ := safeguard_of fits e m'
  let p : V.iop.BatchLayout := ⟨i, (V.placeEquiv i).symm (KL.Final.Proof.facts (V.rooms.setup i)).2.1.some⟩
  refine ⟨_, found, _, found', fits.model w, fits.constraints g, ((fits.valid p w g r).2 ⟨(fits.lists p r).2 listed, ?_⟩).1⟩
  have key (S : KL.Final.Setup) (e : S = V.rooms.setup i) (a : S.Weights) (b : S.Safeguard) (same : a.1 = arrayOf w.1) (same' : b.1 = arrayOf g.1) {x y n}
      (valid : S.ValidOutput a x y) (right : S.IsVerdict a b x y n) : V.iop.ValidOutput w x y ∧ n = V.iop.bits p w g x y := by
    subst e
    obtain ⟨a, rfl⟩ := (Iop.weightsAt V i).surjective a
    obtain ⟨takes, valid⟩ := (V.full_outputsAgree.validOutput_room (w := w) (v := a) same i x y).1 valid
    exact ⟨valid, (V.full_verdictsAgree.isVerdict p w g _ b same same' x y (takes.2.2.more (KL.Final.Proof.facts (V.rooms.setup i)).2.2.2.1.2.1) _).1 right⟩
  obtain ⟨v, rfl⟩ := (weightsIn x).surjective v
  obtain ⟨t, rfl⟩ := (safeguardIn x).surjective t
  rw [verdict_in] at right; rw [valid_in] at valid
  exact key x.setup e v t same same' valid right
end

variable {files : VerifierDescription} {V : ParsedVerifierDescription} (c : Chosen files V) (y : DomainSeparators) (i : Fin (V.last + 1))

include c in
theorem Chosen.read : let raw := files.raw (.ofNat _ i); ∃ pin tokens, (V.rooms.setup i).Read pin raw.texts raw.statement tokens := by
  have k := (c.is.2 (.ofNat _ i)).1
  have : Fin.ofNat (V.last + 1) (Fin.ofNat (files.last + 1) i).1 = i := by
    have := i.2; rw [← c.is.1]; simp
  rw [this] at k
  exact ⟨_, _, k⟩

/-- A length variant with its labels, as the implementation's picked files. -/
def Chosen.picked : KL.Final.Picked := let raw := files.raw (.ofNat _ i)
  ⟨V.rooms.setup i, raw.texts, raw.statement, c.read i, y.label, y.label', y.proofLabel, y.proofLabel', y.batchLabel i, y.specDigest i, y.indexLabel i, y.commitIndexLabels⟩

theorem Chosen.checkLabels_src : (checkSeparators files y i).toSrc = if (V.iopWith y).IndicesApart then KL.Final.Once.tie (c.picked y i) else .done false := by
  unfold checkSeparators; rw [KL.Final.shut_cond]; rw [show chosen _ = some V from c]
  simp only [Nat.le_of_lt_succ i.2, true_and, Fin.ofNat_val_eq_self]
  split; swap; · rfl
  obtain ⟨_, _, r⟩ := c.read i
  rw [show Option.map (partTitle (V.contents i) true) _ = (c.picked y i).part from (part_eq r).symm, show Option.map (partTitle (V.contents i) false) _ = (c.picked y i).modelPart from (modelPart_eq r).symm]
  obtain ⟨_, _, _, _, _, _, _, _ | _⟩ := y <;> exact run_toSrc _

theorem Chosen.passes {y} {i : Fin (V.last + 1)} {h} (yes : (checkSeparators files y i.1).evaluate h = true) : (V.iopWith y).IndicesApart ∧ (KL.Final.Once.tie (c.picked y i)).evaluate h = true := by
  rw [← DeterministicAlgorithm.evaluate_toSrc, c.checkLabels_src] at yes
  split at yes; exacts [⟨‹_›, yes⟩, nomatch yes]

theorem Chosen.formed (apart : (V.iopWith y).IndicesApart) : (c.picked y i).files.FormedOnce ∧ (c.picked y i).files.Unlisted := by
  let x := c.picked y i
  have k := keyed_in V i x rfl
  refine ⟨⟨k.1, formed_in _ (V.formedOnce i).2.1, ?_⟩, k.2⟩
  let p : V.iop.BatchLayout := ⟨i, (V.placeEquiv i).symm (KL.Final.Proof.facts (V.rooms.setup i)).2.1.some⟩
  obtain ⟨a, b, d⟩ := indices_at V p x rfl (D := (y.batchLabel ·.1)) (I := y.indexLabel) rfl
  have m := apart.2 _ (List.mem_of_getElem? a)
  refine ⟨fun has => apart.1 _ (b.trans (if_pos (has _))) _ (d.trans (if_pos (has _))), fun g has => ?_⟩
  cases g; exacts [m.1 _ (b.trans (if_pos has)), m.2 _ (d.trans (if_pos has))]

theorem Chosen.outers (p : V.iop.BatchLayout) : let x := c.picked y p.1
    (V.iopWith y).Outers p (placesIn x (V.placeEquiv p.1 p.2)) x.files.tagged x.files.outer := outers_at V p rfl rfl

end Proofs.Core
