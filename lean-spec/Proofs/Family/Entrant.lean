-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Certified.Valid
import Direct.LinkedSharing
import Direct.LinkedTwins
import Proofs.Family.Multiples

/-! What a set owes for its name, alone and beside the sets on the same weights. -/
noncomputable section
namespace Readable
open KL Proofs.Multiples
/-- A set's numbers: its own, those of its commitments and of the safeguard's programs. -/
structure Ticket where
  (seat weights safeguard program : ℕ)
deriving DecidableEq
def Ticket.number (s : Ticket) (g : Bool) : ℕ := bif g then s.safeguard else s.weights
def Ticket.programs (s : Ticket) (g : Bool) : ℕ := bif g then s.program else s.weights
/-- What all sets on one commitment to weights have. -/
structure Pooled where
  (mark : List UInt8) (sizes : Bool → List ℕ) (root : Rooted) (proofs : ℕ)
structure Entrant extends Roster, Ticket, Pooled where
  Runs : Prop
  built : Runs → ∀ files, toRoster.Built files
  slots : ℕ
  marked : Says.digest (Dsl.tag ++ Dsl.commitmentText parameters.value).toUTF8.toList = mark ∧ ∀ g, (room 0).inputs.Sized g (sizes g)
  rooted : ∀ i, (room i).root = some root
  formed : ∀ x files, let b := built x files
    (b.suite.Quiet ∧ (b.key 0).slots = slots) ∧ Lines b.closed ∧ ∀ i, (room i).twinning files = (room 0).twinning files
namespace Entrant
variable (a b : Entrant)
def card : Card := ⟨a.seat, a.mark, a.sizes, a.programs, a.number⟩
/-- Both sets begin with the same keys. -/
def Repeats : Prop := ∀ x y files i j, i.1 = j.1 → (a.built x files).variant files i = (b.built y files).variant files j
/-- **Two sets on the same weights.** -/
structure Kin : Prop where
  common : a.toPooled = b.toPooled ∧ (a.room 0).RootedLike (b.room 0)
  same : let x := (a.room 0).inputs; let y := (b.room 0).inputs; x.Same y false ∧ x.bare false ∧ y.bare false
  named : ∀ g, a.number g = b.number g → (a.room 0).Names (b.room 0) g ∧ (∀ x y files, (a.built x files).rule g = (b.built y files).rule g) ∧
    a.spec.part (bif g then .constraints else .model) = b.spec.part (bif g then .constraints else .model)
  guarded : a.safeguard = b.safeguard → a.guarded = b.guarded
/-- What the safeguard's programs read. -/
def guardKey := let x := (a.room 0).inputs; (@guardReads x.outline.once, x.guardFile, x.choices "guard", x.choices "guard-link")
theorem same_guard (e : a.guardKey = b.guardKey) : (a.room 0).inputs.Same (b.room 0).inputs true := Inputs.same_guard (congrArg (·.1) e) (congrArg (·.2) e)
end Entrant
/-- The first entry is a step: it may be 0 or 1, and is small. -/
theorem corner [Outline] (fit : guardFits) : Cornered (fun s => RowsFit (rawAt s 0) (rawAt s 1)) := fun s h => by
  obtain ⟨_, _, _, -, -, ⟨-, -, -, p, q⟩, -⟩ := guard_form fit
  have some := Nat.pos_of_mul_pos_right (p.trans_le q)
  have words x : rawAt (Function.update s [0, 0] x) 1 = rawAt s 1 := funext fun n => Function.update_of_ne (fun e => by
    simp [rows_eq fit, Kept.entry, entryOf, cellOf] at e
    obtain ⟨-, a, b⟩ := e; rcases b with b | b
    all_goals exact some.ne' (Nat.eq_zero_of_add_eq_zero_right (by first | rwa [Nat.mod_eq_of_lt b] at a | rwa [b, Nat.mod_zero] at a))) ..
  refine ⟨fun b => ⟨fun n m => ?_, words _ ▸ h.2, words _ ▸ h.3, words _ ▸ h.4⟩, fun e => ?_⟩
  · rw [rawAt, Function.update_apply]; split; exacts [⟨b.toNat, by omega, by have := b.toNat_le; omega, (Int.cast_natCast _).symm⟩, h.1 n m]
  · have z : rawAt s 0 0 = (2 ^ 100 : ℤ) := (congrArg s (by simp [rows_eq fit, Kept.entry, entryOf, cellOf])).trans (e.trans (by norm_cast))
    exact absurd ((Direct.Once.among_small (x := 2 ^ 100) (by decide) (by decide) (by decide)).1 (z ▸ h.1 0 (by omega) :)).2 (by decide)
/-- Texts of one commitment name the secrets alike. -/
theorem Roster.texts {S S' : Roster} {v} (g : Bool) (h : ∀ F ∈ [S, S'], Dsl.Inputs.whole ⟨F.spec.toSpec, F.parameters.value, F.entry 0, [], F.spec.contents⟩ (F.room 0).text ∧
    (Dsl.atKey F.parameters.value (F.entry 0)).fields.lookup "commitment" = some v)
    (s : S.spec.families = S'.spec.families ∧ S.spec.modelAlone = S'.spec.modelAlone ∧ S.spec.contents = S'.spec.contents ∧ (g → S.spec.blocks = S'.spec.blocks)) :
    (let parts t := (Dsl.modelText t, bif g then Dsl.guardText t else "", (Dsl.readKey t).toOption.elim "" (Dsl.commitmentText ·.2.1)); parts (S.room 0).text = parts (S'.room 0).text) ∧
    S.spec.part (bif g then .constraints else .model) = S'.spec.part (bif g then .constraints else .model) := by
  obtain ⟨b, c⟩ := h _ (.head _); obtain ⟨b', c'⟩ := h _ (.tail _ (.head _)); replace b := Dsl.readKey_keyText (Dsl.ok_of b.1); replace b' := Dsl.readKey_keyText (Dsl.ok_of b'.1)
  constructor
  · simp only [Dsl.modelText_key b, Dsl.modelText_key b', Dsl.guardText_key b, Dsl.guardText_key b', b, b', Except.toOption, Option.elim, Dsl.commitmentText, Dsl.Value.field.eq_1, c, c', s.2.1]
    cases g; exacts [rfl, by simp only [Dsl.Spec.guardText, Dsl.Spec.inner, s.2.2.2 rfl]]
  · cases g; exacts [by simp only [cond, Statements.Spec.part, s.1, s.2.1, s.2.2.1], by simp only [cond, Statements.Spec.part, Dsl.Spec.inner, s.1, s.2.1, s.2.2.1, s.2.2.2 rfl]]
namespace Family
variable (F : Family)
theorem lines [F.Expands] (files) : Lines (F.built files certificates).closed := by
  obtain ⟨k, c⟩ := F.keyed files 0; obtain ⟨M, m, -⟩ := (Option.any_eq_true ..).1 k.fits
  refine fun l => Bool.rec (bitten _ l ⟨show (F.room 0).inputs.lineup matches .ten _ | .every .. by revert m; unfold Inputs.model; cases (F.room 0).inputs.lineup <;> simp, ?_⟩) (guards _ l ?_); swap
  · have e : ((F.built files certificates).closed.V.rooms.setup 0).meaning.Shaped = inShape := by
      rw [← (k.meant m c).2.2]; show ((F.built files certificates).variant files 0).files.meaning.Shaped = _
      simp only [Roster.Parts.variant, Final.PublicFiles.meaning, Key.files, Key.meant]; cases F.further <;> rfl
    have f := k.fits; rw [Inputs.fits, m] at f
    rw [e]; simpa only [inShape_iff] using corner (of_decide_eq_true f).1.2
  have one (x : Spot) a b : linear (x.entry a b) := by unfold Spot.entry Spot.term linear; dsimp only; split <;> rfl
  show ∀ x ∈ (F.room 0).setup.toLayout.laid.headD [], _
  rw [(k.meant m c).1]
  exact List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ => one .., List.forall_mem_map.2 fun _ _ => one ..⟩
/-- **A set in integers.** -/
def entrant (s : Ticket) (c : Pooled) (marked : Says.digest (Dsl.tag ++ Dsl.commitmentText F.parameters.value).toUTF8.toList = c.mark ∧ ∀ g, (F.room 0).inputs.Sized g (c.sizes g))
    (root : (F.room 0).root = some c.root) (roots : ∀ i, (F.room i).root = (F.room 0).root ∧ ∀ a ∈ ["twin", "root", "root-link"], (F.room i).inputs.choices a = (F.room 0).inputs.choices a) : Entrant :=
  { F.toRoster, s, c with
    Runs := F.Expands, built _ files := F.built files certificates, slots := _, marked, rooted i := (roots i).1.trans root
    formed _ files := ⟨F.quiet _, F.lines files, fun i => (roots i).elim ((F.built files certificates).twinning (F.inputs i).1 (F.inputs 0).1 (F.like i))⟩ }
end Family
end Readable
