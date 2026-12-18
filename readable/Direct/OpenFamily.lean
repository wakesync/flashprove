-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A set of keys for any one function. -/
import Direct.RoomMade
import Direct.Roster
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Says Direct Roll
/-- **A set of keys**, each with its job and meaning. -/
structure OpenFamily extends Roster where
  (format shape : Blocks.Rows → Prop) (job : Fin (last + 1) → Key → Labels → Roll.Job × Meaning)
  (ready : ∀ i, (room i).Ready) (akin : ∀ i, (room i).Akin (room 0))
  tied : ∀ i files passes K, let r := room i; key r.inputs passes = .ok K → K.tested r.inputs most places (i = 0) →
    ∀ H A, tied (K.listing.papers (r.labels files K.listing) H A) r.setup
namespace OpenFamily
/-- What runs of the text show. -/
class Expands (F : OpenFamily) : Prop where
  keys : ∀ i passes, ∃ K, key (F.room i).inputs passes = .ok K ∧ K.tested (F.room i).inputs F.most F.places (i = 0)
theorem expands (F : OpenFamily) [x : F.Expands] : type_of% x.keys := x.keys
variable (F : OpenFamily) [F.Expands] (files : ℕ → ByteArray) (i : Fin (F.last + 1))
def key : Key := (F.expands i (Program.compiles files)).choose
abbrev labels : Labels := (F.room i).labels files (F.key files i).listing
abbrev work := F.job i (F.key files i).listing (F.labels files i)
theorem tested : (F.key files i).tested (F.room i).inputs F.most F.places (i = 0) := (F.expands i _).choose_spec.2
theorem made : (F.room i).inputs.Made (Program.compiles files) (F.key files i) (F.labels files i) (F.room i).setup :=
  have ⟨e, t⟩ := (F.expands i _).choose_spec; Room.made (F.ready i) e t (F.tied i files _ _ e t) (F.apart i).1
/-- What each key owes. -/
def Done : Prop := ∀ i, let y := F.work files i; let v := F.variant files i (F.key files i).listing y.1 y.2
  (y.2.Format = F.format ∧ y.2.Shaped = F.shape) ∧ (Snug (v.key.slim v.labels) v.layout ∧ v.files.functions.length = 1) ∧
  v.Tied (F.stated i) (F.room i).text ∧ v.Sealed ∧
  ∃ X, v.Plans X (F.restricted i) ∧ v.key.Voiced (F.room i).inputs v.labels v.layout y.1 y.2 X
variable {F files}
/-- **The set's keys**, at any files. -/
def Done.built (d : F.Done files) (certs : Certificates) : F.Built files :=
  have k := F.made files; have p i := (d i).2.2.2.2.choose_spec
  { key i := (F.key files i).listing, job i := (F.work files i).1, meaning i := (F.work files i).2
    plans i := (d i).2.2.2.2.choose, certs, expands i := (congrArg _ (F.expands i _).choose_spec.1).trans (congrArg _ (Room.shown_seated (F.ready i).1))
    counts i := by simpa using! (of_decide_eq_true (F.tested files i)).2.1
    tied i := (d i).2.2.1, valid i := (d i).2.2.2.1, formed i := ⟨(k i).formed, (d i).2.1⟩, served i := (p i).1
    speaks i := (p i).2.1, signed i := (p i).2.2
    alike i := (F.akin i).alike ⟨(d i).1.1.trans (d 0).1.1.symm, (d i).1.2.trans (d 0).1.2.symm⟩ (k i) (k 0) (Eq.refl files)
      fun a b => (F.akin i).named a b (F.akin i).once.2 }
/-- Equal rooms with equal jobs give equal keys. -/
theorem Done.variant_eq {F' : OpenFamily} [F'.Expands] (d : F.Done files) (d' : F'.Done files) (certs) {i j} (e : F.room i = F'.room j ∧ F.job i = F'.job j ∧ F.further = F'.further) :
    (d.built certs).variant files i = (d'.built certs).variant files j := by
  have k : F.key files i = F'.key files j := Except.ok.inj ((F.expands i _).choose_spec.1.symm.trans (e.1 ▸ (F'.expands j _).choose_spec.1))
  simp only [built, Roster.Parts.variant, Roster.variant, work, labels, k, e]
/-- The first keys of a set, none restricted. -/
def first (F : OpenFamily) {last} (le : last + 1 ≤ F.last + 1) (entries : ∀ k, k ∈ (F.parameters.value.field "keys").items ↔ ∃ i, F.entry (.castLE le i) = k) : OpenFamily :=
  { F with
    last, entries, few := (Nat.le_of_succ_le_succ le).trans_lt F.few, room i := F.room (i.castLE le), entry i := F.entry (i.castLE le), restricted _ := false
    apart i := (F.apart _).imp_right fun k j e => Fin.castLE_injective le (k _ e), job i := F.job (i.castLE le), ready _ := F.ready _, akin _ := F.akin _
    tied i files passes K e t := F.tied _ files passes K e ((decide_eq_decide.2 ((Fin.castLE_injective le).eq_iff (b := 0)).symm : decide (i = 0) = decide (i.castLE le = 0)) ▸ t) }
end OpenFamily
end Readable
