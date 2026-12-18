-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A set of keys for a function in integers. -/
import Direct.RoomKey
import Direct.OneKey
import Direct.Roster
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Says Direct Roll
abbrev Variant.job (v : Variant) (S : Ends.Model × Ends.Honesty) (X : Option Further) : Roll.Job :=
  X.elim (v.key.job v.labels v.layout S.1 S.2) (v.key.toldJob v.labels v.layout S.1 S.2)
def Variant.Done (v : Variant) (x : Inputs) (S : Ends.Model × Ends.Honesty) (Z : Option Further) (d : Dsl.Inputs) (text : String) : Prop := ((Snug (v.key.slim v.labels) v.layout ∧ Single v.layout S.1 S.2) ∧ v.Tied d text) ∧
  (v.Valid ∧ (v.kept.sealed []).isSome ∧ v.files.RowsApart) ∧ ∃ P, (v.key.Lends v.labels v.picks v.asides P ∧ ∀ X ∈ [P, Statements.withCommonTape P], Key.Served v.files.schedules X ∧ v.Planned X) ∧
    v.key.Voiced x v.labels v.layout (v.job S Z) (v.key.meant v.labels v.layout Z) P
theorem Inputs.Keyed.done {x : Inputs} {K N L S Y X d text} (k : x.Keyed (Program.compiles (Labels.files N)) K N L) (c : K.listing.Constants N L S Y X d text)
    (u : X.elim (x.unshown = []) x.Hushes) (certs : Certificates) (n : K.Numbers) : (K.listing.under N L S Y X text).Done x (S, Y) X d text := by
  have p := plain_of k.fits; cases X
  exacts [⟨⟨⟨c.1.1, c.1.2.1⟩, c.2.2.2.2.2.2.2⟩, stock_key p k c certs n u⟩, ⟨⟨⟨c.1.1, c.1.2.1⟩, c.2.2.2.2⟩, told_key p k c u certs n⟩]
/-- **All that a set owes**: closed tests. -/
structure Family extends Roster where
  (ends : Fin (last + 1) → Ends.Model × Ends.Honesty) (whole : restricted = fun _ => false)
  inputs : ∀ i, let x := (room i).inputs; x.fits ∧ further.elim (x.unshown = []) x.Hushes
  like : ∀ i, (room i).Like (room 0)
  constants : ∀ i files passes K, let r := room i; let N := r.labels files K.listing; key r.inputs passes = .ok K → K.tested r.inputs most places (i = 0) →
    (∀ H A, tied (K.listing.papers N H A) r.setup) ∧ (r.inputs.Keyed passes K N r.setup →
      K.listing.Constants N r.setup (ends i).1 (ends i).2 further ⟨spec.toSpec, parameters.value, entry i, [], spec.contents⟩ r.text)
namespace Family
/-- What runs of the text show. -/
class Expands (F : Family) : Prop where
  keys : ∀ i passes, ∃ K, key (F.room i).inputs passes = .ok K ∧ K.tested (F.room i).inputs F.most F.places (i = 0)
theorem expands (F : Family) [x : F.Expands] : type_of% x.keys := x.keys
variable (F : Family) [F.Expands] (files : ℕ → ByteArray) (i : Fin (F.last + 1))
def key : Key := (F.expands i (Program.compiles files)).choose
def variant : Variant := let r := F.room i; let K := (F.key files i).listing; K.under (r.labels files K) r.setup (F.ends i).1 (F.ends i).2 F.further r.text
theorem key_eq : (F.room i).key files = .ok (F.variant files i).key :=
  (congrArg _ (F.expands i _).choose_spec.1).trans (congrArg _ (Room.shown_plain (F.inputs i).1))
theorem keyed : let r := F.room i; let K := F.key files i; let N := r.labels files K.listing; r.inputs.Keyed (Program.compiles files) K N r.setup ∧
    K.listing.Constants N r.setup (F.ends i).1 (F.ends i).2 F.further ⟨F.spec.toSpec, F.parameters.value, F.entry i, [], F.spec.contents⟩ r.text :=
  have ⟨e, t⟩ := (F.expands i _).choose_spec; have c := F.constants i files _ _ e t; have k := Room.keyed (F.inputs i).1 ((Inputs.plain_of (F.inputs i).1).twinned (F.inputs i).1) e t c.1 (F.apart i).1; ⟨k, c.2 k⟩
theorem done (certs : Certificates) : (F.variant files i).Done (F.room i).inputs (F.ends i) F.further (F.stated i) (F.room i).text :=
  Inputs.Keyed.done (F.keyed files i).1 (F.keyed files i).2 (F.inputs i).2 certs (of_decide_eq_true (F.expands i _).choose_spec.2).1
attribute [local irreducible] Room.setup Room.laidAs Says.digest Says.made
/-- **The set's keys**, at any files. -/
def built (certs : Certificates) : F.Built files := have d i := F.done files i certs; have k := F.keyed files
  { key i := (F.key files i).listing, job i := (F.variant files i).job (F.ends i) F.further
    meaning i := let v := F.variant files i; v.key.meant v.labels v.layout F.further
    plans i := (d i).2.2.choose, certs, expands := F.key_eq files
    counts i := (of_decide_eq_true (F.expands i (Program.compiles files)).choose_spec.2).2.1.imp_right (.imp_left fun k e => k (decide_eq_true e))
    tied i := (d i).1.2, valid i := (d i).2.1, formed i := ⟨(k i).1.formed, (d i).1.1.1, congrArg _ ((d i).1.1.2.pair ..)⟩
    served i := F.whole ▸ (d i).2.2.choose_spec.1, speaks i := (d i).2.2.choose_spec.2.1, signed i := (d i).2.2.choose_spec.2.2
    alike i := (F.like i).alike (k i).1 (k 0).1 (k i).2 (k 0).2 (Eq.refl files) (F.like i).named }
abbrev suite (certs : Certificates) : Suite := (F.built files certs).suite
end Family
end Readable
