-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One key of long requests in bf16: what its constants meet, and what follows from the pages' theorems. -/
import Chain.DoorKinds
import Floats.DoorKey
noncomputable section
namespace Readable.Key
open KL KL.Klv KL.Bridge Direct Roll
variable (K : Key) (N : Labels) (L : Bridge.Setup) (X : KL.Far.Whole) (d : Dsl.Inputs) (text : String)
abbrev farJob : Roll.Job := Roll.farJob (K.slim N).unfed X
abbrev farVariant : Variant := K.variant N L (K.farJob N X) (pairMeaning (K.slim N).unfed L) none
/-- **What the constants meet.** -/
def FarConstant : Prop := let v := K.farVariant N L X; let T := v.files.schedules; let U := T.unfed
  (Snug (K.slim N) L ∧ Remote U L X ∧ flatSizes U L = []) ∧
    (K.batch.lists = [] ∧ K.terms.prompted = none ∧ K.terms.test.told = 0) ∧
  (∀ S ∈ (pairAt U L Ends.oneSlot).map (·.ends), S.ok ∧ S.question ≠ 0) ∧ Cut (byRequest X) (K.slim N).part.own ∧
  ((X.K.total → pairBlank T L = []) ∧ ∃ w : (U.guarded (pairMeaning U L)).model.Weights, L.lineup.hushed (L.at .weight w.1 w.1)) ∧
  v.Tied d text
variable {K N L X d text} (c : K.FarConstant N L X d text)
include c
theorem FarConstant.ok : X.ok ∧ X.packed = false ∧ X.ends.toTerms = K.terms ∧ X.requests = K.slots ∧
    2 ^ X.ends.flags = K.verdicts :=
  c.1.2.1.sizes c.1.2.2
theorem FarConstant.data : let J := K.farJob N X
    (∀ m, Coherent (J.b.data ++ J.E m)) ∧ ownInside K.terms (K.slim N).part.own (J.b.rules ++ J.H.promised) :=
  ⟨fun _ => (List.append_nil _).symm ▸ coherent_far c.ok.1,
    c.ok.2.2.1 ▸ ((far_inside c.ok.1 c.2.2.2.1).append (.mk' .nil .nil .nil)).1⟩
variable (f : K.Formed N L)
include f
theorem FarConstant.laid : let J := K.farJob N X
    J.Placed (K.slim N).unfed L ∧ J.Lists K N ∧ Blind (K.slim N) (pairMeaning (K.slim N).unfed L) :=
  have s := c.1.1; have o := f.orderly s; have l := flatLate_lists (W := X.near) o c.2.1.1
  have l : (K.farJob N X).Lists K N := ⟨l.1, l.2, l.3⟩
  ⟨l.placed s o.told o.apart, l, s.blind⟩
/-- **The key is valid, and plans that make the job's promises serve it.** -/
theorem FarConstant.key (certs : Certificates) (plain : X.K.total ∨ X.K = { g := X.K.g, offset := X.K.offset }) :
    let J := K.farJob N X; let v := K.farVariant N L X
    let T := v.files.schedules; let U := (K.slim N).unfed; K.Sound N L J (pairMeaning U L) →
    (v.Valid ∧ (v.kept.sealed []).isSome ∧ v.files.RowsApart) ∧ ∀ Y, Served T Y → let P := Y.core T.pair
      P.promised = [(J.vow U L).add (Job.mine U)] ∧ P.promisedOnce = [] ∧ P.guard.promisedOnce = [] → v.Planned Y !X.K.total := by
  intro J v T U sound
  obtain ⟨placed, l, blind⟩ := c.laid f; obtain ⟨⟨s, k, fit⟩, ⟨none, a⟩, b, -, ⟨z, quiet⟩, -⟩ := id c
  have o := f.orderly s; have e : K.shared = false := by simp [f.shared_eq, none, a.1]
  have far := k.plain T (unshared T L)
  refine ⟨f.valid certs l placed blind sound far.1 (agrees_plain rfl (by rw [e]; exact ⟨fit, o.debts l (k.means fit) blind⟩) a b),
    fun Y h p => ?_⟩
  have back : J.Backed T.unfed L _ _ := Job.backed v.picks blind c.data.1 c.data.2 p
  have door : T.part.door.lets True := Door.opened_lets.2 trivial
  rw [Variant.Planned, show v.key.shared = _ from e]; cases all : X.K.total
  · refine decide_eq_true ⟨rfl, decide_eq_true ⟨h.1.1, h.2.1.2, nofun, ?_⟩⟩
    rw [hushBack, hushAt, k.far]
    exact (Door.spares_open door).2 ⟨k.hush fit (o.placed l) rfl { back with once := ⟨back.once.1, fun w => ⟨0, Props.holds_add.2
      ⟨(secretRule_iff blind.1).2 w.2.2.1, by erw [p.2.1]; exact ⟨nofun, nofun⟩⟩⟩, back.once.2.2⟩ } quiet,
      k.narrow fit (o.placed l) back (plain.resolve_left (by simp [all]))⟩
  · exact passing_stock (shared := false) rfl (planned_flat door h.1.1 h.2.1.2 h.2.2.1.1 le_rfl ⟨far.2.2 all, far.2.1,
      fun _ m => absurd k.unplain (List.ne_nil_of_mem m)⟩ (k.total fit (o.placed l) back all) (z all))
end Readable.Key
