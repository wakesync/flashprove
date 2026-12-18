-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.PickedRootUnder
/-! The implementation fills the tables of an equality proof by the axiom of choice, and the page names them. This is
KL/RideJoined with those tables as a field. -/
set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal
variable {setup : Setup} (provider : Footing setup)
structure JoinedBy (guard : Bool) where
  root : Bond.Root
  plans : Scrolls
  request : List Token × List Token
  accepted : (root.ahead setup.schedules setup.layout guard ()).isSome
  planned : root.planned setup.schedules guard provider.plans plans (tier (root.on setup.schedules guard).pair)
  beside : root.beside setup.schedules guard request
  rows : setup.Weights × setup.Safeguard → Rows
  equal : ∀ x, clip (root.half guard).shape (rows x) = rows x ∧ if guard then Bond.Equal root.pairs (rows x) x.2.1 else Bond.Equal root.pairs x.1.1 (rows x)
  W : setup.Weights → (root.spun setup.schedules guard setup.meaning).Witnesses
  filled : ∀ w, (Spun.Valid.Meets (root.spun setup.schedules guard setup.meaning) ((scrolls guard provider.plans plans).plans (root.on setup.schedules guard).pair) (W w) (root.Valid setup.schedules guard setup.meaning) ∧
      (∀ m x t s, (W w).verdict m x t s = 0) ∧ ∀ m requests, (W w).admits m requests ↔ requests.length ≤ (root.spun setup.schedules guard setup.meaning).slots) ∧
    (guard → ∀ s y z, y.2.1 = z.1 → (W w).index s y = provider.tables.index s (w, z))
  labels : RootSeal
  bare : (root.half guard).part.near = none
namespace JoinedBy
variable {provider} {guard : Bool} (t : JoinedBy provider guard)
abbrev kernel := t.root.spun setup.schedules guard setup.meaning
abbrev both := scrolls guard provider.plans t.plans
abbrev plansOf := t.both.plans (t.root.on setup.schedules guard).pair
abbrev places := Scrolls.opens (t.root.on setup.schedules guard).pair
def ridden : {guard : Bool} → JoinedBy provider guard → Ridden p128 setup.kernel.Secrets (setup.kernel.Both provider.planned)
  | true, t => let W x := t.W x.1; let root x : t.kernel.model.Weights := ⟨t.rows x, (t.equal x).1, trivial⟩
    ⟨t.kernel, t.plansOf, (), t.request, true, t.kernel.model, t.kernel.plansOf t.plansOf false, (W · |>.model), root, W, fun x => (root x, x.2), fun r d => (d, r.2)⟩
  | false, t => let W x := t.W x.1; let mix x : t.kernel.Secrets := (x.1, ⟨t.rows x, (t.equal x).1, trivial⟩)
    ⟨t.kernel, t.plansOf, (), t.request, false, (t.kernel.at []).safe, t.kernel.plansOf t.plansOf true, (W · |>.safe []), fun x => ((W x).load [] (mix x)).2, W, mix,
      fun r d => (Tied.retape [setup.kernel.tail - 1, setup.kernel.rows - 1] r.1, d)⟩
abbrev bound : Bound setup provider.plans guard := { t with }
def hand (x : setup.kernel.Secrets) : t.bound.Hand (provider.tables, x) := ⟨t.rows x, t.equal x, t.W x.1, (t.filled x.1).1, fun g s z e => (t.filled x.1).2 g s z x.2 e⟩
end JoinedBy
end KL.Final
