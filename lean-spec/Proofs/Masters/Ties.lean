-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Base.Faithful
import Proofs.Earlier.MasterService
import Proofs.Masters.JoinedBy

/-! The implementation's tie for the page's equality plans, with the page's tables. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Masters
open KL KL.Klv KL.Bond KL.Final HashCore.F128

section
variable (R : Bond.Root) (T : Papers) (M : Meaning) (W₀ : Spun.Witnesses (T.guarded M))

/-- Arrays for the master's one-time proof and for the equality proof. -/
abbrev Fill : Type := Leaves (ZMod p128) × (List Statements.Bytes → Leaves (ZMod p128))

abbrev fillOf {n files plans} {X : @Statements.Ties n files plans} {own} (M : X.Matrices own) (e : Fin X.count) : Fill := (M.masterArrays (X.masterOf e), M.tieArrays e)

def twoTables (σ : Leaves (ZMod p128)) (a b : Rows) : Leaves (ZMod p128) := (Statements.withArrays [(5, a), (12, b)] (σ, 0)).1

/-- The witnesses of KL.Bond.witnesses', with tables that hold any arrays beside the matrices. -/
def tablesOf (σ : Fill) : (g : Bool) → {a : Rows // clip (R.half g).shape a = a} → (R.spun T g M).Witnesses
  | false, a => 
    ⟨⟨W₀.model.branch, W₀.model.once, nofun, nofun, W₀.model.blank, nofun, nofun⟩,
      fun s => ⟨0, fun w => Function.update σ.1 5 w.1, nofun, nofun, ⟨a.1, a.2, trivial, nofun⟩, nofun, nofun⟩,
      0, fun _ _ => ⟨trivial, nofun⟩, ⟨a.1, a.2, trivial⟩, fun s _ x _ => twoTables (σ.2 s) x.1.1 x.2.1, fun _ r => r.length ≤ R.papers.slots, 0⟩
  | true, a => 
    ⟨⟨0, fun w => Function.update σ.1 5 w.1, nofun, nofun, ⟨a.1, a.2, trivial⟩, nofun, nofun⟩,
      fun s => ⟨(W₀.safe s).branch, (W₀.safe s).once, nofun, nofun, (W₀.safe s).blank, nofun, nofun⟩,
      fun s x => W₀.index s (W₀.model.blank, x.2), fun s x => W₀.carries s (W₀.model.blank, x.2), W₀.blank,
      fun s _ x _ => twoTables (σ.2 s) x.1.1 (W₀.load s (W₀.model.blank, x.2)).2.1, fun _ r => r.length ≤ R.papers.slots, 0⟩

variable {R T M W₀} {Y : Bridge.Setup} {g : Bool} {X Z : Scrolls} (owed : Owed T M.Format) (yes : (R.ahead T Y g ()).isSome) {most} (ok : R.planned T g X Z most)
  (meets : (T.guarded M).model.Total ((T.guarded M).plansOf (X.plans T.pair) false) W₀.model ∧ ∀ s, ((T.guarded M).at s).safe.Total ((T.guarded M).plansOf (X.plans T.pair) true) (W₀.safe s))
include owed yes ok meets in
theorem tablesOf_meets (σ a) (eq : if g then Equal R.pairs a.1 W₀.blank.1 else Equal R.pairs W₀.model.blank.1 a.1) : let W := tablesOf R T M W₀ σ g a
    (Spun.Valid.Meets (R.spun T g M) ((scrolls g X Z).plans (R.on T g).pair) W (R.Valid T g M) ∧ (∀ m x t s, W.verdict m x t s = 0) ∧
      ∀ m requests, W.admits m requests ↔ requests.length ≤ (R.spun T g M).slots) ∧
    (g → ∀ s y z, y.2.1 = z.1 → W.index s y = W₀.index s (W₀.model.blank, z)) := by
  obtain ⟨-, some, root, -, -⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 ok).2
  have len : (R.spun T g M).once.rules.length = (R.spun T g M).batch.rules.length :=
    (of_decide_eq_true (honest_plain (S := R.spun T g M) (Bool.and_eq_true_iff.1 ok).1 rfl rfl rfl).1.1).2.1
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 root
  have free {Gr σ} : (((scrolls g X Z).core (R.spun T g M).toPair).side (R.spun T g M).toPair (!g) |>.owed ((R.spun T g M).toPair.side !g) false 0).Holds Gr σ 0 0 :=
    ⟨fun c m => idle_ok (List.all_eq_true.1 v c m) _, fun c m => absurd (List.isEmpty_iff.1 u ▸ m) List.not_mem_nil⟩
  have few {requests : List VerifiableInference.ClientRequest} {n} (h : requests.length ≤ n ∨ requests = []) : requests.length ≤ n := h.elim id fun e => e ▸ n.zero_le
  cases g <;> intro W
  · have lt w : W.model.branch w < (R.on T false).part.rules.length := ((meets.1 w).1.trans_eq (List.length_map _)).trans_eq len
    exact ⟨⟨⟨fun w => ⟨(meets.1 w).1, holds_ground (meets.1 w).2.1 rfl rfl, nofun⟩, fun _ _ => ⟨some.trans_eq (List.length_map _).symm, free, nofun⟩, eq,
      fun s x _ r valid k => batch_met owed yes ok W (fun _ _ _ _ => rfl) lt s x valid r (few k)⟩, fun _ _ _ _ => rfl, fun _ _ => .rfl⟩, nofun⟩
  · exact ⟨⟨⟨fun _ => ⟨some.trans_eq (List.length_map _).symm, free, nofun⟩, fun s w => ⟨(meets.2 s w).1, (meets.2 s w).2.1, nofun⟩, eq,
      fun s x _ r valid k => batch_met owed yes ok W (fun _ _ _ _ => rfl) (fun _ => some.trans_eq len) s x valid r (few k)⟩, fun _ _ _ _ => rfl, fun _ _ => .rfl⟩,
      fun _ s _ _ e => congrArg (W₀.index s ⟨_, ·⟩) (Subtype.ext e)⟩
end

open Statements (ParsedVerifierDescription ProverSetup SameWeightsProverDescription arrayOf)
variable {files : ParsedVerifierDescription} {plans : KL.Klv.Scrolls} {setup : Final.Setup} {F : Footing setup} {g : Bool}

variable (plans F) in
/-- The implementation's setup, plans, tables and secrets are the page's, as far as a tie reads them. -/
structure Grounded (T : Statements.Tables files) (x : files.iop.Secrets → setup.Weights × setup.Safeguard) : Prop where
  base : setup = files.rooms.setup 0
  scrolls : F.plans = plans
  weights : ∀ s, (x s).1.1 = arrayOf s.1.1
  safeguard : ∀ s, (x s).2.1 = arrayOf s.2.1
  branch : ∀ s, F.tables.model.branch (x s).1 = 0
  rows : ∀ s string, (F.tables.load string (x s)).2.1 = T.matrix s true string
  faithful : files.Faithful

variable (F g) in
def joinedOf (root : Bond.Root) (own : Scrolls) (text) (accepted : (root.ahead setup.schedules setup.layout g ()).isSome)
    (planned : root.planned setup.schedules g F.plans own (tier (root.on setup.schedules g).pair))
    (beside : root.beside setup.schedules g text) (σ : Fill) (labels : RootSeal) (bare : (root.half g).part.near = none) : JoinedBy F g :=
  have some := (some_root planned).2
  { root, plans := own, request := text, accepted, planned, beside, labels, bare
    rows x := (some (if g then x.2.1 else x.1.1)).choose
    equal x := by have := (some (if g then x.2.1 else x.1.1)).choose_spec; cases g <;> exact this
    W w := tablesOf root setup.schedules setup.meaning
      (let W := F.tables; ⟨{ W.model with blank := w }, W.safe, W.index, W.carries, W.blank, 0, fun _ _ => False, 0⟩) σ g
      ⟨_, (some (if g then F.tables.blank.1 else w.1)).choose_spec.1⟩
    filled w := tablesOf_meets (Proof.owed setup) accepted planned (by exact ⟨F.meets.1, F.meets.2.1⟩) _ _
      (by have := (some (if g then F.tables.blank.1 else w.1)).choose_spec.2; cases g <;> exact this) }

variable {x : files.iop.Secrets → setup.Weights × setup.Safeguard} {T : Statements.Tables files} (G : Grounded plans F T x) (E : SameWeightsProverDescription files plans)

def Grounded.tie (σ : Fill) (r : Statements.Bytes × Statements.Bytes × Statements.Bytes) : JoinedBy F false := joinedOf F false E.sameWeights.contents E.own E.text (G.base ▸ E.sameWeights.accepted)
  (by rw [G.scrolls, G.base]; exact E.passes.1) (G.base ▸ E.passes.2) σ ⟨r.1, r.2.1, r.2.2⟩ (Option.not_isSome_iff_eq_none.1 E.sameWeights.formed.2)

end Proofs.Masters
