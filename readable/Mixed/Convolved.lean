-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Convolutions over four tokens (KL.Bf16.Mix.Scan.convEx). -/
import Mixed.ScanValue
import Mixed.Homed
import Dyadic.Experts
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open Finset hiding card
open KL KL.Spec Function Readable.Model Model Readable.Bfloat Bfloat Readable.Mixed Mixed
open Bf16.Mix (Scan)
open Nemotron (tok each Axis.keyspan Axis.key)
theorem var_eq {u v : Var} : u = v ↔ u.name = v.name ∧ u.top = v.top := by cases u; cases v; simp [and_comm]
variable [M : Mixed]
local notation "Z" => M.frame
def shift (e : Env) : Env := update (update e batch.span (e (Axis.keyspan batch))) Spec.pos (e Axis.key)
theorem val_ofKey {z : Spec.Dy} {W e} (o : Ok e) : (Scan.ofKey batch z).val W e = z.val W (shift e) := by
  have a : e (Axis.keyspan batch) < batch.span.top + 1 := Nat.lt_succ_of_le (o _)
  have b : e Axis.key < Spec.pos.top + 1 := Nat.lt_succ_of_le (o _)
  refine congrArg (fun q : ℤ => (q : ℚ) / _) ?_
  simp [Scan.ofKey, Scan.atKey, shift, update_of_ne, var_eq] at a b ⊢; simp [a.not_gt, b]
variable [Setting] [Booked] [S : Short] [T : Spanned] [K : Scans] {i : ℕ} {z : Spec.Dy} {name key : String} {n : Normed.V} {F : Dict}
  {ax : List Spec.Ix} {gs : List Axes} {features : Axes} {recent : Tensor.V}
theorem Yields.convolved (g s : Bf16.Site) (point : z.point = 133) (gate : g.entry = Bf16.scanGate)
    (h : [g, s].map (·.first) = starts ([g, s].map (·.entry.width)) ∧ (false → [g, s].length = 1) ∧
      ∀ y ∈ [g, s], y.table = g.table ∧ y.width = ([g, s].map (·.entry.width)).sum ∧ y.entry ∈ Bf16.entries)
    (ix : g.table.ixs = tok batch [] ++ ax) (sp : Spells F ax gs) (free : ∀ e, vals (shift e) ax = vals e ax)
    (V : Dict.Valid ((Scan.tap, [tap]) :: keyDict ++ (F ++ tokDict))) (V' : Dict.Valid ((Bf16.Frame.d Z, channels) :: (keyDict ++ F ++ tokDict)))
    (laid : Covers (tokGroups ++ gs) (card :: [] ++ tokens.tail ++ features)) (bare : Bare ([] ++ tokens.tail ++ features))
    (b : Booked.float s!"{name}/{key}" ⟨.long, i, key⟩ (gs ++ [channels]))
    (taps : Booked.float s!"{name}/{s!"{key}_taps"}" ⟨.long, i, key ++ "_taps"⟩ (gs ++ [[tap]]))
    (bias : Booked.float s!"{name}/{s!"{key}_bias"}" ⟨.long, i, key ++ "_bias"⟩ gs) :
    Yields (fun x => n.Is i "norm1" "gain1" z x ∧
        Is x ((Scan.tap, [tap]) :: keyDict ++ tokDict) recent ((Scan.lagged batch "scan/recent" [Scan.tap]).val x.W))
      (convolved.V name n recent key s.entry features)
      (fun y => Sited (F ++ tokDict) (tokGroups ++ gs) (card :: [] ++ tokens.tail ++ features) false s y.2 ∧ y.2.table.table.name = s!"{name}/{key}")
      (g.table.table :: siteNames g) (fun x => (g.laid.Hold x.W ∧ s.laid.Hold x.W) ∧ Summed false g (Scan.convEx Z batch i z key ax) x)
      fun y x => Equals x (F ++ tokDict) y.1 (g.value.val x.W) ∧ Spread x s.table.table (tokGroups ++ gs) y.2.table ∧ Homed s!"{name}/{key}" g x := by
  have U : Dict.Valid (F ++ tokDict) := V.sub (List.sublist_append_right ..)
  have p : Spells (F ++ tokDict) g.table.ixs (tokGroups ++ gs) := ix ▸ spells_tok (List.subset_append_right ..) (sp.mono (List.subset_append_left ..))
  unfold convolved.V; rw [← gate]
  refine .mono (.bind (.siteTable' [g, s] g.table U p laid bare nofun h) (fun _ _ => trivial) (names' := siteNames g ++ [])
    (R' := fun x => (Summed false g (Scan.convEx Z batch i z key ax) x ∧ ∀ u ∈ (none : Option Spec.Dy), x.Nil (g.part "masked" - u)) ∧ True) ?_) (by simp) (by simp)
  rintro _ ⟨_ | ⟨G, _ | ⟨O, _ | _⟩⟩, named⟩; rename_i y y'
  refine .closeAfter (.reading b fun w _ _ => .reading taps fun t _ _ => .reading bias fun c _ _ => .bind (.equals' G _
    (by rw [gate]; show max (0 + 133 + (z.point + 0 + 133 + 148 + 133)) 133 ≤ 680; omega) none nofun fun x k => ⟨k.1.1.1.2 _ (.head _), ?_, .none⟩) (fun _ => id)
    fun _ _ => .pure ⟨O, named _ (.tail _ (.head _))⟩ fun x k => have q := k.1.1.1.1.2; ⟨(k.2.1.1 (by simp [Bf16.Site.roles, gate, Bf16.scanGate])).equals p,
      (h.2.2 s (.tail _ (.head _))).1 ▸ q _ (.tail _ (.head _)), G.homed (named _ (.head _)) k.2.2 (q _ (.head _))⟩)
  obtain ⟨⟨⟨⟨⟨N, R⟩, -⟩, hw⟩, ht⟩, hc⟩ := k
  have a := Equals.earlier (E := [(Bf16.Frame.d Z, channels)]) N.tensor (Dict.valid _)
  have hw := hw.equals (D := (Bf16.Frame.d Z, channels) :: (keyDict ++ F ++ tokDict)) (ixs := ax ++ each [Bf16.Frame.d Z]) (.append (sp.mono (by amid)) (.one (.head _) .nil))
  have inputs : Equals x (keyDict ++ F ++ tokDict) _ ((Scan.ofKey batch (Bf16.times Z i (Bf16.first Z batch i z) key ax)).val x.W) :=
    (Equals.sum _ ((a.mono (by amid)).mul hw) V').congr fun η e m => by
      rw [val_ofKey m.ok, Bf16.times, Dy.val_sum]
      refine sum_congr rfl fun j l => ?_
      have : update (shift e) (Bf16.Frame.d Z) j = shift (update e (Bf16.Frame.d Z) j) := by
        simp [shift, var_eq, update_comm (a := Bf16.Frame.d Z)]
      rw [val_ofKey (m.ok.update (Nat.le_of_lt_succ (mem_range.1 l))), this, Dy.val_mul, Bf16.weights, Bf16.long, Dy.val_leaf, Dy.val_leaf]
      rw [vals_append, vals_append, free]; simp [shift, var_eq, Bf16.first]
  have ht := ht.equals (D := (Scan.tap, [tap]) :: keyDict ++ (F ++ tokDict)) (ixs := ax ++ each [Scan.tap]) (.append (sp.mono (by amid)) (.one (.head _) .nil))
  exact ((Equals.sums ((Scan.tap, [tap]) :: keyDict) (z := Scan.lagged batch "scan/recent" [Scan.tap] * Bf16.weights i (key ++ "_taps") (ax ++ each [Scan.tap]) *
    Scan.ofKey batch (Bf16.times Z i (Bf16.first Z batch i z) key ax)) ((((R.equals.mono (by amid)).mul ht).mul (inputs.mono (by amid))).congr
      fun _ _ _ => by simp [Bf16.weights, Bf16.long]) V (A := tap :: keys) .rfl).add (hc.equals (sp.mono (by amid)))).congr fun _ _ _ => by
    simp only [Scan.convEx, Dy.val_add]; rfl
end Readable.Direct.Dy
