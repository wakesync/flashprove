-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The state space mixer (KL.Bf16.Mix.Scan.ruled). -/
import Mixed.Convolved
import Mixed.Steps
import Mixed.Rounded
import Mixed.GroupNorm
import Dyadic.Firm
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open Finset hiding card
open KL KL.Spec Function Readable.Model Model Readable.Bfloat Bfloat Readable.Mixed Mixed
open Bf16.Mix (Scan)
open Nemotron (tok each Axis.keyspan Axis.key)
variable [M : Mixed] (i : ℕ) (z : Spec.Dy)
local notation "Z" => M.frame
def zSum : Spec.Dy := Bf16.times Z i (Bf16.first Z batch i z) "scan_z" scan.channels
def xSum : Spec.Dy := (scan.xGates batch i).value * ⟨Scan.up.out.on (scan.steps batch i), 13⟩
def bcSum : Spec.Dy := (scan.bcGates batch i).value * ⟨(Lin.pick 0 252 fun j => 2 ^ (252 - j)).on (scan.floors batch i), 119⟩
def outSum : Spec.Dy := (scan.gates batch i).value * scan.scans batch i
def scanSites : List (Bool × Bf16.Site × Spec.Dy) :=
  [(true, scan.margins batch i, scan.marginSum Z batch i z), (false, scan.gates batch i, zSum i z),
    (false, scan.xGates batch i, Scan.convEx Z batch i z "scan_x" scan.channels), (false, scan.xs batch i, xSum i),
    (false, scan.bcGates batch i, Scan.convEx Z batch i z "scan_bc" scan.sides), (false, scan.lows batch i, bcSum i), (true, scan.outs batch i, outSum i)]
def scanNames : List Nm := stepNames i ++ ["scan_z", "scan_x", "scan_bc", "scan_floors", "scan_counts", "scan_g"].map (⟨.cell, i, ·⟩) ++
  ["query", "unit", "window", "key", "distance"].map (⟨.long, i, "scan_y/" ++ ·⟩) ++ (scanSites i 0).tail.flatMap (siteNames ·.2.1) ++
  wordNames (scan.words batch i)
variable [Setting] [Booked] [S : Short] [T : Spanned] [K : Scans]
def Scanned (x : Both) : Prop := (∀ R ∈ scan.ruled Z batch i z, R.Hold x.W) ∧
  (x.honest → Firms (scanSites i z) x.W ∧ ∀ e, Ok e → |(scan.outs batch i).entry.value ((scan.outs batch i).bits x.W e)| ≤ 2 ^ 128)
variable {i z} {name : String} {n : Normed.V} {x : Both}
theorem Scanned.of (h : ∀ R ∈ scan.ruled Z batch i z, R.Hold x.W) (k : ∀ R ∈ scan.kept Z batch i z, R.Hold x.W) : Scanned i z x := by
  refine ⟨h, fun _ => ?_⟩
  simp only [Scan.ruled, Scan.kept, Scan.worded, Scan.entered, Scan.plated, Bf16.single, Bf16.double, List.map, List.cons_append, List.nil_append,
    List.forall_mem_cons, both_all] at h k
  obtain ⟨-, -, -, -, m, -, ⟨a, -⟩, ⟨b, c, -⟩, ⟨d, f, -⟩, -, -, -, g, -⟩ := h
  obtain ⟨a', ⟨b', c', -⟩, ⟨d', f', -⟩, m', g', ta, tb, tc, td, tf, s, -⟩ := k
  refine ⟨?_, fun e o => ?_⟩
  · simp only [Firms, scanSites, List.forall_mem_cons]
    exact ⟨firmly_hashed (m'.of_all (.head _)) (by listed) le_rfl _ m, firmly ta a' (by listed) ⟨le_rfl, (zero_add _).le⟩ _ a,
      firmly tb b' (by listed) ⟨show 0 + Bf16.scanGate.width ≤ 227 by decide, (zero_add _).trans_le (Nat.le_add_right ..)⟩ _ b, firmly tc c' (by listed) ⟨le_rfl, le_rfl⟩ _ c,
      firmly td d' (by listed) ⟨show 0 + Bf16.scanGate.width ≤ 198 by decide, (zero_add _).trans_le (Nat.le_add_right ..)⟩ _ d, firmly tf f' (by listed) ⟨le_rfl, le_rfl⟩ _ f,
      firmly_hashed (g'.of_all (.head _)) (by listed) le_rfl _ g, nofun⟩
  · have l := Bf16.Site.loose (Bf16.entries_ok _ (by listed)).1 le_rfl (g e o)
    have := (s e o).exact.sized _ (.head _); rw [l.2.2.1 (.head _)] at this; exact_mod_cast this
macro "axes_perm" : tactic => `(tactic| (refine List.perm_iff_count.2 fun _ => ?_; simp only [List.count_cons, List.count_append, List.count_nil]; omega))
omit M S T K in
theorem slash {k l : String} (h : "/" ++ k = l := by decide) : toString name ++ toString l = s!"{name}/{k}" := h ▸ String.append_assoc.symm
theorem Yields.weaken {β H u C names R post} (P : Known) (s : ∀ x, H x → P x) (h : @Yields _ _ β P u C names R post) : Yields H u C names R post :=
  Declares.mono h fun _ _ q => ⟨q.1, q.2.1, q.2.2.mono s .rfl (fun _ _ => .rfl) fun _ => id⟩
theorem Yields.scanned (point : z.point = 133) (b : ∀ q ∈ scanGroups, Booked.float s!"{name}/{q.1}" ⟨.long, i, q.1⟩ q.2) :
    Yields (fun x => (Based (Bf16.longData Z batch) x.W ∧ Based (scan.data batch) x.W) ∧ n.Is i "norm1" "gain1" z x) (scan.V name n) (fun _ => True)
      (scanNames i) (Scanned i z) fun y x => Equals x streamDict y ((scan.updateEx Z batch i).val x.W) ∧
      AllHomed name (((scanSites i z).tail).map (·.2.1)) x := by
  simp only [scanGroups, List.forall_mem_append, List.forall_mem_cons] at b
  obtain ⟨⟨bx, bbc, bz, bout, bgain, bxt, bxb, bbt, bbb, bskip, bnum, -⟩, bs⟩ := b
  have spX : Spells onX scan.channels xGroups := .one (.head _) (.two (by simp) (by simp) .nil)
  have spB : Spells onBC scan.sides bcGroups := .one (.head _) (.one (by simp) (.one (by simp) .nil))
  have X : Spells (onX ++ tokDict) (tok batch [] ++ scan.channels) (tokGroups ++ xGroups) := spells_tok (by amid) (spX.mono (by amid))
  have B : Spells (onBC ++ tokDict) (tok batch [] ++ scan.sides) (tokGroups ++ bcGroups) := spells_tok (by amid) (spB.mono (by amid))
  have F : Spells floorDict (scan.floors batch i).ixs (tokGroups ++ [[either], [group]]) := spells_tok (by amid) (.one (.head _) (.one (by simp) .nil))
  have cX : Covers (tokGroups ++ xGroups) (card :: [] ++ tokens.tail ++ ofX) := covers_of (.of_eq (by simp [xGroups, ofX, scanHeads]; rfl))
  have cB : Covers (tokGroups ++ bcGroups) (card :: [] ++ tokens.tail ++ ofBC) := covers_of (.of_eq (by simp [bcGroups, ofBC]; rfl))
  have cF : Covers (tokGroups ++ [[either], [group]]) (tokens ++ [either, group] ++ []) := covers_of (.of_eq rfl)
  have VX := Dict.valid (onX ++ tokDict); have VB := Dict.valid (onBC ++ tokDict); have VF := Dict.valid floorDict
  have VH := Dict.valid headDict
  have wide : Bf16.scanGate.width = 154 ∧ Bf16.scanX.width = 73 ∧ Bf16.scanWhole.width = 44 := by decide
  let zs := scan.gates batch i; let xg := scan.xGates batch i; let xs := scan.xs batch i; let bg := scan.bcGates batch i
  let lows := scan.lows batch i; let outs := scan.outs batch i; let Fl := scan.floors batch i
  let ys := scan.factors batch i
  unfold Mixed.scan.V
  refine .made .require fun _ _ => Yields.mono ?_ (names := [zs.table.table] ++ (siteNames zs ++ (stepNames i ++ ((xg.table.table :: siteNames xg) ++
    (siteNames xs ++ ((bg.table.table :: siteNames bg) ++ Fl.a :: Fl.b :: (siteNames lows ++ ([outs.table.table] ++ ⟨.long, i, "scan_y/query"⟩ ::
      ⟨.long, i, "scan_y/unit"⟩ :: ⟨.long, i, "scan_y/window"⟩ :: ⟨.long, i, "scan_y/key"⟩ :: ⟨.long, i, "scan_y/distance"⟩ ::
      (siteNames outs ++ (wordNames (scan.words batch i) ++ []))))))))))
    (R := fun x => (∀ s ∈ [zs], s.laid.Hold x.W) ∧ (Summed false zs (zSum i z) x ∧ ∀ u ∈ (none : Option Spec.Dy), x.Nil (zs.part "masked" - u)) ∧
      Paced i z x ∧ ((xg.laid.Hold x.W ∧ xs.laid.Hold x.W) ∧ Summed false xg (Scan.convEx Z batch i z "scan_x" scan.channels) x) ∧
      Summed false xs (xSum i) x ∧ ((bg.laid.Hold x.W ∧ lows.laid.Hold x.W) ∧ Summed false bg (Scan.convEx Z batch i z "scan_bc" scan.sides) x) ∧
      x.Bits (⟨Fl.a, Fl.ixs⟩, 252) ∧ x.Zero ((Bf16.hot 0 252).on Fl) ∧ x.Bits (⟨Fl.b, Fl.ixs⟩, 8) ∧ Summed false lows (bcSum i) x ∧
      x.Nil (.sum Scan.states (lows.part "highest") + (Bf16.among 0 252 (· = 0) - 1 - .number 252 8).on Fl) ∧ (∀ s ∈ [outs], s.laid.Hold x.W) ∧
      x.Nil (ys.getD 0 0) ∧ x.Nil (ys.getD 1 0) ∧ x.Nil (ys.getD 2 0) ∧ x.Nil (ys.getD 3 0) ∧ x.Nil (scan.scans batch i - scan.byNames batch i) ∧
      (Summed true outs (outSum i) x ∧ (x.honest → ∀ e, Ok e → |outs.entry.value (outs.bits x.W e)| ≤ 2 ^ 128)) ∧ (scan.normed' batch i).Hold x.W ∧ True)
    ?_ fun x _ => ?_
  rotate_left
  · simp only [scanNames, scanSites, List.tail, List.flatMap_cons, List.flatMap_nil, List.map]
    refine List.perm_iff_count.2 fun _ => ?_
    simp only [List.count_cons, List.count_append, List.count_nil, zs, xg, xs, bg, lows, outs, Fl, Scan.gates, Scan.xGates, Scan.bcGates, Scan.outs,
      Scan.floors, Bf16.site, String.reduceAppend]; omega
  · have fl : (Scan.laid Fl [Bf16.hot 0 252]).Hold x.W ↔ x.Bits (⟨Fl.a, Fl.ixs⟩, 252) ∧ x.Zero ((Bf16.hot 0 252).on Fl) ∧ x.Bits (⟨Fl.b, Fl.ixs⟩, 8) :=
      (x.exact_iff rfl).trans (by simp [Scan.laid, x.hold_iff]; tauto)
    have none : Spec.Both.Hold { exact := { zero := [] } } x.W := exactly_iff.2 nofun
    simp only [Scanned, Paced, Scan.ruled, Scan.entered, Scan.plated, Bf16.single, Bf16.double, List.map, List.cons_append, List.nil_append,
      List.forall_mem_append, List.forall_mem_cons, both_all, rules_iff, exactly_iff, Summed, Firms, scanSites, Scan.factors, ys, List.getD_cons_zero,
      List.getD_cons_succ, List.not_mem_nil, Option.not_mem_none, false_imp_iff, implies_true, and_true, imp_and, Fl, fl, none, zs, xg, xs, bg, lows, outs,
      zSum, xSum, bcSum, outSum]
    constructor <;> intro h <;> casesm* _ ∧ _ <;> and_intros <;> with_reducible assumption
  refine .bind (.siteTable' [zs] zs.table VX X cX Names.bare nofun ⟨rfl, fun _ => rfl, List.forall_mem_singleton.2 ⟨rfl, add_comm 0 _, by listed⟩⟩)
    (fun _ _ => trivial) ?_
  rintro _ ⟨_ | ⟨Z', _ | _⟩, nz⟩; rename_i g
  refine .closeAfter (.reading bz fun wz _ _ => .bind (.equals' Z' (zSum i z) (by show z.point + 0 + 133 + 148 + 133 ≤ 547; omega) none nofun
    fun x k => ⟨k.1.2 _ (.head _), (Equals.sum _ ((k.1.1.2.tensor.mono (by amid)).mul (k.2.equals (ixs := scan.channels ++ each [Bf16.Frame.d Z])
      (.append (spX.mono (by amid)) (.one (.head _) .nil)))) (Dict.valid ((Bf16.Frame.d Z, channels) :: (onX ++ tokDict)))).congr fun _ _ _ => by
        simp [zSum, Bf16.times, Bf16.first, Bf16.weights, Bf16.long], .none⟩) (fun _ => id) fun _ _ =>
    .bind (.steps point bs) (fun _ k => k.1.1.1) fun w _ => .made makes_recent fun r hr =>
    .bind (.convolved xg xs point rfl (by simp [xg, xs, Scan.xGates, Scan.xs, Bf16.site, starts, wide, Bf16.entries]) rfl spX
      (fun _ => by simp [Scan.channels, shift, var_eq]) (Dict.valid _) (Dict.valid _) cX Names.bare bx bxt bxb)
      (fun x k => ⟨k.1.1.1.1.2, hr x k.1.1.1.1.1.2⟩) fun y₁ ⟨X', nx⟩ =>
    .bind (.nearest' X' rfl (xSum i) le_rfl fun x k => ⟨k.2.2.1, (k.2.1.mul (k.1.2.up.mono (by amid))).congr fun _ _ _ => (Dy.val_mul ..).symm⟩)
      (fun _ => id) fun a pa =>
    .bind (.convolved bg lows point rfl (by simp [bg, lows, Scan.bcGates, Scan.lows, Bf16.site, starts, wide, Bf16.entries]) rfl spB
      (fun _ => by simp [Scan.sides, shift, var_eq]) (Dict.valid _) (Dict.valid _) cB Names.bare bbc bbt bbb)
      (fun x k => ⟨k.1.1.1.1.1.1.2, hr x k.1.1.1.1.1.1.1.2⟩) fun y₂ ⟨B', nb⟩ => ?_)
  refine .weaken (fun x => (Based (Bf16.longData Z batch) x.W ∧ w.Is i x) ∧ (Equals x (onX ++ tokDict) g.value (zs.value.val x.W) ∧
    Equals x (onX ++ tokDict) a (xs.value.val x.W)) ∧ (Equals x (onBC ++ tokDict) y₂.1 (bg.value.val x.W) ∧ Spread x lows.table.table (tokGroups ++ bcGroups) y₂.2.table) ∧
    AllHomed name [zs, xg, xs, bg] x) (fun x ⟨⟨⟨⟨⟨⟨⟨h, sz⟩, _⟩, hz, lz⟩, hw⟩, gx⟩, hx, lx⟩, gb⟩ => ⟨⟨h.1.1, hw⟩, ⟨(hz.1 (show "value" ∈ (Scan.gates ⟨0, 0⟩ ⟨0, 0, 0, false⟩ 0).roles by decide)).equals X, hx.equals X⟩, ⟨gb.1, gb.2.1⟩, ?_⟩) ?_
  · simp only [AllHomed, List.forall_mem_cons]
    exact ⟨Z'.homed ((nz _ (.head _)).trans (slash (k := "scan_z"))) lz (sz _ (.head _)), gx.2.2, X'.homed nx lx gx.2.1, gb.2.2, nofun⟩
  refine .bitTable ⟨Fl.a, Fl.ixs⟩ VF F cF Names.bare fun t ft _ => .statesOf VF (T := Fl) (a := 0) ((ft.field _).trans rfl) ft.good ⟨by decide, ft.width.ge⟩ rfl
    (fun x k => k.2.onto_left ft.width) fun p _ hp => .bitTable ⟨Fl.b, Fl.ixs⟩ VF F cF Names.bare fun t' ft' _ => ?_
  have G := B'.laid.value.1
  have hot x h {c} (f : ℕ → ℚ) (v : ℕ → ℤ) (e : ∀ j ≤ 252, f j = v j / 2 ^ c) (d : ∀ j, Dyad (f j)) :
      Equals x floorDict (p f) (Spec.Dy.val x.W · ⟨(Lin.pick 0 252 v).on Fl, c⟩) := (hp x h f d).congr fun _ _ _ => by
    simp only [Spec.Dy.val, Bf16.Mix.ex_val, Lin.pick, Lin.val_add, Lin.val_const, Lin.val_weighed, e 0 (by omega)]; push_cast
    rw [add_div, sum_div]; exact congrArg _ (sum_congr rfl fun j l => by rw [e _ (mem_range.1 l)]; ring)
  have down j (l : j ≤ 252) : (2 : ℚ) ^ 133 / 2 ^ j = (2 ^ (252 - j) : ℤ) / 2 ^ 119 := by
    obtain ⟨k, u⟩ := Nat.exists_eq_add_of_le l
    rw [show 252 - j = k by omega, div_eq_div_iff (by positivity) (by positivity), Int.cast_pow, Int.cast_ofNat, ← pow_add 2 k j, add_comm k, ← u, ← pow_add]
  have cut a c e (W : Spec.World) : Spec.Dy.val W e ⟨a, c⟩ = a.val W e * 2 ^ (-c : ℤ) := by simp [Spec.Dy.val, div_eq_mul_inv]
  rw [G.sized]
  refine .stored G.axes.2.1 fun bc _ _ hb => .bind (.counted B' rfl (bcSum i) le_rfl fun x k => ⟨k.1.1.2.2.1.2, (k.1.1.2.2.1.1.mul
    ((hot x k.1 _ _ down fun j => dyad_iff.2 ⟨j, 2 ^ 133, by simp; norm_num⟩).mono (by amid))).congr fun _ _ _ => (Dy.val_mul ..).symm⟩) (fun _ => id) fun _ _ =>
    .exact VF _ (fun x k => ?_) (.bind (.siteTable' [outs] outs.table VX X cX Names.bare nofun ⟨rfl, fun _ => rfl,
      List.forall_mem_singleton.2 ⟨rfl, add_comm 0 _, by listed⟩⟩) (fun _ _ => trivial) ?_)
  · have h := Equals.sum _ (((k.2.1.2.equals (ixs := lows.table.ixs) B).mono (by amid) : Equals x ((Scan.states, Mixed.states) :: floorDict) _ _)) (Dict.valid _)
    have o := (k.1.2.onto_right (T := Fl)).run (a := 252) (first := 0) (n := 8) rfl ft'.width.ge
    rw [ft'.field]
    exact (((h.add ((hp x k.1.1).among _).equals).sub .ofNat).sub o.equals).congr fun _ _ _ => by simp [Bf16.Site.part]; ring
  rintro _ ⟨_ | ⟨O', _ | _⟩, no⟩; rename_i o
  refine .reading bskip fun ws _ _ => ?_
  let P (x : Both) := ((Based (Bf16.longData Z batch) x.W ∧ w.Is i x) ∧
    Equals x floorDict (p fun j => 2 ^ j / 2 ^ 133) (Spec.Dy.val x.W · ⟨(Lin.pick 0 252 (2 ^ ·)).on Fl, 133⟩)) ∧
    (Equals x (onX ++ tokDict) g.value (zs.value.val x.W) ∧ Equals x (onX ++ tokDict) a (xs.value.val x.W)) ∧
    (Equals x (onBC ++ tokDict) bc ((lows.part "size").val x.W) ∧ Equals x headDict ws ((Bf16.weights i "scan_skip" (each scan.heads')).val x.W)) ∧
    Spread x outs.table.table (tokGroups ++ xGroups) o.table ∧ AllHomed name [zs, xg, xs, bg, lows] x
  refine .weaken P (fun x ⟨⟨⟨⟨k, _⟩, ⟨size, _⟩, l⟩, so⟩, hs⟩ => ⟨⟨k.1.1, hot x k _ _ (by simp) fun j => ?_⟩, k.1.2.1, ⟨(size.equals B).of_has hb,
      hs.equals (.one (.head _) (.one (by simp) .nil))⟩, so _ (.head _), List.forall_mem_append.2 ⟨k.1.2.2.2,
      List.forall_mem_singleton.2 (B'.homed nb l k.1.2.2.1.2)⟩⟩) ?_
  · exact dyad_iff.2 ⟨133, 2 ^ j, by simp⟩
  refine .naming VH (spells_heads fun _ => id) (by simp [Dict.axes, -List.perm_cons]; axes_perm) _ le_rfl (fun x k => (k.1.1.2.query.mul (.two (z := 19))).congr fun _ _ _ => by simp [Spec.Dy.val, Spec.Dy.whole]) <|
    .naming VF F (by simp [Dict.axes, -List.perm_cons]; axes_perm) _ le_rfl (fun x k => k.1.1.2) <|
    .naming (Dict.valid (keyDict ++ headDict)) (g := headGroups ++ [[keySpan], [Model.key]]) (spells_tok (by amid) (.one (by simp) (.one (by simp)
      (.one (by simp) (.one (by simp) .nil))))) (by simp [Dict.axes, -List.perm_cons]; axes_perm) _ le_rfl (fun x k => k.1.1.1.1.2.windows) <|
    .naming VH (spells_heads fun _ => id) (by simp [Dict.axes, -List.perm_cons]; axes_perm) _ le_rfl (fun x k => (k.1.1.1.1.1.2.octave.mul (.two (z := 40))).congr fun _ _ _ => by simp [Spec.Dy.val, Spec.Dy.whole]) <|
    .made (makes_store fun v m => (Names.bare : Bare (card :: [] ++ tokens.tail ++ ofX)) v (pa.1.subset m)) fun y hy => ?_
  have val (x : Both) (k : (((P x ∧ x.Nil (ys.getD 0 0)) ∧ x.Nil (ys.getD 1 0)) ∧ x.Nil (ys.getD 2 0)) ∧ x.Nil (ys.getD 3 0)) :
      Equals x (onX ++ tokDict) y ((scan.byNames batch i).val x.W) := by
    obtain ⟨⟨⟨⟨⟨⟨⟨-, W⟩, u⟩, ⟨-, hx⟩, ⟨bc, skip⟩, -⟩, q⟩, n⟩, r⟩, o⟩ := k
    have skip := skip.mul W.down
    refine (Equals.scanOf (s := ⟨_, _, _, _, _, _, _, 1⟩) hx bc (W.query.congr fun _ e m => ?_) (W.octave.congr fun _ e m => ?_)
      (fun c le => ((u.named n).fix _ VF le).congr fun _ _ _ => ?_) (W.windows.named r) (skip.congr fun _ _ _ => by rw [cut _ 14]; simp [mul_assoc])).of_has
      (fun θ φ => hy (by simp [Scan.all.V, hx.1, bc.1, W.query.1, W.octave.1, u.1, W.windows.1, skip.1, (Equals.ofNat (x := x) (D := []) (k := 1)).1]) θ φ)
    · rw [Dy.val_mul, sub_eq_zero.1 ((Dy.val_sub ..).symm.trans (q e m.ok)), cut _ 19]; simp
    · rw [Dy.val_mul, sub_eq_zero.1 ((Dy.val_sub ..).symm.trans (o e m.ok)), cut _ 40]; simp
    · simp [Scan.units, Bf16.long, Dy.val_leaf, Scan.floors, Nemotron.row, update_of_ne, var_eq]
  refine .naming VX X (by simp [Dict.axes, xGroups, -List.perm_cons]; axes_perm) _
    (show max (0 + 19 + 133 + (16 + (0 + 40 + 133) + 0 + 133)) (133 + 0 + 14 + 133) ≤ 474 by decide) val (.bind (.floored O' rfl (outSum i) (show 180 + 474 ≤ 654 by decide) fun x k => ⟨k.1.1.1.1.1.2.2.2.1,
    (k.1.1.1.1.1.2.1.1.mul ((val x k.1).named k.2)).congr fun _ _ _ => (Dy.val_mul ..).symm⟩) (fun _ => id) fun u _ =>
    .bind (.normOn i "norm_scan" "scan_numbers" outs.value (D := groupDict) (E := onX.tail) (g := tokGroups ++ [[group]]) bnum bgain (Dict.valid _)
      (Dict.valid ([(scan.member, members), (Scan.lane64, headChannels)] ++ groupDict)) (Dict.valid _) (by simp [Dict.axes, ofX, scanHeads])
      (spells_tok (by amid) (.one (.head _) .nil)) (covers_of (.of_eq rfl)) Names.bare)
      (fun x k => ⟨k.1.1.1.1.1.1.1.1.1, (k.2.1.equals X).mono (by simp only [List.tail]; amid)⟩) fun m e => .closeAfter (.reading bout fun wo _ _ =>
      .pure trivial fun x ⟨⟨⟨k, hu, lu⟩, factor, gain⟩, out⟩ => ⟨?_, List.forall_mem_append.2 ⟨k.1.1.1.1.1.2.2.2.2, List.forall_mem_singleton.2
        (O'.homed ((no _ (.head _)).trans (slash (k := "scan_g"))) lu k.1.1.1.1.1.2.2.2.1)⟩⟩))
  refine Equals.sums onX (D := streamDict) (.congr (((((e ▸ hu.equals X).mono (by amid)).mul (factor.mono (by amid))).mul
    (gain.equals (spX.mono (by amid)))).mul .two |>.mul (out.equals (.one (v := Bf16.Frame.d Z) (by simp) (spX.mono (by amid))))) fun _ _ _ => ?_) (Dict.valid _)
    (by simp [Dict.axes, ofX, scanHeads])
  simp only [Dy.val_mul, Dy.val_two]; rfl
end Readable.Direct.Dy
