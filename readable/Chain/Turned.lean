-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Turned queries and keys of long requests. -/
import Chain.Reach
import Dyadic.Nearest
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Far Model Bfloat Readable.Model Readable.Bfloat Readable.Chain Chain Function
open Finset (range sum_congr mem_range)
open Bf16 (Frame channel times plainSums)
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.V.val Tensor.rename.V
variable [M : Readable.Far] [Setting] [Booked] [S : Lengthy] {i : ℕ} {x : Both} {C : Common.V} {name key turn : String}
    {H : Known}
local notation "Z" => M.frame
omit [Setting] [Booked] in
theorem angles_eq : angles.take 2 = [span, Model.pos] := by
  have : Frame.turns Z = 32 * M.spans := Seated.ok.2.2.1
  simp [angles, this, span, Outline.spans]
theorem Yields.turnedBy {y s v A n z scale l} [Names A l] (u T : Spec.Dy) (h : Sited (channelDict v A) (tokGroups ++ [A,
    coordinates])
      (card :: [] ++ tokens.tail ++ (A ++ coordinates)) false s y) (e : s.entry = Bf16.turnedEntry) (p : z.point = 133 ∧
          T.point ≤ 680)
    (V : Dict.Valid ((Frame.d Z, channels) :: (Bf16.other, [other]) :: channelDict v A))
    (b : Booked.float s!"{name}/{s!"turn_{key}"}" ⟨.long, i, turn⟩ [angles.take 2, pairs, [trig], [Bfloat.half]])
    (c : Booked.float s!"{name}/{key}" ⟨.long, i, key⟩ [A, coordinates, channels]) (plain)
    (k : ∀ x, H x → (C.Is x ∧ Normed.V.Is n i "norm1" "gain1" z x) ∧ Spread x s.table.table (tokGroups ++ [A, coordinates])
        y.table ∧
      Equals x tokDict scale (u.val x.W) ∧ ∀ e, Ok e →
        (Spec.Dy.sum Bf16.other (turning slotted i turn 133 * u * plainSums batch i plain v Bf16.other)).val x.W e = T.val x.W
            e) :
    Yields H (turned.V alone.V name ⟨0, 0, 0, C.rotation⟩ key y n scale) (fun _ => True) (⟨.long, i, plain⟩ :: s.roles.map s.name)
      (fun x => x.Nil (plainSums batch i plain v - times Z i (Bf16.first Z batch i z) key (channel v)) ∧ Summed false s T x)
          fun _ _ => True := by
  unfold turned.V; rw [angles_eq] at b
  refine .reading b fun w _ _ => ?_
  extract_lets t go any; rw [if_neg (c := angles.head! ≠ span) (not_not.2 (List.cons.inj angles_eq).1)]
  have sp {u D} (a : (u, [side]) ∈ D) (s : (v, A) :: (Bf16.pair, pairs) :: tokDict ⊆ D) : Spells D _ (tokGroups ++ ([A,
      coordinates] ++ [])) :=
    spells_tok (fun _ m => s (by simp [m])) (spells_channel (v := v) (s (by simp)) (s (by simp)) a .nil)
  refine .reading c fun a _ _ => .sums h.good.axes.2.1 fun q ax P val => .title (a := q) h.valid (sp (by simp) (by amid))
      h.covers P (ax ▸ fun _ => id) _
    (fun x m => ((k x m.1.1).1.2.tensor.times m.2 (V.sub (by simp))).of_has val) (fun x _ e _ => grid_of_point ?_ ..)
    (Declares.mono (Yields.nearest h (e ▸ rfl) T (e ▸ p.2) fun x m => ⟨(k x m.1.1.1).2.1, ?_⟩) fun _ _ q => ⟨trivial, q.2.1,
        q.2.2.1, fun _ _ => trivial⟩)
  · show z.point + 0 + 133 + 148 + 133 ≤ _; omega
  obtain ⟨⟨c, -⟩, -, scale, same⟩ := k x m.1.1.1
  have far : side ∉ Dict.axes ((v, A) :: (Bf16.pair, pairs) :: tokDict) := (List.nodup_cons.1 ((List.Perm.flatMap_right _
    (List.perm_middle (l₁ := [_, _]))).nodup_iff.1 V.tail.tail.nodup)).1
  have r := (m.2.equals (sp (.head _) (by amid))).renamed (v := Bf16.other) (q := other) far rfl
  have t : Equals x ((batch.span, [span]) :: spinDict) _ ((turning slotted i turn 133).val x.W) :=
    .congr (.sums [(Bf16.trig, [trig]), (Bf16.half, [Bfloat.half])] (z := .leaf _ _ 133 * .whole _) (A := [trig, Bfloat.half])
      (.congr (.mul (m.1.1.2.equals (.two (A := [_]) (B := [_]) (v := batch.span) (w := Spec.pos) (by simp) (by simp) (.one
          (v := Bf16.pair) (by simp)
        (.one (.head _) (.one (.tail _ (.head _)) .nil))))) (c.rotation.2.equals.mono (by amid))) fun _ _ _ => by
        rw [Spec.Dy.val_mul, Spec.Dy.val_whole]) (Dict.valid _) (.refl _)) fun _ e _ => by exact congrArg (Spec.Dy.val x.W e) rfl
  refine ((((t.mono (by amid)).mul (scale.mono (by amid))).mul (r.mono (by amid))).sum _ V.tail).congr fun η e m => ?_
  rw [← same e m.ok, Spec.Dy.val_sum]; simp only [Spec.Dy.val_mul]; rfl
end Readable.Direct.Dy
