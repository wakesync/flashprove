-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Public tensors on positions and keys. -/
import Mixed.Bits
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Finset Function Readable.Model Model Readable.Bfloat Bfloat Readable.Mixed Mixed
open Bf16.Mix (Scan)
open Nemotron (Axis.keyspan Axis.key)
variable [Setting] [M : Mixed] [S : Short] [T : Spanned] [K : Scans] {x : Both} {D E : Dict} {a : Tensor.V} {key : String} {η : Place} {e : Env}
  {A B : Axes} {u v : Var}
theorem Match.earlier (m : Match (keyDict ++ E ++ tokDict) η e) (V : Dict.Valid (keyDict ++ E ++ tokDict)) :
    Match (E ++ tokDict) (η ∘ newName position keys) (update (update e batch.span (e (Axis.keyspan batch))) Spec.pos (e Axis.key)) := by
  have size : ∀ p ∈ position.zip keys, p.1.size = p.2.size := by simp [position_eq, keys, span, keySpan, axis, Outline.spans]; rfl
  have ne := Names.nodup tokens; simp only [tokens, position_eq, List.nodup_cons, List.mem_cons, not_or] at ne
  have old w (h : w ≠ span) (k : w ≠ Model.pos) : newName position keys w = w := by
    simp [newName, position_eq, keys, List.lookup, beq_false_of_ne h, beq_false_of_ne k]
  refine ⟨fun w z => size_newName size w ▸ m.range _ (size_newName size w ▸ z), (m.ok.update (v := batch.span) (m.ok (Axis.keyspan batch))).update (v := Spec.pos) (m.ok Axis.key), fun q h => ?_⟩
  refine ⟨?_, (m.same q (by rw [List.append_assoc]; exact List.mem_append_right _ h)).2⟩
  obtain h | h := List.mem_append.1 h
  · have p := (List.nodup_append.1 (List.map_append ▸ V.vars)).2.2 q.1 (List.mem_map_of_mem (List.mem_append_right _ h))
    have r w (z : w ∈ q.2) := (List.nodup_append.1 (List.flatMap_append ▸ (show List.Nodup (List.flatMap ..) from V.nodup))).2.2 w (List.mem_flatMap.2 ⟨q, List.mem_append_right _ h, z⟩)
    rw [update_of_ne (p _ (by simp)), update_of_ne (p _ (by simp)), (m.same q (by simp [h])).1]
    exact index_congr fun w z => congrArg η (old w (r w z _ (by simp)) (r w z _ (by simp))).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · simp [Spec.pos, Batch.slot, Batch.span, old slot ne.2.1.1 ne.2.1.2.1, m.one batch.slot slot]
  · simp [Spec.pos, Batch.card, Batch.span, old card ne.1.2.1 ne.1.2.2.1, m.one batch.card card]
  · simp [Spec.pos, Batch.span, newName, position_eq, keys, m.one (Axis.keyspan batch) keySpan]
  · simp [newName, position_eq, keys, List.lookup, beq_false_of_ne (Ne.symm ne.2.2.1.1), m.one Axis.key Model.key]
omit [Setting] in
theorem val_atKey (o : Ok e) (z : Spec.Ex) (W) :
    (Scan.atKey batch z).val W e = z.val W (update (update e batch.span (e (Axis.keyspan batch))) Spec.pos (e Axis.key)) := by
  have a : e (Axis.keyspan batch) < batch.span.top + 1 := Nat.lt_succ_of_le (o _)
  have b : e Axis.key < Spec.pos.top + 1 := Nat.lt_succ_of_le (o _)
  simp [Scan.atKey, Ex.sums, Spec.pos, Batch.span, Axis.key, Axis.keyspan] at a b ⊢
  simp [a, b]
theorem Equals.earlier {z : Spec.Dy} (h : Equals x (E ++ tokDict) a (z.val x.W)) (V : Dict.Valid (keyDict ++ E ++ tokDict)) :
    Equals x (keyDict ++ E ++ tokDict) (earlier.V a) ((Scan.ofKey batch z).val x.W) :=
  .of (h.has.rename Names.bare Names.bare (by simp [position_eq, keys, span, keySpan, axis, Outline.spans]; rfl)) fun _ _ m =>
    (h.2 _ _ (m.earlier V)).trans (by simp only [Scan.ofKey, Dy.val, val_atKey m.ok])
theorem Is.atKey {z : Spec.Ex} (h : Is x (E ++ tokDict) a (z.val x.W)) (V : Dict.Valid (keyDict ++ E ++ tokDict)) :
    Is x (keyDict ++ E ++ tokDict) (earlier.V a) ((Scan.atKey batch z).val x.W) :=
  ((Equals.earlier (z := .whole z) (h.equals.congr fun _ _ _ => by simp) V).congr fun _ _ _ => by simp [Scan.ofKey, Dy.val, Dy.whole]).is
omit [Setting] in
theorem Based.known {W} (d : Based (scan.data batch) W) (k : ℕ) {ixs tops f} (h : (scan.data batch)[k]? = some (⟨.data, 0, key⟩, tops, f))
    (o : Ok e) (s : List.Forall₂ (· ≤ ·) ((ixs.map Spec.Ix.on).map (·.top)) tops := by simp [Spec.Ix.top]) :
    (Scan.known key ixs).val W e = f (vals e (ixs.map .on)) := d.data _ (List.mem_of_getElem? h) _ (vals_le o s)
theorem makes_pairs (k : ℕ) {b p} (h : (scan.data batch)[k]? = some (⟨.data, 0, key⟩, [u.top, v.top], Scan.truth p)) (m : (u, [b]) ∈ D ∧ (v, B) ∈ D)
    {l} [Names (b :: B) l] : Makes (pairs.V b B p) fun y => ∀ x : Both, Based (scan.data batch) x.W → Is x D y ((Scan.known key [[u], [v]]).val x.W) :=
  (makes_marking Names.bare).bind fun y s => .pure fun x d => .shows s fun η e q => by
    have lt : index B η < Readable.volume B := index_lt q.range (by rw [(q.same _ m.2).2]; omega)
    rw [d.known k h q.ok]
    simp [Scan.truth, index, Nat.mul_add_div (Nat.zero_lt_of_lt lt), Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, q.one u b m.1, q.get m.2]
theorem makes_lookingBack (k : ℕ) {n p vs distance l} [Names (A ++ [Model.pos] ++ [back, Model.key]) l]
    (h : (scan.data batch)[k]? = some (⟨.data, 0, key⟩, [n, 63], Scan.truth p)) (V : Dict.Valid ((Scan.back, [back]) :: (E ++ keyDict ++ tokDict)))
    (s : Spells (E ++ keyDict ++ tokDict) [.on (vs ++ [Spec.pos])] [A ++ [Model.pos]]) (top : (Spec.Ix.on (vs ++ [Spec.pos])).top ≤ n)
    (is : ∀ i < Readable.volume A * 32, ∀ j, p i j ↔ j = (i % 32 + 64 - distance (i / 32)) % 64) (pos : 0 < Readable.volume A) :
    Makes (lookingBack.V A distance) fun a => ∀ x : Both, Based (scan.data batch) x.W →
      Is x (E ++ keyDict ++ tokDict) a ((Scan.lagged batch key vs).val x.W) := by
  refine (makes_pairs 0 (u := Scan.back) (v := batch.span) (D := _ :: (E ++ keyDict ++ tokDict)) (b := back) rfl (by simp)).bind fun a p =>
    (makes_mapOf' (A := [back, span]) Names.bare).bind fun b ⟨q, _⟩ => (makes_mapOf' (B := [back, Model.key]) Names.bare).bind fun c ⟨r, _⟩ =>
    .pure fun x d => (Is.sum _ (((p x d).mul (.shows q (g := (Scan.known "scan/back" [[Scan.back, batch.span], [Axis.keyspan batch]]).val x.W) fun η e m => ?_)).mul
      (.shows r (g := (Scan.known key [vs ++ [Spec.pos], [Scan.back, Axis.key]]).val x.W) fun η e m => ?_)) V).congr fun _ _ _ => by
      simp [Scan.lagged, K.flat]
  · have lt := index_lt (A := [back, span]) m.range (by simpa [back, span, axis, Outline.spans] using S.spans)
    have s : Spells (_ :: (E ++ keyDict ++ tokDict)) [.on [Scan.back, batch.span], .on [Axis.keyspan batch]] [[back] ++ [span], [keySpan]] := .two (.head _) (by simp) (.one (by simp) .nil)
    rw [d.known 1 rfl m.ok (by have := S.spans; simp [Spec.Ix.top, KL.volume, KL.tops, Batch.span]; omega), List.map, List.map, List.map, s η e m]
    simp [Scan.truth, show index [back, span] η < 2 * M.spans by simpa [back, span, axis, Outline.spans] using lt]
  · have lt := index_lt (A := A ++ [Model.pos]) m.range (by rw [volume_append]; exact Nat.mul_pos pos (by decide))
    have s : Spells _ ([.on (vs ++ [Spec.pos])] ++ [.on [Scan.back, Axis.key]]) ([A ++ [Model.pos]] ++ [[back] ++ [Model.key]]) :=
      (s.mono (List.subset_cons_self ..)).append (.two (.head _) (by simp) .nil)
    rw [volume_append] at lt
    rw [d.known k h m.ok (by exact .cons top (.cons (by decide) .nil)), List.map, List.map, List.map]
    erw [s η e m]
    simp [Scan.truth, is _ lt, show index (A ++ [Model.pos]) η < Readable.volume A * 32 from lt]
theorem makes_recent : Makes (lookingBack.V [tap] (3 - ·)) fun a => ∀ x : Both, Based (scan.data batch) x.W →
    Is x ((Scan.tap, [tap]) :: keyDict ++ tokDict) a ((Scan.lagged batch "scan/recent" [Scan.tap]).val x.W) :=
  makes_lookingBack 2 (E := [(Scan.tap, [tap])]) rfl (Dict.valid _) (.two (.head _) (by simp) .nil) (by decide)
    (fun i (h : i < 128) j => by simp; omega) (by decide)
theorem makes_last : Makes (lookingBack.V [] 1) fun a => ∀ x : Both, Based (scan.data batch) x.W →
    Is x (keyDict ++ tokDict) a ((Scan.lagged batch "scan/last" []).val x.W) :=
  makes_lookingBack 3 (E := []) rfl (Dict.valid _) (.one (by simp) .nil) (by decide) (fun i (h : i < 32) j => by simp; omega) (by decide)
end Readable.Direct.Dy
