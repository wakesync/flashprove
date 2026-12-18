-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Sums over the rows, keys and tiles of a piece are those of KL.Every.Device. -/
import Direct.LongTiles
import Direct.AttentionScores
import KL.EverySums
noncomputable section
namespace Readable.Direct
set_option linter.unusedSectionVars false
open KL.Ten hiding piece
open KL KL.Spec Model Long Function Finset Every
open Nemotron (tok each earlier Axis.keyspan Axis.key)
open Llama (pA cA)
variable [Setting] [Booked] [M : Model]
abbrev siteOf (n s : ℕ) (f : Bool) : Every.Site := ⟨wholeBatch, n, s, f⟩
abbrev turnedHeads : Axes := card :: ownHeads
abbrev longKeys : List Axes := longGroups piece ++ [turnedHeads, [pair], coordinate]
abbrev longQueries : List Axes := longGroups piece ++ [[Model.query], turnedHeads, [pair], coordinate]
/-- All but the span. -/
abbrev restDict : Dict := [(wholeBatch.card, []), (wholeBatch.slot, [slot]), (Spec.pos, [Model.pos]), (gA, [Model.query]),
    (hA, turnedHeads)]
abbrev inHead : Dict := [(pA, [pair]), (cA, coordinate)]
abbrev onSpan : Var × Axes := (wholeBatch.span, piece :: cardSpans)
abbrev onKey : Var × Axes := (Axis.key, [Model.key])
abbrev turnedDict : Dict := longDict piece
def Totalled (y : Both) (z z' z'' : Spec.Ex) (r : Tensor.V × Tensor.V × Tensor.V) : Prop := Is y (headOn turnedHeads turnedDict)
    r.1 (z.val y.W) ∧
  Is y (headOn turnedHeads turnedDict) r.2.1 (z'.val y.W) ∧ Is y (queryOn turnedHeads turnedDict) r.2.2 (z''.val y.W)
omit [Setting] [Booked] M in
theorem map_newName_self {A B : Axes} (h : A.Nodup) (l : A.length = B.length) : A.map (newName A B) = B := by
  induction A generalizing B <;> rcases B with _ | ⟨b, B⟩ <;> first | rfl | cases l | skip
  rename_i a A ih; obtain ⟨n, h⟩ := List.nodup_cons.1 h
  refine List.cons_eq_cons.2 ⟨by simp [newName], (List.map_congr_left fun c m => ?_).trans (ih h (Nat.succ.inj l))⟩
  simp [newName, List.lookup_cons, beq_false_of_ne (show c ≠ a from fun e => n (e ▸ m))]
omit [Setting] [Booked] M in
def Mapped (Z : Every.Site) (q : Every.Piece) (W : Spec.World) : Prop := ∃ K l, Z.Cover K l ∧ q ∈ l ∧ Spec.Based (Z.data l) W
variable {n s : ℕ} {f : Bool} {q : Every.Piece} {x : Tiles.V} {entry tile row : Axes} {y : Both} {D : Dict} {a b : Tensor.V}
    {z : Spec.Ex} {i k : ℕ}
local notation "Z" => siteOf n s f
theorem Mapped.reads {W} (G : Mapped Z q W) : Site.Reads Z W q := let ⟨_, _, C, m, h⟩ := G; Site.reads C h m
namespace Tiling
variable (T : Tiling (siteOf n s f) q x entry tile row) (G : Mapped (siteOf n s f) q y.W)
include T G
theorem isRows : Is y [(q.entry, entry), (Site.row Z, row), onSpan] x.rows ((Site.rows Z q).val y.W) :=
  (T.rows y).congr fun _ e m => (G.reads.rows e m.ok).symm
theorem toRows (h : Is y (onSpan :: D) a (z.val y.W)) (V : Dict.Valid (onSpan :: D)) (u : [(q.entry, entry), (Site.row Z, row)]
    ⊆ D) :
    Is y D (Tensor.summed.V (x.rows * a) (piece :: cardSpans)) ((Device.toRows Z q z).val y.W) :=
  (((T.isRows G).mono (by simpa using ⟨.inr (u (by simp)), .inr (u (by simp))⟩)).mul h).sum _ V
theorem fromRows (h : Is y ((Site.row Z, row) :: (q.entry, entry) :: D) a (z.val y.W))
    (V : Dict.Valid ([(q.entry, entry), (Site.row Z, row)] ++ onSpan :: D)) :
    Is y (onSpan :: D) (Tensor.summed.V (x.rows * a) x.on) ((Device.fromRows Z q z).val y.W) :=
  (Is.sums _ (((T.isRows G).mono (by inside)).mul (h.mono (by inside))) V (by simp [T.lined, Dict.axes])).congr fun _ _ _ => by
    rw [Device.fromRows, Spec.val_sums]; rfl
theorem under (U : Dict.Valid ((Site.row Z, row) :: D)) (V : Dict.Valid ((Site.tile Z q.own, tile) :: D)) (h : Is y
    ((Site.row Z, row) :: D) a (z.val y.W)) :
    Is y ((Site.tile Z q.own, tile) :: D) (Tiles.spread.V x a) ((Spec.Ex.sum (Site.row Z) (Site.inRow Z q.own * z)).val y.W) :=
  let ⟨_, _, C, m, d⟩ := G; (T.spread U V h).congr fun _ _ u => (Device.val_under C m d u.ok).symm
theorem count (U : Dict.Valid ((Site.row Z, row) :: onKey :: D)) (V : Dict.Valid ((Site.tile Z q.own, tile) :: onKey :: D))
    (h : Is y ((Site.tile Z q.own, tile) :: onKey :: D) a (z.val y.W)) :
    Is y ((Site.row Z, row) :: D) (Tiles.gathered.V x a) ((Device.count Z q z).val y.W) :=
  (T.gathered U V h).congr fun _ e m => sum_congr rfl fun u hu => sum_congr rfl fun j hj => by
    rw [List.foldr_nil, Ex.val_mul, G.reads.inRow _ ((m.ok.update (mem_range_succ_iff.1 hu)).update (mem_range_succ_iff.1
        hj))]; simp
variable [Spread8]
theorem above (h : Is y (headOn turnedHeads turnedDict) a (z.val y.W)) : Is y ((Site.row Z, row) :: (q.entry, entry) :: restDict)
    (Tensor.summed.V (x.rows * a) (piece :: cardSpans)) ((Device.toRows Z q z).val y.W) :=
  have := T.entryNames; have := T.entrySize; have := T.rowNames; have := T.rowSize
  T.toRows G (h.mono (by inside)) (Dict.valid _) (by inside)
theorem back {c} {z' z'' : Spec.Ex} :
    let L := (Site.row Z, row) :: (q.entry, entry) :: restDict; let up a := Tensor.summed.V (x.rows * a) x.on
    Is y L a (z.val y.W) ∧ Is y L b (z'.val y.W) ∧ Is y ((Site.row Z, row) :: (inHead ++ (q.entry, entry) :: restDict)) c
        (z''.val y.W) →
    Totalled y (Device.fromRows Z q z) (Device.fromRows Z q z') (Device.fromRows Z q z'') (up a, up b, up c) := fun k =>
  have := T.entryNames; have := T.entrySize; have := T.rowNames; have := T.rowSize
  ⟨(T.fromRows G k.1 (Dict.valid _)).mono (by inside), (T.fromRows G k.2.1 (Dict.valid _)).mono (by inside),
    (T.fromRows (D := inHead ++ restDict) G (k.2.2.mono (by inside)) (Dict.valid _)).mono (by inside)⟩
variable (P) [S : ByHeads P]
include S
/-- The keys of a tile. -/
theorem asKey {key} (h : Named y (cellName i key) longKeys a) :
    Is y ((Site.tile Z q.own, tile) :: onKey :: (inHead ++ (q.entry, entry) :: restDict))
      (Tensor.summed.V (x.column * Tensor.rename.V a position (keySpans ++ [Model.key])) keySpans) fun e => y.W (cellName i key)
          [e wholeBatch.card,
        e wholeBatch.slot, 32 * n * (q.chunks (e q.entry)).2 + Device.keyAt Z q (e (Site.tile Z q.own)) (e Axis.key), e hA,
            e pA, e cA] := by
  have := T.entryNames; have := T.entrySize; have := T.tileNames; have := T.tileSize; have := stands_keySpans P; have :=
      names_keySpans P
  have p : position = piece :: cardSpans ++ [Model.pos] := congrArg (· ++ [Model.pos]) S.spanAxes
  have sp : Spells ((Axis.keyspan wholeBatch, piece :: cardSpans) :: (Axis.key, [Model.pos]) :: (wholeBatch.card,
      []) :: (wholeBatch.slot, [slot]) ::
      (hA, turnedHeads) :: inHead) (earlier wholeBatch [hA, pA, cA]) longKeys :=
    .one (by simp) (.one (by simp) (.two (by simp) (by simp) (.one (by simp) (.one (by simp) (.one (by simp) .nil)))))
  have same {C : Axes} (s : C ⊆ slot :: pair :: (turnedHeads ++ coordinate)) : C.map (newName position (keySpans ++
      [Model.key])) = C :=
    map_newName_off fun a m => p ▸ Names.disjoint _ (piece :: cardSpans ++ [Model.pos]) (by decide +kernel) a (s m)
  have all : position.map (newName position (keySpans ++ [Model.key])) = keySpans ++ [Model.key] :=
    map_newName_self (p ▸ Names.nodup _) (by simp [p, keySpans, S.spanAxes])
  have two := List.append_inj' ((List.map_append ..).symm.trans (p ▸ all :)) rfl
  have r := (h.is sp).rename (A := position) (B := keySpans ++ [Model.key]) (E := (Axis.keyspan wholeBatch, keySpans) ::
      (Site.tile Z q.own, tile) :: onKey ::
    (inHead ++ (q.entry, entry) :: restDict)) (p ▸ Names.bare) Names.bare
    (by simp [p, keySpans, S.spanAxes, cardSpans, axis]; exact ⟨rfl, rfl⟩) (by
      simp only [List.forall_mem_cons]
      rw [same (C := [slot]) (by simp), same (C := turnedHeads) (by inside), same (C := [pair]) (by simp), same (C :=
          coordinate) (by inside), p, two.1, two.2]
      simp)
  refine ((((T.column y).mono (by inside)).mul r).sum _ (Dict.valid _)).congr fun _ e m => ?_
  obtain ⟨_, _, C, u, -⟩ := G
  have := (C.at_le u m.ok (Nat.le_sub_one_of_lt (Site.spot_le C.ok (m.ok (Site.tile Z q.own))).2.2.1)).2
  simp [Nemotron.earlier, Device.keyAt, Nat.lt_succ_of_le this, mul_add, mul_assoc, add_assoc, Batch.card, Batch.slot]
theorem score {E : Device} (one : E.boost = 1) (h : Named y (cellName i "q") longQueries a) (h' : Named y (cellName i "k")
    longKeys b) :
    Is y ((Site.tile Z q.own, tile) :: onKey :: (q.entry, entry) :: restDict) (Tensor.summed.V (Tiles.spread.V x
        (Tensor.summed.V (x.rows * a) M.spanAxes) *
      Tensor.summed.V (x.column * Tensor.rename.V b position (keySpans ++ [Model.key])) keySpans) (pair :: coordinate))
          ((E.score Z i q).val y.W) := by
  have := T.entryNames; have := T.entrySize; have := T.tileNames; have := T.tileSize; have := T.rowNames; have := T.rowSize
  have sp : Spells (onSpan :: (Site.row Z, row) :: (inHead ++ (q.entry, entry) :: restDict)) (Device.Q Z) longQueries :=
    (spells_long.mono (by inside)).append (.one (by simp) (.one (by simp) (.one (by simp) (.one (by simp) .nil))))
  have r := T.toRows G (h.is sp) (Dict.valid _) (by inside)
  have r := T.spread (D := inHead ++ (q.entry, entry) :: restDict) (Dict.valid _) (Dict.valid _) r
  rw [S.spanAxes]
  refine (((r.mono (by inside)).mul ((T.asKey G P h').mono (by inside))).sums inHead (Dict.valid _) (by simp [Dict.axes])).congr
      fun _ e m => ?_
  obtain ⟨_, _, C, u, d⟩ := G
  rw [Device.val_score C u d m.ok, one, one_mul]
  refine sum_congr rfl fun p hp => sum_congr rfl fun c hc => ?_
  have o := (m.ok.update (v := pA) (mem_range_succ_iff.1 hp)).update (v := cA) (mem_range_succ_iff.1 hc)
  simp only [summed, List.map_nil]
  rw [Device.val_toRows C u d (o.update (Nat.le_sub_one_of_lt (Site.spot_le C.ok (o _)).1))]
  simp [Device.rowAt, Nemotron.row, Batch.card, Batch.slot, Batch.span, Spec.pos]
theorem mix (h : Is y ((Site.tile Z q.own, tile) :: onKey :: (q.entry, entry) :: restDict) a ((Device.onTile Z i k q
    "piece/P").val y.W))
    (h' : Named y (cellName i "v") longKeys b) : Is y ((Site.row Z, row) :: (inHead ++ (q.entry, entry) :: restDict))
        (Tiles.gathered.V x
      (a * Tensor.summed.V (x.column * Tensor.rename.V b position (keySpans ++ [Model.key])) keySpans)) ((Device.mix Z i k
          q).val y.W) := by
  have := T.entryNames; have := T.entrySize; have := T.tileNames; have := T.tileSize; have := T.rowNames; have := T.rowSize
  refine (T.gathered (D := inHead ++ (q.entry, entry) :: restDict) (Dict.valid _) (Dict.valid _) ((h.mono (by inside)).mul
      (T.asKey G P h'))).congr fun _ e m => sum_congr rfl fun u hu => ?_
  have R := G.reads; obtain ⟨_, _, C, v, d⟩ := G
  have hu := mem_range_succ_iff.1 hu; have a := Site.spot_le C.ok hu; have := C.ok.sizes
  have o {c j} (hc : c ∈ range _) (hj : j ∈ range _) := ((m.ok.update hu).update (v := Site.column Z) (mem_range_succ_iff.1
      hc)).update
    (v := Axis.key) (mem_range_succ_iff.1 hj)
  simp only [List.foldr, Ex.val_sum, Ex.val_mul]
  rw [eq_comm, sum_congr rfl fun c hc => sum_congr rfl fun j hj => by rw [R.both _ (o hc hj), Device.val_ofKeys C v d (o hc hj)],
    sum_eq_single (Site.spot Z q.own u).2 (fun r _ n => by simp [Prod.ext_iff, n.symm]) (by simp only [mem_range]; omega)]
  simp [Prod.ext_iff, Device.onTile, Device.keyAt, Batch.card, Batch.slot, Spec.pos]
end Tiling
end Readable.Direct
