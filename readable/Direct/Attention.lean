-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Attention is that of KL.Ten. -/
import Direct.AttentionScores
import Direct.Norm
noncomputable section
namespace Readable.Direct
open KL KL.Spec KL.Ten Model
open Nemotron (tok each Axis.tile Axis.keyspan Axis.key)
open Llama (pA cA)
variable [Setting] [Booked] [M : Model] [S : Suits]
def headKeys (L : Model.Layer) := (if L.rotary then ["q/sum", "k/sum"] else []) ++
  ["queries", "keys", "q", "k", "v", "heads", "scores", "coarse", "fine", "P", "o", "o/value", "mix", "o/rest"]
abbrev HeadsBooked := HeadsBookedOn heads
attribute [local instance] reached
def headRules (i : ℕ) : Rules := let L := M.settings.block i
  .all [Ten.project M.settings L batch i, L.soft.attention batch i [gA, hA] [pA, cA] [hA, pA, cA] (scoreOf L batch i) (Ten.given i "o" (each [gA, hA]))]
def headTabs (i : ℕ) : List Tab := let L := M.settings.block i
  [queryTable M.settings L batch i, keyTable M.settings L batch i, L.soft.scores batch i [gA, hA] (scoreOf L batch i), L.soft.output batch i [gA, hA] [pA, cA]]
/-- What a layer's attention declares. -/
def Attends (Y : Starts) (i : ℕ) (stream : Stream.V) (A : Attended.V) (l : Log) : Prop := let L := M.settings.block i
  Tells (fun x => (Spec.Based ((body M.settings).data batch) x.W ∧ Lays batch Y x.W) ∧ stream.Is batch (i - 1) (M.settings.outer (i - 1)) x) l
    ((headKeys L).map (cellName i)) (Rules.known (headRules i) (keptWhole batch i)) (headTabs i)
    (fun x => Is x (queryDict batch) A.o ((Ints.held i "o/value" (tok batch [gA, hA, pA, cA]) + 128).val x.W)) ∧
  (A.ahead = 0 ∧ A.behind = [] ∧ A.apart = []) ∧ ∃ rest scores queries keys row code, A.hashed = [row, code] ∧
    A.closings.map (·.tables) = [[rest], [scores], [queries, keys], []] ∧ (∃ c, Site batch l i 1 keys c ∧ Clamps l c) ∧
    ∀ t ∈ [rest, scores, queries, row, code], Idle l t
/-- Sums that are rotated are stored first. -/
theorem Does.rotated {C name y H g axes D} {rotary : Bool} (i key) (z : Spec.Ex) (s : Spells D (tok batch H) (Seats.groups batch ++ g))
    (V : Dict.Valid ((oA, [other]) :: (pA, [pair]) :: (cA, coordinate) :: D)) (u : Seats.dict batch ⊆ D) (n : ∀ v ∈ H, v.name ≠ 99)
    (p : Bare (tokens ++ axes)) (e : axes = (g ++ [[pair], coordinate]).flatten) : let E := (pA, [pair]) :: (cA, coordinate) :: D
    Does (if rotary then store.V name y axes >>= fun a => Pure.pure (Common.rotated.V C a) else Pure.pure y) fun a l => Clamps l [] ∧
      Tells (fun x => Angles C x ∧ Is x E y (z.val x.W)) l (if rotary then [cellName i key] else [])
        (fun x => rotary → x.Zero (Ints.held i key (tok batch (H ++ [pA, cA])) - z)) []
        fun x => Is x E a ((if rotary then spun batch (angle batch "cos") (angle batch "sin") i key H else z).val x.W) := by
  intro E
  cases rotary
  · refine .pure ⟨rfl, (Tells.nil fun _ => And.right).mono (fun _ => id) .rfl (fun _ _ => ?_) fun _ => id⟩
    exact ⟨fun _ => nofun, fun _ => trivial⟩
  have sp : Spells E (tok batch (H ++ [pA, cA])) (Seats.groups batch ++ g ++ [[pair], coordinate]) := by
    rw [tok, each, List.map_append, ← List.append_assoc]; exact (s.mono fun _ k => .tail _ (.tail _ k)).append (.one (.head _) (.one (.tail _ (.head _)) .nil))
  refine .one (.store (cellName i key) _ p) fun a h => .pure ⟨rfl, (Tells.kept V.tail sp ?_ z (fun x k => k.2.of_has h.2)
    (.nil fun x k => (k.1.1.turns.mono u).rotated k.2 s V n)).mono (fun _ => id) .rfl (fun _ _ => by simp [Ints.held]) fun _ => id⟩
  rw [List.append_assoc]; exact Seats.covers batch (h.1.1 ▸ h.1.2.1) (.of_eq (e ▸ h.1.1))
theorem block_ok {i} (p : 0 < i) (q : i ≤ layers) : let L := M.settings.block i
    (L.v.ok ∧ L.soft.shaped) ∧ (L.q.scale.size ≠ 1 ∧ L.k.scale.size ≠ 1) ∧ L.scale.size = dims.queries * dims.heads := by
  have m : M.settings.block i ∈ M.settings.layers := by
    have : i - 1 < M.settings.layers.size := Nat.sub_one_lt_of_le p q
    simp [Settings.block, this]
  have a := of_decide_eq_true (Array.all_eq_true'.1 (of_decide_eq_true S.settings.1).2.2.2.2.2.1 _ m)
  have b := (of_decide_eq_true (Array.all_eq_true'.1 (of_decide_eq_true S.settings.2).2.2 _ m)).1
  simp only [List.cons.injEq] at b
  exact ⟨⟨a.1.2.2.2.1, (of_decide_eq_true a.1.2.2.2.2.1).1⟩, by omega, b.2.2.1⟩
theorem body_data {W i} (h : Spec.Based ((body M.settings).data batch) W) (q : i ≤ layers) :
    Spec.Based (tileData batch) W ∧ Spec.Based (Ten.data M.settings batch i) W :=
  ⟨h.mono fun _ m => .tail _ (List.mem_append_left _ m), h.mono fun _ m => .tail _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le q), m⟩))⟩
theorem makes_angles {Q Y} (P : Placing Y Q) {v : Array ℤ} (h : 2 ≤ v.size) : Makes (numbers.V (position ++ coordinate) (v.take (64 * positions)).toList) fun y =>
    ∀ θ, Has (Q.byPosition y) θ ((fun η => ((v.take (64 * positions)).toList.getD (index (position ++ coordinate) η) 0 : ℤ)) ∘ seat Y) :=
  (makes_numbers Names.bare fun k => by have := S.spans; simp [positions_eq] at k; omega).mono fun y k => P.byPosition k fun a m u =>
    absurd ((Names.sub (A := position ++ coordinate)).subset (List.mem_map.2 ⟨a, m, u⟩)) (by decide +kernel)
theorem Does.attention {Q Y} (P : Placing Y Q) : Does (attention.V Q) fun f l => l = [] ∧ ∀ name i stream, 0 < i → i ≤ layers →
    HeadsBooked name i → (M.settings.block i).v.finer = 0 ∧ (M.settings.block i).soft.bits = 0 → Does (f name (M.settings.block i) stream) (Attends Y i stream) := by
  have sz := (of_decide_eq_true S.settings.2).2.1
  unfold attention.V underCeiling.V
  simp only [Lean.Internal.liftCoeM, Lean.Internal.coeM, bind_assoc, LawfulMonad.pure_bind]
  refine .made (makes_marking Names.bare) fun _ h0 => .made (P.once h0) fun first h0 => .made (makes_marking Names.bare) fun _ h1 =>
    .made (P.once h1) fun notFirst h1 => .made (makes_angles P (by omega)) fun cos h2 => .made (makes_angles P (by omega)) fun sin h3 =>
    .made makes_swapping fun swap h4 => .made (makes_mapOf Names.bare (by simp [axis])) fun both h5 =>
    .made (makes_mapOf Names.bare (by simp [axis])) fun ofRow h6 => (Does.laterKeys S.spans).bind fun ahead _ k => ?_
  obtain ⟨u, h7⟩ := k
  refine .made (P.foreign h5) fun foreign h8 => .pure ?_
  refine ⟨by simp [u], fun name i stream p q booked ⟨fine, plain⟩ => ?_⟩
  obtain ⟨⟨okv, ok⟩, sized, sized'⟩ := block_ok p q
  generalize hL : M.settings.block i = L at *
  generalize hC : Common.V.mk first notFirst (Q.byPosition cos) (Q.byPosition sin) swap = C
  have arrays x (d : Spec.Based ((body M.settings).data batch) x.W ∧ Lays batch Y x.W) : Angles C x := hC ▸
    have z := (body_data d.1 (Nat.zero_le _)).2
    ⟨is_start (h0 _) d.2, is_past (h1 _) d.2, is_angle (h2 _) d.2 z (.head _), is_angle (h3 _) d.2 z (.tail _ (.head _)), h4 x⟩
  refine (Does.headWeights booked).bind fun _ l0 ⟨c0, wq, wk, wv, fk, fv, u, T0⟩ => ?_
  subst u
  simp only [Nat.reduceAdd, List.getElem!_cons_succ, List.getElem!_cons_zero]
  cases cells : L.soft.cells with
  | none => exact .fail
  | some X =>
  refine .require fun r => .require fun _ => ?_
  obtain ⟨direct, few⟩ : X.direct = true ∧ X.rule.length ≤ X.size + X.pins := by simpa using r
  rw [Soft.shaped, cells] at ok
  have Z := headSeats; have bq := Z.bare_query; have bk := Z.bare_key
  have ties : (positions - 1).size = Ints.tieBits batch := by rw [positions_eq, Ints.tieBits, S.longest]
  let sq := sumsOf M.settings batch i "q" [gA, hA, pA, cA]; let o := openedOf M.settings batch i
  let seen := [Axis.tile batch, Axis.keyspan batch, Axis.key]; let w := Spec.triangle batch * Ints.held i "P" (tiled batch [gA, hA])
  refine (Does.rotated i "q/sum" sq Z.head (Dict.valid _) (by inside) (by simp) bq (by simp [queryAxes, keyAxes])).bind fun yq l1 ⟨c1, T1⟩ =>
    (Does.rotated (H := [hA]) (D := (hA, heads) :: Seats.dict batch) i "k/sum" (o "k") ((Seats.spells.mono (by inside)).append (.one (.head _) .nil))
      (Dict.valid _) (by inside) (by simp) bk (by simp [keyAxes])).bind fun yk l2 ⟨c2, T2⟩ =>
    (Does.project Z i L (if L.rotary then spun batch (angle batch "cos") (angle batch "sin") i "q/sum" [gA, hA] else sq) (if L.rotary then spun batch (angle batch "cos") (angle batch "sin") i "k/sum" [hA] else o "k")
      (valueOf M.settings L batch i) okv sized).bind fun H l3 ⟨T3, tq, tk, u, mq, mkeys, K, up, c3⟩ =>
    .one (.words (cellName i "heads") (Seats.groups batch ++ [[Model.query], heads]) fun a m => bq a (by simp [queryAxes, keyAxes] at m ⊢; tauto)) fun row ⟨F, ax⟩ =>
    (Does.scoreCells i "" ok few tileDict.valid spells_tile Names.bare (by simp) (by split <;> simp)).bind
      fun ⟨t, gap, weights⟩ l5 ⟨⟨c5, m5⟩, ⟨G, arg⟩, T5⟩ => .one .own fun _ _ => .one .own fun _ _ =>
    (Does.average Z i L ((inRow batch * L.soft.marked batch i [gA, hA]).sums [Axis.tile batch, Axis.key]) (w.sums seen)
      ((w * Ints.held i "v" (Nemotron.earlier batch [hA, pA, cA])).sums seen) (Ten.given i "o" (each [gA, hA]))
      ((Ints.heads batch i [gA, hA]).number (L.soft.top + Ints.tieBits batch) L.soft.m) (ties ▸ F) sized').bind fun ⟨code, rest, out⟩ l6 ⟨T6, ⟨c6, _⟩, m6, m7⟩ =>
    .pure ⟨?_, ⟨rfl, rfl, rfl⟩, rest, t, tq, tk, row, code, rfl, by simp [u], ⟨keyClamp L tk, ⟨by simp [siteKey, siteGroups, mkeys], ?_, ?_⟩, ?_⟩, ?_⟩
  · have wr : row.table.width = L.soft.top + Ints.tieBits batch + L.soft.m + L.soft.rest + L.soft.rest := by simp [F.width, ties, add_assoc]
    have opened {x key} {a b : Atom.V} (c : Angles C x) (s : stream.Is batch (i - 1) (M.settings.outer (i - 1)) x) h
        (h' : Named x ⟨.weight, i, "first_" ++ key⟩ [heads, [pair], coordinate] b) :
        Is x (keyDict batch) (Common.opened.V C (headSums.V stream a) b) ((o key).val x.W) :=
      have sp : Spells (keyDict batch) (each [hA, pA, cA]) _ := .one (by simp) (.one (by simp) (.one (by simp) .nil))
      ((c.notFirst.mono (by inside)).mul (is_headSums s.features (Seats.spells.mono (by inside)) sp h (Dict.valid _))).add ((c.first.mono (by inside)).mul (h'.is sp))
    have scale (x : Both) (d : Spec.Based ((body M.settings).data batch) x.W) :
        Spec.Based (scales i L ++ [Ten.listed i "o" [gA.top, hA.top] L.scale]) x.W := (body_data d q).2.mono fun y m => by
      rw [Ten.data, if_neg p.ne', hL, List.append_assoc]; exact List.mem_append_left _ m
    have sp : Spells ((pA, [pair]) :: (cA, coordinate) :: headDict batch) (each [gA, hA, pA, cA]) [[Model.query], heads, [pair], coordinate] :=
      .one (by simp) (.one (by simp) (.one (by simp) (.one (by simp) .nil)))
    let b := L.soft.scores batch i [gA, hA] (scoreOf L batch i)
    have far : X.cell + X.pins < L.soft.far := (of_decide_eq_true ok).1.2.1
    have wt : L.soft.far + X.size < t.table.width := by rw [G.width]; simp [cellFields]
    simp only [String.empty_append] at arg T5
    rw [show ∀ y z l, l5 ++ .own t y :: .own t z :: l = l5 ++ [(y, b.own.zero.headD 0), (z, b.own.zero.getD 1 0)].map (.own t ·.1) ++ l by simp, hL,
      last_gap G (by omega)]
    refine (T0.append (fun _ _ => trivial) (by simp) (.know _ (fun x k => arrays x k.1.1)
      (T1.append (fun x k => ⟨k.2, is_headSums k.1.1.2.features (Seats.spells.mono (by inside)) sp k.1.2.1 (Dict.valid _)⟩) (by simp)
      (T2.append (fun x k => ⟨k.1.2, (opened k.1.2 k.1.1.1.2 k.1.1.2.2.1 k.1.1.2.2.2.2.1).mono (by inside)⟩) (by simp)
      (T3.append (fun x k => ⟨(scale x k.1.1.1.1.1.1).mono (List.subset_append_left ..), k.1.2.mono (by inside), k.2.mono (by inside), by
          rw [valueOf, if_pos fine]; exact opened k.1.1.2 k.1.1.1.1.2 k.1.1.1.2.2.2.1 k.1.1.1.2.2.2.2.2⟩) ?_
      (.know (fun x => Spec.Based ((body M.settings).data batch) x.W ∧ Lays batch Y x.W) (fun x k => k.1.1.1.1.1.1)
      (.table Z.valid_head Z.head F.good (Seats.covers batch F.good.axes.1 (by simpa using ax)) wr
      ((T5 _ _ fun z m x k s' => ?_).append (fun x k => k) ?_ (T6.append (fun x k => ?_) ?_ (.nil fun x k => k.2.1.named)))
      (by simp [F.hashed])))))))).mono (fun _ => id) ?_ (fun x _ => ?_) fun _ => id
    · rw [headTabs, hL]; exact fun _ m => List.mem_append_left [_, _] m
    · revert z; rw [List.forall_mem_cons, List.forall_mem_singleton]; dsimp only
      obtain ⟨⟨⟨-, nq, nk, -⟩, d, lays⟩, -, s⟩ := k; have d := (body_data d q).1
      have s := s.mono (E := (batch.span, [span]) :: tileDict) (by rw [headOn, seats_eq]; inside)
      have r := (is_ofRow d h6).mono (E := (batch.span, [span]) :: tileDict) (by inside)
      rw [show Grid.field.V row "top" = row.run 0 L.soft.top from F.field _]
      have : Is x tileDict (Tensor.summed.V (ofRow * (row.run 0 L.soft.top - L.soft.bound - L.soft.ceiling)) [span]) ((Spec.Ex.sum batch.span
          (inRow batch * ((Ints.heads batch i [gA, hA]).number 0 L.soft.top - .num L.soft.bound - .num L.soft.ceiling))).val x.W) :=
        (Is.sum batch.span (by values) (Dict.valid _)).congr fun _ _ _ => by simp [Ints.heads, Ints.cell]
      have := is_unseen d lays (h7 _) h5 (is_both d h5) (h8 _); have := arg x s'
      have := ((Is.intCast (z := L.boost)).mul (.sums (A := span :: keySpan :: pair :: coordinate) (D := tileDict) [(batch.span, [span]), (Axis.keyspan batch, [keySpan]), (pA, [pair]), (cA, coordinate)]
          ((((is_both d h5).mono (by inside)).mul ((nq.is Z.query).mono (by rw [queryOn, keyOn, seats_eq]; inside))).mul
            ((is_asKey nk).mono (by inside))) (Dict.valid _) (by simp [Dict.axes]))).congr
        (g := (scoreOf L batch i).val x.W) fun _ _ _ => by rw [scoreOf, Ex.val_mul, val_sums]; rfl
      clear s
      exact ⟨Is.congr (by values) fun _ _ _ => by simp [b, Soft.scores, Ints.tab, Soft.argument, cells],
        Is.congr (by values) fun _ _ _ => by simp [b, Soft.scores, Ints.tab, Soft.late, cells]⟩
    · simp [headTabs, hL, b, Soft.scores, Ints.tab, Soft.width, Soft.entry, cells]
    · obtain ⟨⟨⟨⟨-, -, -, nv⟩, d', -⟩, -, s⟩, s', P⟩ := k; have d := (body_data d' q).1
      have top := Is.ofPlane s' wt
      rw [show Grid.field.V t "top" = t.run (L.soft.far + X.size) 1 from G.field _]
      let E := [(Axis.tile batch, [tileAxis]), (Axis.keyspan batch, [keySpan]), (Axis.key, [Model.key])]
      have bw : Is x (E ++ headOn heads (Seats.dict batch)) (both * weights) (w.val x.W) :=
        ((is_both d h5).mono (by rw [headOn, seats_eq]; unfold E; inside)).mul (P.mono (by rw [headOn, seats_eq]; unfold E; inside))
      refine ⟨fun η e m => by simpa [Dict.axes] using listed_at (E := [(gA, [Model.query]), (hA, heads)]) (scale x d') (.tail _ (.tail _ (.head _))) m (by simp), s,
        (Is.sums [(Axis.tile batch, [tileAxis]), (Axis.key, [Model.key])] (((is_ofRow d h6).mono (by rw [headOn, seats_eq]; inside)).mul
        (top.mono (by rw [headOn, seats_eq]; inside))) (Dict.valid _) .rfl).congr fun _ _ _ => ?_,
        ⟨_, _, .ofNat, bw.sums E (Dict.valid _) .rfl, fun e => ⟨val_sums.trans (one_mul _).symm, (one_mul _).symm⟩⟩, (Is.sums E ((bw.mono (by inside)).mul
          ((is_asKey nv).mono (by rw [queryOn, keyOn, seats_eq]; unfold E; inside))) (Dict.valid _) .rfl).congr fun _ _ _ => by rw [val_sums]; rfl⟩
      rw [val_sums, Soft.marked, if_pos (by simp [Soft.direct, cells, direct]), Soft.mark, cells]; rfl
    · rw [headTabs, hL]; exact fun _ m => List.mem_append_right [_, _, _] m
    · unfold headKeys; cases L.rotary <;> exact .rfl
    · have mark : x.Zero (L.soft.marked batch i [gA, hA] - (Ints.cell i "scores" (tiled batch [gA, hA])).plane L.soft.mark) := fun e _ => by
        simp [Soft.marked, Soft.direct, cells, direct]
      have tb : Ints.tab b.cell (X.width L.soft.far) [] ([b.own.zero.headD 0, b.own.zero.getD 1 0] ++ X.rules L.soft.far b.cell) =
          L.soft.scores batch i [gA, hA] (scoreOf L batch i) := by simp [b, Soft.scores, Ints.tab, Soft.width, Soft.entry, cells]
      simp only [Rules.known, headRules, hL, Ten.project, Soft.attention, hold_all, List.forall_mem_cons, mark,
        Both.hold_iff x { zero := _ :: _, bits := _ }, queryTable, keyTable, Ten.turned,
        Soft.half, Soft.signedOf, plain, if_true, Soft.stepOf, Soft.factorOf, cells, Option.elim, ← tb]
      cases L.rotary <;> simp only [List.forall_mem_cons, if_true, if_false, Bool.false_eq_true, true_imp_iff] <;> same_parts
  · simp [siteWidth, hL, keyTable, Ten.keys, Ints.tab, K.width, keyFields, add_assoc]
  · have : L.v.top ≤ L.v.bits := (of_decide_eq_true okv).2.2.2.2.1
    have := K.clamped (N := valueNorm L.v) (top := L.k.shift + L.v.shift + (L.v.bits - L.v.top)) (first := L.k.shift + L.v.shift + L.v.bits)
      (by simp [K.width, keyFields, valueNorm]; omega)
    convert this using 1
    · simp [siteGroups, keyAxes]
    · simp [site, hL, onEntries, Ten.Norm.base, valueNorm]
    · funext c; simp [siteCount, hL, Ten.Norm.counting, valueNorm]
    · rfl
  · simpa using c0.append (c1.append (c2.append (c3.append (l' := .table row _ _ :: _) (c5.append (l' := .own t _ :: .own t _ :: _) c6))))
  · simp only [List.forall_mem_cons]
    refine ⟨.mono ⟨_, _, m7, by simp⟩ ?_, .mono ⟨_, _, m5, by simp [Ints.cell]⟩ ?_, .mono ⟨_, _, mq, by simp⟩ ?_,
      ⟨cellName i "heads", Seats.groups batch ++ [[Model.query], heads], by simp, by simp⟩, .mono ⟨_, _, m6, by simp⟩ ?_, nofun⟩ <;> exact fun v m => by simp [m]
end Readable.Direct
