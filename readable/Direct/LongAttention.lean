-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Attention on long requests is that of KL.Every. -/
import Direct.LongPiece
import Direct.Since
import Direct.Norm
noncomputable section
namespace Readable.Direct
set_option linter.unusedSectionVars false
open KL.Ten hiding piece
open KL KL.Spec Model Long
open Nemotron (tok each)
open Llama (pA cA)
variable [Setting] [Booked] [M : Model] (P : Every.Plan) (i : ℕ)
def longNames : List Nm := let n := (Every.pieces M.settings P wholeBatch i).length
  (Every.frontKeys ++ Every.rowKeys).map (cellName i) ++ tileNames i n ++
    (List.range n).flatMap fun k => tileNames i k ++ Every.lineKeys.map (cellName (i.pair k))
def longRules : Rules := .all [Every.project M.settings P wholeBatch i, Every.attention M.settings P wholeBatch i]
def longTabs : List Tab := [Every.queryTable M.settings P wholeBatch i, Every.keyTable M.settings P wholeBatch i] ++
  (Every.device M.settings P i).tabs (Every.siteAt M.settings wholeBatch i) i (Every.pieces M.settings P wholeBatch i)
/-- The stages ahead of the layer's own. -/
def aheadOf : ℕ := if (M.settings.block i).rotary then 0 else (P.at i).earlier.length - 1
/-- The keys lie by heads and close that many stages on; all other tables are idle. -/
def ClosesTiles (byKeys : Grid.V → Prop) (A : Attended.V) (l : Log) : Prop := let L := M.settings.block i
  A.ahead = aheadOf P i ∧ (∀ t ∈ A.hashed ++ A.behind.flatMap (·.tables), Idle l t) ∧ ∃ keys,
    (.table keys (cellName i "keys") (longGroups piece ++ [card :: ownHeads, [pair], coordinate]) ∈ l ∧
      byKeys keys ∧ 0 < L.v.top ∧ Clamps l (keyClamp L keys)) ∧
    ∀ j, ∃ ts, tablesAt A.closings j = ts ++ (if j = A.ahead + 2 then [keys] else []) ∧ ∀ t ∈ ts, Idle l t
def LongAttends [T : ByTokens P] (stream : Stream.V) (A : Attended.V) (l : Log) : Prop :=
  letI := T.seats; let D := queryOn heads (longDict card)
  Tells (fun x => Spec.Based (Every.data M.settings P wholeBatch) x.W ∧ stream.Is wholeBatch (i - 1) (M.settings.outer (i - 1))
      x) l
    (longNames P i) (Rules.known (longRules P i) (keptWhole wholeBatch i)) (longTabs P i)
    (fun x => Is x D A.o ((Ints.held i "o/back" (tok wholeBatch [gA, hA, pA, cA]) + 128).val x.W)) ∧
  ClosesTiles P i (@ByToken _ byHeads · (ownHeads ++ pair :: coordinate) (keyFields (M.settings.block i)) 1 false) A l
section
omit M
theorem Does.inTurn {α β : Type} {k : α → RV β} {I : List α → List β → Log → Prop} {ys : List α} (nil : I [] [] [])
    (h : ∀ y ∈ ys, Does (k y) fun z l => ∀ ys zs l', I ys zs l' → I (y :: ys) (z :: zs) (l ++ l')) : Does (ys.mapM k) (I ys) := by
  refine (Does.mapM (S := fun y z l => ∀ ys zs l', I ys zs l' → I (y :: ys) (z :: zs) (l ++ l')) h).mono ?_; rintro _ _ ⟨all,
      rfl, rfl, u⟩; clear h
  induction u with
  | nil => exact nil
  | cons a _ ih => exact a _ _ _ ih
theorem Does.either {α β} {c} [Decidable c] {a b : RV α} {k : α → RV β} {Q} (h : Does ((if c then a else b) >>= k) Q) :
    Does (if c then a >>= k else b >>= k) Q := by split <;> simpa only [*, if_true, if_false] using h
variable {α : Type} (H : Known) (names : α → List Nm) (R : α → Known) (tabs : List Tab) (post : Both → α → Tensor.V × Tensor.V ×
    Tensor.V → Prop)
/-- Pieces one after the other. -/
def Pieced (ys : List α) (rs : List (Grid.V × Grid.V × Tensor.V × Tensor.V × Tensor.V)) (l : Log) : Prop :=
  (Clamps l [] ∧ rs.length = ys.length ∧ ∀ r ∈ rs, Idle l r.1 ∧ Idle l r.2.1) ∧
    Tells H l (ys.flatMap names) (fun x => ∀ y ∈ ys, R y x) tabs fun x => List.Forall₂ (post x) ys (rs.map (·.2.2))
variable {H names R tabs post}
theorem Pieced.nil : Pieced H names R tabs post [] [] [] :=
  ⟨⟨rfl, rfl, nofun⟩, (Tells.nil fun _ _ => .nil).mono (fun _ => id) .rfl (by simp) fun _ => id⟩
theorem Pieced.append {ys rs l ys' rs' l'} (h : Pieced H names R tabs post ys rs l) (h' : Pieced H names R tabs post ys' rs' l') :
    Pieced H names R tabs post (ys ++ ys') (rs ++ rs') (l ++ l') := by
  refine ⟨⟨h.1.1.append h'.1.1, by simp [h.1.2.1, h'.1.2.1], List.forall_mem_append.2
    ⟨fun r m => (h.1.2.2 r m).imp (·.mono (by simp)) (·.mono (by simp)), fun r m => (h'.1.2.2 r m).imp (·.mono (by simp))
        (·.mono (by simp))⟩⟩, ?_⟩
  rw [← List.append_nil l', List.map_append]
  exact (h.2.append (fun _ => id) (fun _ => id) (h'.2.append (fun _ => And.left) (fun _ => id) (.nil fun _ k => List.rel_append
      k.1.2 k.2))).mono
    (fun _ => id) (by simp) (by simp [or_imp, forall_and]) fun _ => id
theorem Is.pieces {x D a} {ys : List α} {rs} {z : α → Spec.Ex} {f} (φ : Tensor.V × Tensor.V × Tensor.V → Tensor.V) {p}
    (h : List.Forall₂ p ys rs)
    (s : ∀ y r, p y r → Is x D (φ r) ((z y).val x.W)) (lead : Is x D a f) :
    Is x D (added.V (a :: rs.map φ)) fun e => (ys.map (z · |>.val x.W e)).sum + f e :=
  (Is.added' (fs := f :: ys.map (z · |>.val x.W)) (.cons lead (by simpa using h.flip.imp fun _ _ => s _ _))).congr fun _ _ _ => by
    simp [Function.comp_def, add_comm]
omit [Booked]
theorem closes_at {p : Grid.V → Prop} {T} {own : List (List (Grid.V × Grid.V × T))} {pairs : List (Grid.V × Grid.V × T)}
    {rest first a b w k}
    (h : ∀ r ∈ own.flatten ++ pairs, p r.1 ∧ p r.2.1) (h' : p rest ∧ p first ∧ p a) (j) :
    let after k tables : List Closing.V := List.replicate k ⟨[], []⟩ ++ [⟨tables, []⟩]
    ∃ ts, tablesAt (List.foldl beside.V [] (after 0 [rest] :: after (k + 1) (own.head!.map (·.1) ++ [first]) :: after (k + 2)
        (own.flatten.map (·.2.1)) ::
      pairs.mapIdx (fun k y => after (k + 1) [y.1] ++ after 0 [y.2.1]) ++ [after (k + 2) [a, b] ++ [⟨[], w⟩]])) j =
        ts ++ (if j = k + 2 then [b] else []) ∧ ∀ t ∈ ts, p t := by
  intro after
  have head : own.head! ⊆ own.flatten := by cases own; exacts [fun _ => id, List.subset_append_left ..]
  have aft {k ts} (u : ∀ t ∈ ts, p t) : ∀ c ∈ after k ts, ∀ t ∈ c.tables, p t :=
    List.forall_mem_append.2 ⟨fun c m => List.eq_of_mem_replicate m ▸ nofun, List.forall_mem_singleton.2 u⟩
  have last : tablesAt (after (k + 2) [a, b] ++ [⟨[], w⟩]) j = (if j = k + 2 then [a] else []) ++ if j = k + 2 then [b] else []
      := by
    simp only [after, tablesAt, List.map_append, List.map_replicate, List.map_cons, List.map_nil]; grind
  rw [List.foldl_concat, tablesAt_beside, last, ← List.append_assoc, List.forall_mem_append] at *
  refine ⟨_, rfl, List.forall_mem_append.2 ⟨List.foldlRecOn (motive := fun w => ∀ t ∈ tablesAt w j, p t) _ _ nofun fun _ x y m
      => ?_, by split <;> simp [h']⟩⟩
  rw [tablesAt_beside]; refine List.forall_mem_append.2 ⟨x, fun t u => ?_⟩
  rw [tablesAt, List.getElem?_map] at u
  cases e : y[j]? <;> rw [e] at u; · cases u
  refine (?_ : ∀ c ∈ y, ∀ t ∈ c.tables, p t) _ (List.mem_of_getElem? e) t u
  simp only [List.mem_cons, List.mem_mapIdx] at m
  obtain rfl | rfl | rfl | ⟨_, lt, rfl⟩ := m
  exacts [aft (by simp [h']), aft (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun r m => (h.1 r (head m)).1, by simp [h']⟩),
    aft (List.forall_mem_map.2 fun r m => (h.1 r m).2), have := h.2 _ (List.getElem_mem lt); List.forall_mem_append.2 ⟨aft (by
        simp [this]), aft (by simp [this])⟩]
end
/-- The cards take other axes. -/
theorem Is.turn {x a f A B c c' d d'} (F : Dict) (h : Is x (F ++ keyOn (d :: ownHeads) (longDict c)) a f) (e : newName A B c =
    c' ∧ newName A B d = d')
    (p : A ++ B ⊆ [card, home, piece] := by simp) (s : F ⊆ [(gA, [Model.query])] := by simp) :
    Is x (F ++ keyOn (d' :: ownHeads) (longDict c')) (Tensor.rename.V a A B) f := by
  have b : Bare [card, home, piece] := Names.bare
  have z : ∀ a ∈ [card, home, piece], a.size = M.cards := by simp; exact ⟨rfl, rfl, rfl⟩
  have same {C : Axes} (s : C ⊆ slot :: Model.pos :: Model.query :: pair :: coordinate ++ (ownHeads ++ cardSpans)) : C.map
      (newName A B) = C :=
    map_newName_off fun a m u => Names.disjoint _ [card, home, piece] (by decide +kernel) a (s m) (p (List.mem_append_left _ u))
  refine h.rename (fun a m => b a (p (by simp [m]))) (fun a m => b a (p (by simp [m]))) (fun q m => ?_) fun q m => ?_
  · rw [z _ (p (List.mem_append_left _ (List.of_mem_zip m).1)), z _ (p (List.mem_append_right _ (List.of_mem_zip m).2))]
  · obtain m | m := List.mem_append.1 m
    · rw [same (by rw [List.mem_singleton.1 (s m)]; simp)]; exact List.mem_append_left _ m
    · clear * - m same e; revert q; simp only [List.forall_mem_cons]
      rw [same (C := [pair]) (by simp), same (C := [slot]) (by simp), same (C := [Model.pos]) (by simp), same (C := coordinate)
          (by inside),
        List.map_cons, List.map_cons, same (C := ownHeads) (by inside), same (C := cardSpans) (by inside), e.1, e.2]
      simp
omit [Setting] [Booked] in
theorem newName_two {a b c d : Axis} {s t} [Name a s] [Name b t] (h : (([s] ++ [t]).map stem).Nodup := by decide +kernel) :
    newName [a, b] [c, d] a = c ∧ newName [a, b] [c, d] b = d := by
  have : b ≠ a := fun e => Names.disjoint [a] [b] h a (.head _) (e ▸ .head _)
  simp [newName, List.lookup_cons, beq_false_of_ne this]
abbrev backEx : Spec.Ex := (Ints.cell i "o" (tok wholeBatch [gA, hA, pA, cA])).number 0 16 - Ints.pow2 15 - 128
theorem Does.attendByHeads [S : ByHeads P] {C name stream} (h : Shares P C) (p : 0 < i) (le : i ≤ layers) (b : HeadsBookedOn
    (home :: ownHeads) name i) :
    Does (attendByHeads.V longer name (P.at i) (M.settings.block i) (longer.join i) C stream) fun A l => (∃ names R,
      Tells (fun x => Spec.Based (Every.data M.settings P wholeBatch) x.W ∧ Named x (cellName (i - 1) "stream/features")
        (longGroups card ++ [Model.features M.settings.code]) stream.features) l names R (longTabs P i)
        (fun x => Is x (queryOn turnedHeads (longDict piece)) A.o ((backEx i).val x.W)) ∧ (names ++ [cellName i "o/back"]).Perm
            (longNames P i) ∧
      ∀ x, R x ∧ x.Zero (Ints.held i "o/back" (tok wholeBatch [gA, hA, pA, cA]) - backEx i) ↔ Rules.known (longRules P i)
          (keptWhole wholeBatch i) x) ∧
      ClosesTiles P i (ByToken · keyAxes (keyFields (M.settings.block i)) 1 false) A l := by
  have := S.eight
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one.2 p
  have HS : HeadSeats wholeBatch (longDict piece) (longGroups piece) turnedHeads := ⟨Dict.valid _, spells_long, by
    simp [tokens, long_position P, S.own, List.perm_iff_count, List.count_cons]; omega, by simp [allHeads, S.turned, S.own], by
    rw [tokens, long_position P, S.own]; exact Names.bare⟩
  have okv : (M.settings.block (i + 1)).v.ok := (of_decide_eq_true (S.laid _ p le ▸ ((of_decide_eq_true S.ok).2 i le).1
      :)).1.2.2.2.1
  have sized := (of_decide_eq_true (Array.all_eq_true'.1 (of_decide_eq_true S.sane).2.2 (M.settings.block (i + 1))
    (by simp [Settings.block, show i < M.settings.layers.size from le]))).1
  simp only [List.cons.injEq] at sized
  unfold attendByHeads.V ClosesTiles aheadOf
  generalize hL : M.settings.block (i + 1) = L at *
  generalize hW : P.at (i + 1) = W at *
  generalize hJ : longer.join (i + 1) = J at *
  cases cells : L.soft.cells with
  | none => exact .fail
  | some X =>
  refine .require fun r => .require fun r' => (Does.headWeights b).bind fun _ l0 ⟨c0, wq, wk, wv, fk, fv, u, T0⟩ => ?_
  obtain ⟨boost, -, -, -, -, even⟩ := of_decide_eq_true r
  obtain ⟨direct, few, plain, fine, some⟩ := of_decide_eq_true r'
  have seg : Segmented P (i + 1) := ⟨⟨p, le⟩, hJ ▸ some, hL ▸ hW ▸ even⟩
  subst u
  simp only [mapIdxM_eq, List.zipIdx, List.mapM_cons, List.mapM_nil, bind_assoc, LawfulMonad.pure_bind, Nat.reduceAdd,
      List.getElem!_cons_succ,
    List.getElem!_cons_zero, if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, S.spanAxes]
  refine .one (.store (cellName (i + 1) "q/sum") longQueries HS.bare_query) fun sq hq => .one (.store (cellName (i + 1) "k/sum")
      longKeys HS.bare_key)
    fun sk hk => .one (.store (cellName (i + 1) "v/sum") longKeys HS.bare_key) fun sv hv => .require fun _ => ?_
  let B := wholeBatch; let j := i + 1; let Z := Every.siteAt M.settings B j; let ps := Every.pieces M.settings P B j
  let data (x : Both) := Spec.Based (Every.data M.settings P B) x.W
  have nums x (d : data x) := Every.numbers_based d le
  have turns x (d : data x) : Turns C.toCommon turnedDict _ _ x := have a := h.arrays x d; ⟨a.2.1.1, a.2.1.2, a.2.2.1⟩
  have scale x (d : data x) : Spec.Based (scales j L) x.W := (nums x d).mono (by simp [scales, Every.numbers, hL, j])
  have qk : L.q.scale.size ≠ 1 ∧ L.k.scale.size ≠ 1 := by omega
  let tq := Every.queryTable M.settings P B j; let tk := Every.keyTable M.settings P B j; let K := tok B [hA, pA, cA]
  refine .either (.bind (Q := fun r l => Tells (fun x => data x ∧ Named x (cellName j "q/sum") longQueries sq ∧
      Named x (cellName j "k/sum") longKeys sk ∧
      Named x (cellName j "v/sum") longKeys sv) l (["queries", "keys", "q", "k", "v"].map (cellName j)) (fun x =>
          (tq.own.Hold x.W ∧ tk.own.Hold x.W ∧
        x.Zero (Ints.held j "v" K - (tk.cell.number (L.k.shift + L.v.shift) L.v.bits - Ints.pow2 (L.v.bits - 1)))) ∧ (x.honest →
            (keptWhole B j).Hold x.W))
      [tq, tk] (Projects j r) ∧ ∃ a b, r.tables = [a, b] ∧ .table a (cellName j "queries") longQueries ∈ l ∧
          .table b (cellName j "keys") longKeys ∈ l ∧
        ByToken b keyAxes (keyFields L) 1 false ∧ 0 < L.v.top ∧ Clamps l (keyClamp L b)) ?_ fun H l3 ⟨T3, ta, tb, u, ma, mb,
            keys⟩ => ?_)
  · simp only [tq, tk, Every.queryTable, Every.keyTable, Every.shift, Every.turned, j, hL]
    cases L.rotary <;> refine (Does.project HS j _ _ _ _ (by exact okv) (by exact qk)).mono fun _ _ k => ⟨k.1.mono (fun x k =>
        ⟨scale x k.1, ?_, ?_,
      k.2.2.2.is HS.key⟩) .rfl (fun _ _ => .rfl) fun _ => id, k.2⟩
    · exact ((h.arrays x k.1).2.2.2.mono (by inside)).mul (k.2.1.is HS.query)
    · exact (k.2.2.1.is HS.key).congr fun _ _ _ => (one_mul _).symm
    · exact (((turns x k.1).mono (E := headOn turnedHeads turnedDict) (by inside)).rotated (g := longGroups piece ++
          [[Model.query], turnedHeads]) k.2.1 HS.head (Dict.valid _) (by simp)).mono (by inside)
    · exact (((turns x k.1).mono (E := (hA, turnedHeads) :: turnedDict) (by inside)).rotated (H := [hA]) (g := longGroups piece
          ++ [turnedHeads]) k.2.2.1
        ((spells_long.mono (List.subset_cons_self ..)).append (.one (.head _) .nil)) (Dict.valid _) (by simp)).mono (by inside)
  let X' := { X with direct := W.direct }; let g := longGroups piece ++ [[Model.query], turnedHeads]
  let E : Every.Device := ⟨W.soft L.soft, L.boost, .some J, Every.run M.settings P j, W.seam, W.past, W.ties⟩
  have hE : Every.device M.settings P (i + 1) = E := by simp only [E, j, Every.device, hL, hW, hJ, if_neg some]
  have tabs : longTabs P j = [tq, tk] ++ E.tabs Z j ps := hE ▸ rfl
  obtain ⟨⟨ok, -⟩, okJ⟩ := of_decide_eq_true (show E.ok from hE ▸ seg.cutting.2)
  have cells' : (W.soft L.soft).cells = .some X' := congrArg (Option.map _) cells
  have ok own := (of_decide_eq_true (ok own)).1
  have F : Fitted E W X' := by
    have a := ok true; have b := ok false
    simp only [Soft.shaped, Every.Device.curve, E, cells', if_true, Bool.false_eq_true, if_false] at a b
    exact ⟨cells', direct, few, ⟨a, b⟩, rfl, rfl, rfl, rfl, boost⟩
  have join : E.join = .some J := rfl
  obtain ⟨⟨-, -, -, most, -⟩, size⟩ := okJ J join
  rw [F.cells] at size; replace size := (of_decide_eq_true (of_decide_eq_true size).1).1
  replace most : J.weights.head! = 2 ^ J.live := by rw [← most, Join.weight]; cases J.weights <;> rfl
  have cover := Every.cover S.ok le
  have skip : Z.skip ≠ 0 := by
    obtain ⟨n, k, c, p, a, b, -⟩ := long_sizes P; rw [seg.skip, a, b, Nat.mul_div_cancel_left _ (by omega)]; omega
  have G0 x (d : data x) : Mapped Z.lead .lead x.W := ⟨_, _, cover.lead skip, .head _, Every.Device.data_lead (Every.site_data
      S.ok le d) skip⟩
  obtain ⟨perm, nodup⟩ := cuts_perm seg
  let q (y : String × ℕ × ℕ × ℕ) := cutPiece (Every.run M.settings P j) y.2; let ys := listedCuts P j
  have perm' : (ys.map fun y => (q y, ps.idxOf (q y))).Perm ps.zipIdx := by
    rw [show ps.zipIdx = ps.map fun q => (q, ps.idxOf q) from List.ext_getElem (by simp) (by
        simpa using fun _ _ => (nodup.idxOf_getElem ..).symm)]
    exact (List.map_map ▸ perm.map fun q => (q, ps.idxOf q) :)
  have bh : Bare (tokens ++ Model.query :: heads) := fun a m => HS.bare_query a (by simp [queryAxes, keyAxes] at m ⊢; tauto)
  have ch {A : Axes} (n : A.Nodup) (p : A.Perm (tokens ++ Model.query :: heads)) : Covers g A := HS.covers (pre :=
      [[_]]) (more := []) n (by simpa using p)
  obtain ⟨_, _, _, T⟩ := h.opening j seg
  simp only [show ∀ n, scoresUnder.V n W X = scoresUnder.V n W X' from fun _ => rfl,
    show ∀ n, joinedPiece.V longer n W X = joinedPiece.V longer n W X' from fun _ => rfl]
  refine .one (.words (cellName j "heads") g bh) fun row ⟨Fr, ax⟩ => .one (.store (cellName j "row_top") g bh) fun top ht =>
    (Does.scoresUnder P j ps.length (E := E.plain) T { F with } (E.plain.marked Z.lead j ps.length .lead) fun t y D K s =>
        ?_).bind fun r0 l4 ⟨c4, T4⟩ => ?_
  · have : t.table.width = E.soft.far + (X.size + (1 + X.gates.length)) := by simp [K.width, cellFields]; rfl
    rw [show Grid.field.V t "top" = t.run (E.soft.far + X.size) 1 from K.field _]
    exact (Is.ofPlane s (by omega)).congr fun _ _ _ => by
      simp [Every.Device.marked, Every.Device.curve, Every.Device.plain, Every.Piece.lead, Soft.direct, Soft.mark, F.cells, X',
          direct]; rfl
  let z1 k q := E.atTop Z j k q J; let z2 k q := Every.Device.share Z j k q J * Every.Device.onLine Z j k q "piece/total"
  let z3 k q := Every.Device.share Z j k q J * Ints.held (j.pair k) "piece/mix" (Every.Device.lined Z q [pA, cA])
  let on' (z : ℕ → Every.Piece → Spec.Ex) y := Every.Device.fromRows Z (q y) (z (ps.idxOf (q y)) (q y))
  let I := Pieced (fun x => (data x ∧ Projects j H x) ∧ Named x (cellName j "row_top") g top)
    (fun y => tileNames j (ps.idxOf (q y)) ++ Every.lineKeys.map (cellName (j.pair (ps.idxOf (q y)))))
    (fun y x => (E.laid Z j (ps.idxOf (q y)) (q y)).Hold x.W ∧ (E.joining Z j (ps.idxOf (q y)) (q y) J).Hold x.W) (longTabs P j)
    fun x y => Totalled x (on' z1 y) (on' z2 y) (on' z3 y)
  have cut : ys = (cuts longer W L.rotary).1.flatten ++ (cuts longer W L.rotary).2 := by simp only [ys, listedCuts, j, hL, hW]
  generalize hj : (fun y : String × ℕ × ℕ × ℕ => joinedPiece.V longer _ W X' _ H J _ >>= _) = joined
  have many (us) (s : us ⊆ ys) : Does (us.mapM joined) (I us) := .inTurn .nil fun y m => by
    obtain ⟨_, _, _, T⟩ := h.tiles j seg y (s m)
    have mem := perm'.subset (List.mem_map_of_mem (s m))
    have G x (d : data x) : Mapped Z (q y) x.W := ⟨_, _, cover.cover, List.fst_mem_of_mem_zipIdx mem, Every.Device.data_rest
        (Every.site_data S.ok le d)⟩
    subst hj
    refine (Does.joinedPiece P j (ps.idxOf (q y)) T F join (of_decide_eq_true S.ok).1.2.2.2.1.1 ⟨some, size⟩).bind fun r l ⟨c,
        R⟩ => .pure fun _ _ _ k =>
      Pieced.append (ys := [y]) (rs := [_]) ⟨⟨by simpa using c.1, rfl, by simpa using c.2⟩, ?_⟩ k
    exact (R.append (tabs := longTabs P j) (fun x k => ⟨⟨G x k.1.1, k.1.2⟩, T.above (G x k.1.1) (k.2.is HS.head)⟩)
        (List.cons_subset.2 ⟨tabs ▸ .tail _ (.tail _ (.tail _
      (List.mem_append_left _ (List.mem_map.2 ⟨_, mem, rfl⟩)))), List.nil_subset _⟩) (.nil fun x k =>
          .cons (T.back (G x k.1.1.1) k.2) .nil)).mono
      (fun _ => id) (by simp) (by simp [q]; exact fun _ _ _ _ => .rfl) fun _ => id
  have coarse := makes_coarser P seg; simp only [hL, hJ, hE] at coarse
  let all z t f := E.plus Z ps (Every.Device.gathered Z ps z) t f; let A := W.soft L.soft; let w := Ints.heads B j [gA, hA]
  let marks := all z1 0 fun D Z k q => Every.Device.count Z q (D.marked Z j k q)
  let total := all z2 J.live fun _ Z => Every.Device.total Z j
  let mix := all z3 J.live fun _ Z => Every.Device.mix Z j
  have sums z t f V e : (all z t f).val V e = (ys.map fun y => (on' z y).val V e).sum +
      2 ^ t * (Every.Device.fromRows Z.lead .lead (f E.plain Z.lead ps.length .lead)).val V e := by
    simp only [all, Every.Device.plus, if_neg skip, Every.Device.gathered, Ex.val_add, Ex.val_mul, Ints.val_pow2, Ex.val_total,
        List.map_map, ← (perm'.map _).sum_eq]
    rfl
  rw [add_comm J.finer]
  refine (Does.inTurn (I := fun a b => I a.flatten b.flatten) .nil fun us m => (many us fun y u => cut ▸ List.mem_append_left _
      (List.mem_flatten.2 ⟨_, m, u⟩)).mono fun _ _ k _ _ _ => k.append).bind fun own l5 O =>
          (many _ (cut ▸ List.subset_append_right ..)).bind fun pairs l6 Pr =>
    .made coarse fun co hco => .one .hashLast fun _ _ => (Does.average HS j _ marks (E.factor Z * total) mix (Ten.given j "o"
        (each [gA, hA]))
      (E.factor Z * w.number (A.top + W.ties) A.m) Fr (by simpa using sized.2.2.1)).bind fun ⟨code, rest, out⟩ l7 ⟨T7, ⟨c7, Fc⟩,
          m6, m7⟩ => .pure ?_
  obtain ⟨⟨c5, -, idle⟩, T5⟩ := cut ▸ O.append Pr
  rw [← List.append_assoc l5]; generalize l5 ++ l6 = l5 at *
  have wr : row.table.width = A.top + W.ties + A.m + A.rest + A.rest := by simp [Fr.width, A, add_assoc]
  have Vq := HS.valid.tail; have names := newName_two (a := card) (b := home) (c := piece) (d := card)
  have names' : newName [home] [card] piece = piece ∧ newName [home] [card] home = card :=
    ⟨(List.cons.inj (map_newName_off (Names.disjoint [piece] [home]))).1, by simp [newName]⟩
  let feat x := Named x (cellName i "stream/features") (longGroups card ++ [Model.features M.settings.code]) stream.features
  have sp {D} (u : keyOn (home :: ownHeads) [] ⊆ D) : Spells D (each [hA, pA, cA]) [home :: ownHeads, [pair], coordinate] :=
    .one (u (by simp)) (.one (u (by simp)) (.one (u (by simp)) .nil))
  have opened {x key} {a b : Atom.V} (d : data x) (s : feat x) k (k' : Named x ⟨.weight, j, "first_" ++ key⟩ [home :: ownHeads,
      [pair], coordinate] b) :
      Is x (keyOn turnedHeads turnedDict) (Common.opened.V C.toCommon (Tensor.rename.V (headSums.V stream a) [card,
          home] [piece, card])
        (Tensor.rename.V b [home] [card])) ((openedOf M.settings B j key).val x.W) :=
    (((h.arrays x d).1.2.mono (by inside)).mul ((is_headSums (D := keyOn (home :: ownHeads) (longDict card)) s (spells_long.mono
        (by inside)) (sp (by inside)) k
      (Dict.valid _)).turn [] names)).add (((h.arrays x d).1.1.mono (by inside)).mul (Is.turn [] (k'.is (sp (by inside))) names'))
  have cq {y : Atom.V} (k : y.axes = tokens ++ queryAxes ∧ Proper (tokens ++ queryAxes)) : Covers longQueries y.axes :=
    HS.covers (pre := [[_]]) (k.1 ▸ k.2.1) (by simp [k.1, queryAxes, keyAxes])
  have ck {y : Atom.V} (k : y.axes = tokens ++ keyAxes ∧ Proper (tokens ++ keyAxes)) : Covers longKeys y.axes :=
    HS.covers (pre := []) (k.1 ▸ k.2.1) (by simp [k.1, keyAxes])
  have out : E.output Z j ∈ longTabs P j := tabs ▸ .tail _ (.tail _ (.head _))
  refine ⟨⟨_, _, T0.append (fun _ _ => trivial) (List.nil_subset _)
    (.kept Vq HS.query (cq hq.1) (sumsOf M.settings B j "q" [gA, hA, pA, cA]) (fun x k => .of_has ((is_headSums (D :=
        queryOn (home :: ownHeads) (longDict card))
      k.1.2 (spells_long.mono (by inside)) (.one (.head _) (sp (by inside))) k.2.1 (Dict.valid _)).turn [_] names) hq.2)
    (.kept Vq.tail HS.key (ck hk.1) _ (fun x k => (opened k.1.1.1 k.1.1.2 k.1.2.2.1 k.1.2.2.2.2.1).of_has hk.2)
    (.kept Vq.tail HS.key (ck hv.1) _ (fun x k => (opened k.1.1.1.1 k.1.1.1.2 k.1.1.2.2.2.1 k.1.1.2.2.2.2.2).of_has hv.2)
    (T3.append (fun x k => ⟨k.1.1.1.1.1, k.1.1.2, k.1.2, k.2⟩) (List.subset_append_left ..)
    (.know (fun x => data x ∧ Projects j H x) (fun x k => ⟨k.1.1.1.1.1.1, k.2⟩)
    (.table HS.valid_head HS.head Fr.good (ch Fr.good.axes.1 ax) wr
    (.kept HS.valid_head HS.head (ch (ht.1.1 ▸ ht.1.2.1) (.of_eq ht.1.1)) (E.rowTop Z j) (fun x k => .of_has ?_ ht.2)
    (T4.append (fun x k => ⟨⟨G0 x k.1.1.2.1, k.1.1.2.2⟩, T.above (G0 x k.1.1.2.1) (k.2.is HS.head)⟩) ?_
    (T5.append (fun x k => ⟨k.1.1.1.2, k.1.2⟩) (fun _ => id) (.skip ⟨rfl, trivial, trivial, fun _ => ⟨trivial, fun _ _ _ =>
        trivial⟩⟩
    (T7.append (fun x k => ?_) (List.cons_subset.2 ⟨out, List.nil_subset _⟩) (.nil fun x k => ?_))))))
    (by simp [Fr.hashed]))))))), ?_, fun x => ?_⟩, ?_, ?_, tb, ⟨List.mem_append_right _ (.tail _ (.tail _ (.tail _
        (List.mem_append_left _ mb)))), keys.1, keys.2.1, ?_⟩, fun n => ?_⟩
  · rw [show Grid.field.V row "top" = row.run 0 A.top from Fr.field _]
    exact ((Is.run k.2.2 (by omega)).sub .intCast).congr fun _ _ _ => by rw [Every.Device.rowTop, Ex.val_sub]; rfl
  · exact List.cons_subset.2 ⟨tabs ▸ .tail _ (.tail _ (.tail _ (List.mem_append_right _
      (by rw [Every.Device.leading, if_neg skip]; exact .head _)))), List.nil_subset _⟩
  · obtain ⟨⟨⟨⟨⟨-, d, -⟩, -, s⟩, -⟩, lead⟩, rest⟩ := k; have lead := T.back (G0 x d) lead
    refine ⟨fun η e m => ?_, s, (Is.pieces (·.1) rest (fun _ _ k => k.1) lead.1).congr
        fun _ _ _ => by rw [sums, pow_zero, one_mul]; rfl,
      ⟨_, _, (hco x d).mono (by inside), (Is.pieces (·.2.1) rest (fun _ _ k => k.2.1) (Is.intCast.mul lead.2.1)).congr (g :=
          total.val x.W)
        fun _ _ _ => by rw [sums, most]; rfl, fun _ => ⟨rfl, rfl⟩⟩,
      (Is.pieces (·.2.2) rest (fun _ _ k => k.2.2) (Is.intCast.mul lead.2.2)).congr fun _ _ _ => by rw [sums, most]; rfl⟩
    have := listed_at (E := [(gA, [Model.query]), (hA, turnedHeads)]) (nums x d) (.tail _ (.tail _ (.head _))) m (by simp)
    rw [hE, hL] at this; simpa [Dict.axes, j, Every.Device.more, join] using this
  · have s := k.2.2; have : code.table.width = 16 := Fc.width
    rw [lowered.V, show Grid.field.V code "code" = code.run 0 16 from Fc.field _]
    exact Is.congr (by values) fun _ _ _ => by simp [j]
  · have := (perm'.map (·.2)).flatMap_right fun k => tileNames j k ++ Every.lineKeys.map (cellName (j.pair k))
    rw [List.zipIdx_map_snd, ← List.range_eq_range', List.map_map, List.flatMap_map] at this
    refine .trans ?_ (this.append_left _)
    simp only [List.perm_iff_count, Every.frontKeys, Every.rowKeys, List.count_append, List.count_cons, List.map,
        List.cons_append, List.nil_append,
      List.count_nil, Function.comp_def, j, ps, B]
    intro; omega
  · have each {R : ℕ → Every.Piece → Prop} : (∀ z ∈ ps.zipIdx, R z.2 z.1) ↔ ∀ y ∈ ys, R (ps.idxOf (q y)) (q y) := by
      simp only [← perm'.mem_iff, List.forall_mem_map]
    simp only [Rules.known, longRules, Every.project, Every.attention, Every.Device.attention, hold_all, List.forall_mem_cons,
        List.forall_mem_append,
      List.forall_mem_map, Every.Device.leading, hL, hE, valueOf, if_pos fine, Both.hold_iff x { zero := _ :: _, bits := _ },
          join, Option.elim,
      if_neg (show (Every.siteAt M.settings wholeBatch (i + 1)).skip ≠ 0 from skip), Soft.signedOf, Soft.half, show E.soft.bits
          = 0 from plain, if_true]
    rw [← each (R := fun k q => (E.laid Z j k q).Hold x.W ∧ (E.joining Z j k q J).Hold x.W)]
    same_parts
  · simp only [Pr.1.2.1, cuts]; split <;> simp
  · simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, List.forall_mem_map]
    exact ⟨⟨⟨_, g, by simp; exact .inr (.inr (.inl rfl)), by simp⟩, .mono ⟨_, _, m6, by simp⟩ (by inside), nofun⟩, fun us m r u =>
      (idle r (List.mem_append_left _ (List.mem_flatten.2 ⟨_, List.mem_of_mem_tail m, u⟩))).1.mono (by inside)⟩
  · simpa using c0.append (l' := .kept .. :: .kept .. :: .kept .. :: _) (keys.2.2.append (l' := .table .. :: .kept .. :: _)
      (c4.1.append (c5.append (l' := .last _ :: _) c7)))
  · exact u ▸ closes_at (fun r m => (idle r m).imp (·.mono (by inside)) (·.mono (by inside)))
      ⟨.mono ⟨_, _, m7, by simp⟩ (by inside), c4.2.mono (by inside), .mono ⟨_, _, ma, by simp⟩ (by inside)⟩ n
theorem Does.longAttention [T : ByTokens P] {C name stream} (h : @Shares _ byHeads P C) (le : i < layers)
    (b : HeadsBookedOn heads name (i + 1)) :
    Does (Long.attention.V longer P C i name (M.settings.block (i + 1)) stream) (LongAttends P (i + 1) stream) := by
  have := T.eight; have z : P.layers.size = layers := (of_decide_eq_true T.ok).1.2.2.2.2.2.2
  have HS : HeadSeats wholeBatch (longDict card) (longGroups card) (home :: ownHeads) := ⟨Dict.valid _, spells_long,
      T.own ▸ T.seats.axes.append_right _,
    by simp [allHeads, T.turned, T.own], letI := T.seats; haveI := T.parted; Seats.bare_with wholeBatch _⟩
  unfold Long.attention.V LongAttends
  rw [show P.layers[i]! = P.at (i + 1) from Array.getElem!_eq_getD, show longer.joins[i]! = longer.join (i + 1) from
      Array.getElem!_eq_getD, T.own] at *
  refine (@Does.attendByHeads _ _ byHeads P (i + 1) T.byHeads _ _ _ h i.succ_pos le b).bind fun A l ⟨⟨names, R, t, p, r⟩, c⟩ =>
    .assoc (.one (.store (cellName (i + 1) "o/back") _ HS.bare_query) fun y hy => .pure ⟨(t.append (fun x k => letI :=
        T.seats; ⟨k.1, k.2.features⟩) (fun _ => id)
      (.kept HS.valid.tail HS.query (HS.covers (pre := [[_]]) (hy.1.1 ▸ hy.1.2.1) (by simp [hy.1.1, queryAxes, keyAxes]))
          (backEx (i + 1))
        (fun x k => .of_has (Is.turn (A := [card, piece]) [_] k.2 (And.symm newName_two)) hy.2) (.nil fun x k =>
            ((k.2.is HS.query).add .ofNat).named))).mono
      (fun _ => id) p (fun x _ => by rw [and_true]; exact r x) fun _ => id, c.1, fun t m => (c.2.1 t m).mono (by simp), ?_⟩)
  obtain ⟨keys, ⟨a, b, c, d⟩, e⟩ := c.2.2
  exact ⟨keys, ⟨List.mem_append_left _ a, b, c, d.append (c' := []) rfl⟩, fun j => (e j).imp fun _ k => ⟨k.1, fun t m =>
      (k.2 t m).mono (by simp)⟩⟩
end Readable.Direct
