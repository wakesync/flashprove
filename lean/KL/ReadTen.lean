-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadTen.lean: under public numbers, the network in the tensors runs as the program of KL/Ten or KL/Every. -/
import KL.ReadTransformer
import KL.ReadTenRoom
import KL.MemberTen
namespace KL.Eval.Transformer
open Finset KL.Eval.Int Says
open Ten (Dims Settings)
open Spec (Tensors)
local notation "Mixer" => StatementLanguage.Attention
theorem line_flat (K : ByteCode) (D y) : (lineAt K D y).get = flat K.coding D y := by cases K <;> rfl
theorem norm_is {n : RMSNorm} {c} (h : (n.rules c).Hold) : NormIs true n (Says.Ten.scale n.ten n.code.coding) ∧ (c.isSome → n.residualGain = some n.ten.gain) ∧ (c = none → n.residualGain = none) := by
  simp only [RMSNorm.rules, Rules.Hold, List.forall_mem_cons, decide_eq_true_eq] at h; obtain ⟨a, b, d, -⟩ := h
  refine ⟨⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, a, ?_⟩, ?_⟩
  · revert b; simp only [Says.Ten.scale, RMSNorm.ten]; cases n.out.flag <;> simp [flagOf]
  revert d; simp only [RMSNorm.ten]; cases n.residualGain <;> cases c <;> simp
theorem piece_eq (P : PiecewiseCurve) (g steps x) : P.at steps x = (P.ten g).curve steps x := by
  have s (z : ℤ) (c : List ℤ) : (List.zipWith (· * ·) c (takeSteps steps z).1).sum = Spec.weigh (Ints.stepBit steps z) 0 c := zip_at _ _ _ 0 fun k => by rw [(steps_eq ..).2.2, Nat.zero_add]
  simp only [PiecewiseCurve.at, Ten.Group.curve, Ten.Group.under, PiecewiseCurve.ten, s, List.getD_eq_getElem?_getD, List.getElem?_drop, List.headD_eq_head?_getD, List.head?_drop]; rfl
theorem mlp_is {S : Settings} {M : MLP} {s K D u half under e} (h : (M.rules s).Hold) (p : 0 < M.shift) : MlpIs K.coding D M (tenNeurons K D u M half (under e)) (Says.Ten.half S M.ten u half under) (Says.Ten.neurons M.ten) e := by
  have f := M.facts h
  simp only [MLP.rules, Rules.Hold, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq] at h; obtain ⟨-, b, c, d, g, -, k, -⟩ := h
  refine ⟨f.2.2.1.trans (mul_comm ..), ⟨rfl, p⟩, fun n m => ?_, fun n _ => ⟨line_flat .., line_flat .., fun _ => rfl⟩⟩
  have lt : n / 128 < M.hidden / 128 := by omega
  have size : M.ten.groups.size = M.hidden / 128 := by omega
  generalize n / 128 = j at *
  refine ⟨?_, fun x => ?_⟩
  · rw [k.1]; simp only [Says.Ten.half, Ten.Half.count, size, List.getD_eq_getElem?_getD, List.getElem?_append, List.length_replicate, List.getElem?_replicate]
    by_cases z : j + 1 = M.hidden / 128
    · rw [if_pos z, if_neg (by omega), show j - _ = 0 by omega]; rfl
    rw [if_neg z, if_pos (by omega), if_pos (by omega)]; rfl
  have y := c.2 _ (List.getElem_mem (c.1 ▸ lt))
  rw [d, Activation.at, piece_eq _ M.gateScale[j]]
  simp [Says.Ten.half, Ten.Half.group, MLP.ten, c.1, g.1, lt, PiecewiseCurve.ten, y.1.le]
theorem soft_eq {T : ExpTable} (h : T.formed) (k) : T.at = (T.soft k).weight ∧ (T.soft k).near = 1 ∧ (T.soft k).shift = k ∧ (T.cells.isSome → (T.soft k).octave = 2 ^ (T.shift + 1)) := by
  rcases T with s | s | ⟨a, b, _ | c, g, f⟩
  on_goal 3 =>
    refine ⟨funext fun x => ?_, rfl, rfl, nofun⟩
    obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1)
    simp [ExpTable.at, curve_eq]; rfl
  all_goals exact ⟨funext (ExpTable.at_cells rfl), rfl, rfl, fun _ => rfl⟩
variable {x : Numbers} {S : Settings} {w : Tensors} {y : Attention × FeedForward} {i : ℕ}
/-- Shifts are positive. -/
def Shifted (y : Attention × FeedForward) : Prop := (0 < y.1.qShift ∧ 0 < y.1.kShift ∧ 0 < y.1.vShift ∧ 0 < y.1.pvShift) ∧ 0 < y.2.mlp.shift ∧ ∀ R ∈ y.2.routed, 0 < R.expert.shift
theorem feed_is (k : Keygen.Keyed x S) (m : y ∈ x.layers) (p : Shifted y) (b : S.block (i + 1) = block y.1 y.2) : let K := y.1.norm.code; let D := x.ends.dModel; let u := w (i + 1)
    FeedIs D y.2 (tenNeurons K D u y.2.mlp "" []) (tenRouter D u y.2) (tenExperts K D u y.2) (Says.Ten.layer S w i) (Says.Ten.neurons y.2.mlp.ten)
      (y.2.routed.map fun R => { Says.Ints.routed (Says.Ten.neurons R.expert.ten) with router.experts := Dims.experts }) := by
  intro K D u; obtain ⟨-, -, ⟨-, own⟩, more⟩ := k.layer m
  simp only [Says.Ten.layer, b]
  refine ⟨rfl, rfl, ⟨mlp_is (under := fun _ => []) own p.2.1, rfl⟩, by simp, fun R r e z => ?_⟩
  rw [r] at z; cases z; have := Dims.sizes.2.2.2.2.1
  simp only [Int.block, tenRouter, tenExperts, Option.mem_def.1 r, Option.map, Option.elim, Option.any]
  exact ⟨⟨(more R r).2.1, (more R r).2.1 ▸ this, rfl⟩, ⟨funext (curve_eq _ _), rfl, rfl⟩, fun j _ => ⟨rfl, mlp_is (under := ([·])) (more R r).1 (p.2.2 R r)⟩⟩
theorem attn_is {A : Mixer} {N : Says.Ints.Numbers} {Y rows θ} (k : Keygen.Keyed x S) (m : y ∈ x.layers) (p : Shifted y) (b : S.block (i + 1) = block y.1 y.2) (code : S.code = x.ends.embedding.norm.code.coding)
    (hN : N.layer i = Says.Ten.layer S w i) (table : ∀ a b t c, (N.cos a b t c, N.sin a b t c) = x.turns.getD (64 * t + c) 0)
    (shape : (A.heads = Dims.heads * Dims.queries ∧ A.keyHeads = Dims.heads ∧ A.size = 128 ∧ A.grouping = .even) ∧ A.firstIsWeight = true ∧ A.queryBias = .none ∧ A.keyBias = .none ∧ A.valueBias = .none)
    (pos : A.position = if y.1.pos.isSome then .rotary θ 0 128 128 .halves .none else .none) (turn : ∀ R ∈ y.1.pos, ∀ t, R.period.elim t (t % ·) = Way.turn Y t)
    (late : ∀ t < rows, (y.1.temperature.elim (1, 0) fun T => (T.at t, 11)) = Y.late t) (start : ∀ t, (y.1.mask.elim 0 fun n => t - t % n) = Y.start t)
    (several : ∀ t < rows, (y.1.softmax.blockwise.filter fun B => B.chunk ≤ t ∧ B.block ≤ t - Y.start t).isSome = Y.several t)
    (joined : ∀ B ∈ y.1.softmax.blockwise, ∀ t, Y.several t → B.block = Y.block ∧ 2 ^ (y.1.softmax.curve.shift + 1) = Y.step ∧ (B.rescaleFactors.getD · 0) = Y.share ∧ B.rescaleBits + B.guardBits = Y.more) :
    AttnIs true rows y.1 (tenAttention x.ends.embedding.norm.code x.ends.dModel (w (i + 1)) y.1) (tenEnds x w) A N i Y Dims.queries id := by
  obtain ⟨⟨-, ⟨h1, h2⟩, ⟨-, q64⟩, -, k64⟩, -⟩ := k.layer m; have near := (Numbers.shaped k.offered m).1.2
  have all := Numbers.rule k.offered m
  simp only [Attention.rules, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq] at all
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, flag, formed, -⟩, -⟩ := all; have soft := soft_eq formed y.1.pvShift
  have pair (e) (he : e < 128) : (Says.Ints.paired A.position e).1 % 64 = e % 64 := by rw [pos]; split <;> simp [Says.Ints.paired]
  have H : y.1.heads = y.1.kvHeads * Dims.queries := by rw [h1, h2, mul_comm]
  have get (l : List ℤ) (i) : l.toArray.getD i 0 = l.getD i 0 := by simp
  refine ⟨⟨H, h2 ▸ shape.1.1, h2 ▸ shape.1.2.1, shape.1.2.2.1⟩, fun n => ?_, ⟨shape.2.1, shape.2.2.1, shape.2.2.2.1, shape.2.2.2.2, by rw [hN, Says.Ten.layer, b]; rfl⟩, fun _ => rfl, fun _ => .rfl,
    fun t _ T h n v v' e j hj => ?_, fun n hn => ?_, fun n hn e he => ?_, ?_, ?_, late, start, several, joined⟩
  · simp [Says.Ints.group, shape, StatementLanguage.Grouping.group, Dims.sizes.2.2.1.1]
  · simp only [id] at e ⊢; rw [Says.Ints.turned, pos]; cases z : y.1.pos; · exact e j hj
    rename_i R; have c := table 0 0 (Y.turn t) (j % 64); have := near R z; rw [← turn R z] at c ⊢; obtain ⟨_ | _, period⟩ := R; swap; · cases this
    simp only [rotate, Option.map, Option.elim_some, RoPE.angles, mat, vec_get, tenEnds, parts h j hj, ← c, Option.isSome_some, if_true, reduceCtorEq, if_false, Says.Ints.paired, Says.Ints.tableOf, e j hj, decide_eq_true_eq]
    by_cases u : j < 64
    · rw [if_pos u, if_neg (by omega), add_assoc, e _ (by omega), Nat.mod_eq_of_lt (show j + 64 < 128 by omega)]
    rw [if_neg u, if_pos (by omega), show 128 * h + j - 64 = 128 * h + (j - 64) by omega, e _ (by omega), show (j + 128 / 2) % 128 = j - 64 by omega]
  · have a := among_parts (H ▸ hn); have z : Dims.heads * (n / y.1.kvHeads) + n % y.1.kvHeads = n := h2 ▸ Nat.div_add_mod ..
    simp only [hN, Says.Ten.layer, b, a, z, Int.block, get, id, if_true, Says.Ten.scale, code, true_and]
    exact fun e he => by simp only [tenAttention, line_flat, parts n e he, pair e he, flat_getD q64 n _ (Nat.mod_lt e (by omega)), tenEnds, and_self, implies_true]
  · simp only [hN, Says.Ten.layer, b, Int.block, get, id, if_true, Says.Ten.scale, code, tenAttention, line_flat, parts n e he, pair e he, flat_getD k64 n _ (Nat.mod_lt e (by omega)), tenEnds, pow_zero, one_mul, List.append_nil, and_self]
  · simp only [hN, Says.Ten.layer, b, Int.block, soft, p.1, and_self]
  · simp only [hN, Says.Ten.layer, b, Int.block, soft, if_true, true_and, flagOf, Bool.false_eq_true, if_false, ← flag]
/-- The ends of a key's model. -/
structure Ended (M : Ends.Model) (S : Settings) : Prop where
  (sizes : M.vocabulary = Dims.tokens ∧ M.used = Dims.used ∧ M.channels = Dims.width ∧ M.lines = Dims.lines ∧ M.body.probes = S.layers.size + 1) (head : M.low = S.unit - 10 ∧ M.width = S.width)
  (plain : M.framed = false ∧ M.gained = false ∧ M.clamps = true ∧ M.start.isSome)
theorem mapIdx_range {α β} (f : ℕ → α → β) (l : List α) (d) : l.mapIdx f = (List.range l.length).map fun i => f i (l.getD i d) := List.ext_getElem (by simp) fun i h _ => by simp [show i < l.length by simpa using h]
theorem same_of {T num att sup} {M' : T} {M context rows L} (A : ℕ → Mixer) (Y : ℕ → Way) (k : Keygen.Keyed x S) (e : S = x.settings S.dims) (ends : Ended M S) (p : ∀ y ∈ x.layers, Shifted y) (deep : L ≤ x.layers.length)
    (roomy : Roomy (Says.Ten.numbers S w M) Dims.width S.layers.size (Dims.heads * Dims.queries) fun i => Says.Ten.second (S.block (i + 1)))
    (hN : num M' = Says.Ten.numbers S w M) (each : ∀ i y, x.layers[i]? = some y → S.block (i + 1) = block y.1 y.2 → AttnIs true rows y.1 (tenAttention x.ends.embedding.norm.code x.ends.dModel (w (i + 1)) y.1) (tenEnds x w) (A i) (num M') i (Y i) Dims.queries id ∧
      ∀ X t, Says.Ints.Branch.sum (att (A i) x.ends.dModel M' i X t) = (Y i).attention (A i) x.ends.dModel (num M') i X t ∧ ((A i).heads = Dims.heads * Dims.queries ∧ (A i).size = 128) ∧
        ((Y i).several t → 0 < (Y i).step ∧ 0 < (Y i).block ∧ ∀ e, 0 ≤ (Y i).share e)) :
    Same ((readTen x w).run L) ((variant num att false sup).meaning (shape M context fun i => [Says.Ints.block [.attention (A i)], Says.Ten.second (S.block (i + 1))]) M') rows := by
  have all := List.all_eq_true.1 k.offered
  simp only [Numbers.rules, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq] at all
  obtain ⟨⟨⟨⟨-, some, -, -, -, -, proj, one, mask, -⟩, first⟩, -⟩, -⟩ := all
  have z := k.sizes; have d := k.depth; have fit := S.dims.fit
  have made : Dims.lines = Numbers.lines x.ends.vocab := by
    have := k.dims; unfold Numbers.dims Dims.make at this; dsimp only at this; split_ifs at this
    rw [show Settings.sized = _ from (Except.ok.inj this).symm]; rfl
  let y i := x.layers.getD i (x.layers.head some.1); have at' {i} (h : i < x.layers.length) : x.layers[i]? = .some (y i) := by simp [y, h]
  have b {i} (h : i < x.layers.length) : S.block (i + 1) = block (y i).1 (y i).2 := by rw [e]; simp [Settings.block, Numbers.settings, y, h]
  have code : S.code = x.ends.embedding.norm.code.coding := by rw [e]; rfl
  have o (i) (h : i ≤ x.layers.length) : opening (num M') x.layers.length i = Says.Ten.scale (S.outer i) S.code := by
    rw [opening, hN]; split; · rfl
    rw [show i = S.layers.size by omega]; rfl
  have rules {i} (h : i < x.layers.length) := Numbers.rule k.offered (List.mem_of_getElem? (at' h))
  rw [← hN, z.1.1, d] at roomy; obtain ⟨Inv, Mid, start, keeps⟩ := roomy
  have last {i} (h : i < x.layers.length) : Says.Ten.second (S.block (i + 1)) = second (Says.Ten.neurons (y i).2.mlp.ten) ((y i).2.routed.map fun R => { Says.Ints.routed (Says.Ten.neurons R.expert.ten) with router.experts := Dims.experts }) := by
    rw [b h, Says.Ten.second, second, Int.block]; dsimp only; cases (y i).2.routed <;> rfl
  refine same (d := x.layers.length) (G := Dims.queries) (π := id) (fun i => let K := (y i).1.norm.code; let u := w (i + 1); let D := x.ends.dModel
      ⟨(y i).1, tenAttention x.ends.embedding.norm.code D u (y i).1, (y i).2, tenNeurons K D u (y i).2.mlp "" [], tenRouter D u (y i).2, tenExperts K D u (y i).2, A i, Says.Ten.neurons (y i).2.mlp.ten,
        (y i).2.routed.map fun R => { Says.Ints.routed (Says.Ten.neurons R.expert.ten) with router.experts := Dims.experts }, Y i⟩) Inv Mid (List.length_pos_iff.2 some.1)
    (mapIdx_range ..)
    ?_ ⟨rfl, rfl, ends.sizes.1.trans z.1.2.1, ends.sizes.2.2.1.trans z.1.1⟩ (fun _ => ⟨by rw [hN]; simp [Says.Ten.numbers, ends.plain, made, readTen, tenEnds], deep⟩) nofun ⟨?_, ?_, fun v => ⟨?_, start v⟩⟩ (fun i hi => ?_)
    (fun i _ c V k => by rw [opening, if_pos (by omega)]; exact (keeps i (by omega)).1 V k) (fun v hv => ?_) ?_
  · simp only [shape, ends.sizes, d, Nat.add_sub_cancel]; refine List.map_congr_left fun i m => ?_
    rw [last (List.mem_range.1 m)]; rfl
  · rw [o 0 (Nat.zero_le _), code, show S.outer 0 = x.ends.embedding.norm.ten by rw [e]; rfl]; exact (norm_is first).1
  · rw [o 0 (Nat.zero_le _), show S.outer 0 = x.ends.embedding.norm.ten by rw [e]; rfl]; exact (norm_is first).2.1 rfl
  · rw [hN]; funext c; simp only [readTen, tenEnds, Says.Ten.numbers, endsOf, Ends.Model.looked, ends.sizes, made, z]
  · have r := rules hi; have m := List.mem_of_getElem? (at' hi)
    simp only [Attention.rules, FeedForward.rules, List.forall_mem_append] at r
    have inner := norm_is r.1.1.1.2; have outer := norm_is r.2.1.2; have c := (k.layer m).2.2.1.1
    refine ⟨⟨(each i _ (at' hi) (b hi)).1, by rw [hN]; simp only [Says.Ten.numbers, Says.Ten.layer, b hi]; exact inner.1, inner.2.2 rfl⟩, ⟨hN ▸ feed_is k m (p _ m) (b hi), ?_⟩, fun X t => ((each i _ (at' hi) (b hi)).2 X t).1,
      fun s t _ _ => by intro X; have := ((each i _ (at' hi) (b hi)).2 X t).2; have := (keeps i hi).2.1 _ _ (s t) X t this.1 this.2; simp only [X, opening, if_pos hi] at this ⊢; exact this, fun s t c k => ?_⟩; swap
    · have wide := ends.sizes.2.2.1.trans z.1.1; have := (keeps i hi).2.2 (shape M context fun i => [Says.Ints.block [.attention (A i)], Says.Ten.second (S.block (i + 1))]) s t wide c k
      dsimp only at this; rw [last hi] at this; convert this; exact congrArg (Says.Ints.normed _ · _ _) wide.symm
    rw [o _ hi, Settings.outer, if_neg i.succ_ne_zero, b hi, code, ← c]; exact ⟨outer.1, outer.2.1 rfl⟩
  · replace hv : v < x.ends.vocab := hv
    have u := k.unused (N := readTen x w) rfl hv; have w' : S.width - 1 = x.ends.head.maskBits := by rw [e]; exact (Nat.eq_sub_of_add_eq mask).symm
    refine ⟨?_, ?_, fun _ _ => by rw [hN]; rfl⟩ <;> rw [u]
    · simp only [Rules.meaning, StatementLanguage.NumberFormat.meaning, shape, ends.sizes, ends.plain, z.1.2.1, hv]
      rw [Bool.eq_iff_iff]; by_cases c : Dims.used < x.ends.vocab <;> simp [c]; omega
    simp only [hN, Says.Ten.numbers, endsOf, Says.Ends.loss, shape, ends.sizes, ends.plain, ends.head, w', z.1.2.1]
    by_cases c : Dims.used < x.ends.vocab <;> simp [c, hv, readTen, tenEnds]; omega
  · rw [hN]; simp only [Says.Ten.numbers, endsOf, shape, ends.plain, ends.head, readTen, tenEnds, proj, one]; exact ⟨rfl, rfl, by rw [e]; rfl⟩
theorem turns_at (e : S = x.settings S.dims) (j) : (S.cos.getD j 0, S.sin.getD j 0) = x.turns.getD j 0 := by
  rw [e]; simp only [Numbers.settings, Array.getD_eq_getD_getElem?, Array.getElem?_map]; cases x.turns[j]? <;> rfl
theorem chosen (k : Keygen.Keyed x S) (m : y ∈ x.layers) : let chunk := x.chunked.map (·.1); ((∀ R ∈ y.1.pos, R.period = chunk) ∧ y.1.softmax.blockwise.map (fun b => (b.chunk, b.block)) = x.chunked) ∧
    (y.1.mask = (if y.1.pos.isSome then chunk else none) ∧ y.1.temperature = if y.1.pos.isSome then none else chunk.map (⟨·, 1⟩)) ∧ y.1.softmax.curve.formed ∧ ∀ B ∈ y.1.softmax.blockwise, (B.rules y.1).Hold := by
  have a := Numbers.rule k.offered m; have b := List.all_eq_true.1 k.offered
  simp only [Numbers.rules, Attention.rules, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq] at a b
  obtain ⟨⟨⟨-, c⟩, -, -, -, d, f, g, -, -, -, -, h, -⟩, -⟩ := a
  refine ⟨⟨fun R u => ?_, d⟩, ⟨f, g⟩, h, fun B u => by rwa [u] at c⟩
  have := b.1.2; rw [(k.layer m).2.1.1 R u] at this; exact of_decide_eq_true (this _ (.tail _ (.tail _ (.tail _ (.head _)))))
theorem same_short {M base context rows L} (k : Keygen.Keyed x S) (e : S = x.settings S.dims) (ends : Ended M S) (p : ∀ y ∈ x.layers, Shifted y) (deep : L ≤ x.layers.length) (roomy : Roomy (Says.Ten.numbers S w M) Dims.width S.layers.size (Dims.heads * Dims.queries) fun i => Says.Ten.second (S.block (i + 1))) (short : x.chunked = none) :
    Same ((readTen x w).run L) (Says.Ints.rules.meaning (Says.Ten.program S base M context) (Says.Ten.numbers S w M)) rows := by
  have := same_of (w := w) (num := id) (att := Says.Ints.attention) (sup := Says.Ints.supports) (context := context) (rows := rows) (fun i => Says.Ten.mixer base (S.block (i + 1))) (fun _ => plain) k e ends p deep roomy rfl fun i y m b => by
    have m := List.mem_of_getElem? m; obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5, -⟩ := chosen k m
    simp only [short, Option.map_none, ite_self, Option.map_eq_none_iff] at c1 c2 c3 c4
    exact ⟨attn_is k m (p y m) b (by rw [e]; rfl) rfl (fun _ _ _ _ => turns_at e _) ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ (by rw [b]; rfl) (fun R u _ => by rw [c1 R u]; rfl) (fun _ _ => by rw [c4]; rfl) (fun _ => by rw [c3]; rfl)
      (fun _ _ => by rw [c2]; rfl) (fun _ _ _ => nofun), fun _ _ => ⟨plain_eq (by simp only [id, Says.Ten.numbers, Says.Ten.layer, b]; exact (soft_eq c5 _).2.1) ⟨⟨rfl, rfl⟩, rfl, rfl⟩, ⟨rfl, rfl⟩, nofun⟩⟩
  have v : variant id Says.Ints.attention false Says.Ints.supports = Says.Ints.rules := by unfold variant Says.Ints.rules; dsimp only; congr 1; funext _ _ _ _ o _ _; cases o <;> rfl
  convert this <;> first | exact v.symm | rfl
theorem same_long {M base rows L G} (k : Keygen.Keyed x S) (e : S = x.settings S.dims) (ends : Ended M S) (p : ∀ y ∈ x.layers, Shifted y) (deep : L ≤ x.layers.length) (roomy : Roomy (Says.Ten.numbers S w M) Dims.width S.layers.size (Dims.heads * Dims.queries) fun i => Says.Ten.second (S.block (i + 1))) (long : x.longer = some G) (le : rows ≤ x.ends.context) :
    Same ((readTen x w).run L) (Joined.rules.meaning (Joined.program S G base M) (Joined.numbers S G w M)) rows := by
  obtain ⟨⟨c, n⟩, chunked, hG⟩ := Option.map_eq_some_iff.1 long
  have all := List.all_eq_true.1 k.offered
  simp only [Numbers.rules, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq] at all
  have size : 1024 < c := (all.1.1.1.2.2.2.2.1.2.2 _ chunked).1; have wide : 0 < n := Nat.pos_of_dvd_of_pos (all.1.1.1.2.2.2.2.1.2.2 _ chunked).2.1 (by omega)
  refine same_of (num := Joined.Numbers.toNumbers) (att := fun A D N l X t => { sum := Joined.attention A D N l X t }) (sup := Joined.supports) (fun i => Joined.mixer G base (S.block (i + 1))) (fun i => joined (Joined.mixer G base (S.block (i + 1))) (Joined.numbers S G w M) i)
    k e ends p deep roomy rfl fun i y m b => ?_
  have J : G.join (i + 1) = y.1.softmax.blockwise.elim default fun b => ⟨b.rescaleBits, b.guardBits, b.rescaleFactors⟩ := by subst hG; simp [Ten.Longer.join, m]
  replace m := List.mem_of_getElem? m; obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5, c6⟩ := chosen k m; have soft := soft_eq c5 y.1.pvShift
  obtain ⟨B, hB, u⟩ := Option.map_eq_some_iff.1 (c2.trans chunked); obtain ⟨rfl, rfl⟩ := Prod.mk.inj u
  have r := c6 B hB; simp only [Blockwise.rules, Rules.Hold, List.forall_mem_cons, decide_eq_true_eq] at r; obtain ⟨r, cells, plus, -⟩ := r
  have g : (G.chunk = B.chunk ∧ G.keys = B.block ∧ G.bits = 11 ∧ G.offset = 1) ∧ ∀ t < rows, G.warmth.getD ((t + 1) / B.chunk) 0 = LogPosition.at ⟨B.chunk, 1⟩ t := by
    subst hG; exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun t lt => warmth_at (lt_max_of_lt_left (Nat.lt_succ_of_le (Nat.div_le_div_right (by dsimp only; omega))))⟩
  simp only [chunked, Option.map_some, hB, Option.elim_some] at c1 c3 c4 J
  have A : let A := Joined.mixer G base (S.block (i + 1)); Joined.chunk A = B.chunk ∧ A.mask = { span := if !y.1.pos.isSome then .all else .chunk B.chunk } ∧
      A.queryFactor = if y.1.pos.isSome then none else some { slope := .value { mantissa := 1, exponent := -1 }, step := B.chunk, offset := 1 } := by
    simp only [Joined.mixer, b, Int.block, g]; cases y.1.pos.isSome <;> exact ⟨rfl, rfl, rfl⟩
  have oct : (S.block (i + 1)).soft.octave = 2 ^ (y.1.softmax.curve.shift + 1) := b ▸ soft.2.2.2 cells
  refine ⟨attn_is (θ := .of false base) k m (p y m) b (by rw [e]; rfl) rfl (fun _ _ _ _ => turns_at e _) (by unfold Joined.mixer; split <;> exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩) (by simp only [Joined.mixer, b, Int.block]; split <;> rfl)
    (fun R u _ => by simp only [c1 R u, joined, A, Option.elim_some]) (fun t lt => ?_) (fun t => ?_) (fun t _ => ?_) (fun B' u _ _ => ?_), fun _ _ => ⟨joined_eq (far := !y.1.pos.isSome) ?_ (A.1 ▸ A.2.1) ?_ ?_, by unfold Joined.mixer; split <;> exact ⟨rfl, rfl⟩, fun _ => ?_⟩⟩
  · simp only [c4, joined, A, Joined.numbers, g.1]; split; exacts [rfl, congrArg (·, 11) (g.2 t lt).symm]
  · simp only [c3, joined, A]; cases y.1.pos.isSome <;> simp
  · simp only [hB, joined, A, Joined.numbers, g.1, J]; have := Nat.mod_lt t (show 0 < B.chunk by omega); have := Nat.mod_le t B.chunk
    split at r <;> rename_i z <;> replace r := of_decide_eq_true r
    · have w : B.rescaleFactors = [] := congrArg (·.1) r
      simp [Option.filter, w, z.1, z.2]; omega
    have : B.rescaleFactors ≠ [] := fun z => by simp [z] at r
    rw [Bool.eq_iff_iff]; simp [Option.filter, this]
  · cases hB.symm.trans u; simp only [joined, Joined.numbers, g.1, J, oct, true_and]; exact ⟨rfl, trivial⟩
  · simp only [Joined.numbers, Says.Ten.numbers, Says.Ten.layer, b]; exact soft.2.1
  · simp only [Joined.numbers, J, oct, Ten.Join.weight, decide_eq_true_eq]; refine fun z => ⟨?_, by positivity⟩
    split at r <;> replace r := of_decide_eq_true r; · exact absurd (congrArg (·.1) r) z
    rw [List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, r.1]; rfl
  · simp only [Joined.numbers, Says.Ten.numbers, Says.Ten.layer, b]; exact soft.2.2.1.symm ▸ (p y m).1.2.2.2
  · simp only [joined, Joined.numbers, g.1, J, oct, Ten.Join.weight]; refine ⟨by positivity, wide, fun j => ?_⟩
    rw [List.getD_eq_getElem?_getD]; cases u : B.rescaleFactors[j]?; exacts [le_rfl, (plus _ (List.mem_of_getElem? u)).le]
theorem Keygen.Keyed.reads (k : Keygen.Keyed x S) : Keygen.Seats x (readTen x w) w := by
  have D := k.sizes.1.1
  refine ⟨rfl, List.length_mapIdx .., fun i y m => ⟨_, _, _, _, List.getElem?_mapIdx.trans (by rw [m]; rfl), ?_⟩, fun v hv => ⟨fun c hc => if_pos ⟨?_, D ▸ hc⟩, fun _ _ => rfl⟩⟩
  · rw [← D]; refine ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun R r j _ => ⟨fun _ _ => rfl, ?_⟩⟩
    simp only [tenExperts, Option.mem_def.1 r]; exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have := k.dims; unfold Numbers.dims Dims.make at this; dsimp only at this; split_ifs at this; omega
theorem Keygen.Keyed.nearest (k : Keygen.Keyed x S) (r : x.rounded (x.settings S.dims)) : HasNearestAngles (readTen x w) := by
  intro layer m A W u θ a period e p hp t ht
  obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.1 m
  obtain rfl : A = x.layers[i].1 := by rcases u with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; rfl
  have m := List.getElem_mem lt; have R := (k.layer m).2.1.1 _ e; have c : period = _ := (chosen k m).1.1 _ e
  have b := List.all_eq_true.1 k.offered; simp only [Numbers.rules, List.forall_mem_append] at b
  have θ' := b.1.2 _ (by rw [R]; exact .head _); simp only [RoPE.theta, Option.any_some, decide_eq_true_eq] at θ'
  have rows : t < x.rows := by revert ht; rw [c, Numbers.rows]; cases x.chunked <;> simp [readTen, tenEnds]; omega
  have n := Numbers.nearest r rows hp; rw [turns_at (S := x.settings S.dims) rfl] at n
  have base : (x.base : ℝ) = θ.mantissa * 10 ^ θ.exponent := by rw [Numbers.base, R]; simp only [Option.elim, RoPE.base, RoPE.theta]; push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg θ'.2.1]
  have size : x.amplitude = a := by rw [Numbers.amplitude, R]; rfl
  rw [base, size] at n; exact n
end KL.Eval.Transformer
