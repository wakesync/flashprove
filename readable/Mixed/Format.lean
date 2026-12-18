-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The format that the text states of layers with several kinds is that of the function, but for the vacancies. -/
import Mixed.FormatParts
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Format
open Direct Direct.Once Finset Function KL KL.Spec KL.Nemotron Model
open KL.Bf16 hiding numbers
open KL.Bf16.Mix
variable [Setting] [M : Mixed] {Y : Bf16.Whole} {given : Atom.V → Prop} {L : Beside} {weight : String → Atom.V} {a : Tensor.V}
local notation "X" => framed Y
local notation "Z" => Bfloat.frame
local notation "S" => Mixed.sizes
local notation "D" => dict X false
local notation "cnt" => Bf16.Whole.counted
local macro "nth " n:num : term => `(List.mem_of_getElem? (i := $n) rfl)
theorem MixLies.narrow (H : MixLies Y given L weight) {totals} (t : List.Forall₂ (fun q a => Sees L D a (Frame.normTotals q)) (Z).norms totals)
    (h : Sees L (dict X true) a (cnt 0 "embedding/lines" (each [(X).ends.word, (Z).d]) 133)) :
    Tells given L (narrow.V weight totals a ["o", "down", "routed_down", "scan_out", "latent_out", "shared_down"]) (fun _ => True)
      [⟨.cell, 0, "width/live"⟩] fun W => ((Z).widthRules (X).ends.word).Hold W ∧ ∀ i < (Z).layers, ∀ x ∈ ((S).plan Z).narrowed i, Zero x W := by
  have U := H.valid false; have f := H.facts; have v : volume channels = _ - 1 + 1 := U.size _ (nth 4)
  rw [Frame.norms_eq] at t; obtain _ | @⟨_, first, _, rest, x, t⟩ := t
  have all W : (∀ y ∈ rest.zip (Z).norms.tail, Zero (Frame.normTotals y.2 - Frame.normTotals (0, (Z).firstNorm)) W) ↔
      ∀ q ∈ (Z).norms.tail, Zero (Frame.normTotals q - Frame.normTotals (0, (Z).firstNorm)) W := by
    nth_rw 2 [← List.map_snd_zip t.length_eq.le]; rw [List.forall_mem_map]
  let adding i := (Z).adding i ++ ((S).plan Z).parts.flatMap (·.adding)
  unfold Format.narrow.V; dsimp only [List.head!, List.tail]
  rw [← List.map_fst_zip t.length_eq.ge]; simp only [List.forIn_map]
  refine Tells.congr (Tells.bits (A := channels) U [((Z).d, channels)] (List.singleton_sublist.2 (nth 4)) (List.append_nil _) (f.2.1.1 ▸ by omega) 0 "width/live" fun live L' s y =>
    have H := H.mono s; have z := y (mixDict false) (List.singleton_sublist.2 (nth 0)).subset
    have y own := y (dict X own) (List.singleton_sublist.2 (nth 4)).subset; have x := x.mono s
    have one {i key ixs own} (m : i ∈ List.range layers) (k : (key, ixs) ∈ words Z i) o e := (H.count (n := 0) (set := setOf 0 key) (List.mem_range.1 m) k (u := 133) o e).bind
      fun _ w => (Tells.rule (H.valid own) (((Sees.nat (n := 1)).sub (y own)).mul w)).bind fun _ _ => .pure (Q := Eq (ForInStep.yield PUnit.unit)) rfl
    have two {i key ixs} (m : i ∈ List.range layers) (k : (key, ixs) ∈ further) (o : held key = false) :=
      ((o ▸ H.more i (List.mem_range.1 m) _ k : Weighs _ _ (mixDict false) _ _ _ _).counted (group := s!"layer{i}") (name := key) (layer := 0) (set := setOf 0 key)).bind
      fun _ w => (Tells.rule (mix_valid H.mixed false) (((Sees.nat (n := 1)).sub z).mul w.1)).bind fun _ _ => .pure (Q := Eq (ForInStep.yield PUnit.unit)) rfl
    (Tells.leading U (y _) (nth 4) (key := "width/odd") fun θ W l j m => ?_).bind fun _ _ =>
    (Tells.rule U ((x.first U (h := .«sum» Bf16.piece (cnt 0 (Z).firstNorm [.num 0, .on [Bf16.piece]] 64)) (nth 11) ?_).sub (.mul .two ((y _).summed U (nth 4))))).bind fun _ _ =>
    (Tells.forIn fun q m => (Tells.rule U ((Sees.mono (List.forall₂_zip t.flip m) s).sub x)).bind fun _ _ => .pure rfl).bind fun _ _ =>
    (Tells.forIn fun i m => (Tells.forIn (N := fun _ => []) (R := fun key W => ∀ q ∈ adding i, q.1 = key → Zero ((1 - (Z).live) * cnt i q.1 q.2 133) W) ?_).bind
      fun _ _ => .pure rfl).bind fun _ _ => Tells.rule (H.valid true) (((Sees.nat (n := 1)).sub (y _)).mul (h.mono s))) fun W => ?_
  · change _ ≤ _ - 1 at m
    rw [H.datum (q := (_, _, fun l => 2 * l.headD 0 + 1)) l (by simp [Whole.onceData, Frame.widthData, Frame.narrow, f]) (.cons m .nil), List.getD_eq_getElem _ _ (by simp; omega)]; simp; omega
  · simp [Frame.normTotals, Whole.counted]
  · simp only [List.forall_mem_cons, adding, Frame.adding, f, if_true, Sizes.plan, Scan.part, Experts.part, List.cons_append, List.nil_append]
    exact ⟨(one m (nth 5) rfl (by simp [setOf])).congr (by simp; exact fun _ => .rfl), (one m (H.expert (nth 3)) rfl (by simp [setOf])).congr (by simp; exact fun _ => .rfl),
      (one m (H.expert (nth 6)) rfl (by simp [setOf])).congr (by simp; exact fun _ => .rfl), (two m (nth 5) rfl).congr (by simp [setOf]; exact fun _ => .rfl),
      (two m (nth 21) rfl).congr (by simp [setOf]; exact fun _ => .rfl), (two m (nth 19) rfl).congr (by simp [setOf]; exact fun _ => .rfl), nofun⟩
  · simp only [Frame.widthRules, Plan.narrowed, Frame.narrow, f, if_true, hold_iff, and_true, all, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
      List.forall_mem_flatMap, adding, Frame.adding, Sizes.plan, Scan.part, Experts.part]
    simp [Tells.Bits, Frame.live, each, layers, forall_and]; tauto
def scanCells := ["scan_rate/limbs0", "scan_rate/limbs1", "scan_numbers/limbs0", "scan_numbers/limbs1", "scan_numbers/limbs2"]
def mixCells : List Nm := (List.range (Z).layers).flatMap (fun i => scanCells.map (⟨.cell, i, ·⟩)) ++ cells
omit [Setting] in
theorem mixCells_apart : mixCells.Nodup ∧ ∀ n ∈ mixCells, n.kind = .cell := by
  refine ⟨List.nodup_append.2 ⟨List.nodup_flatMap.2 ⟨by simp [scanCells], List.nodup_range.imp fun ne x a b => ?_⟩, cells_apart.1, ?_⟩,
    List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ => rfl, cells_apart.2⟩⟩
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 a; obtain ⟨_, -, e⟩ := List.mem_map.1 b; exact ne (congrArg Nm.layer e).symm
  have : ∀ n ∈ cells, n.key ∉ scanCells := by
    unfold cells; cases (Z).lone <;> cases (Z).bound <;> simp only [List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons] <;> simp [scanCells]
  exact List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ k _ m e => this _ m (e ▸ k)
def mixKeys := ["gain1", "gain2", "q", "k", "v", "o", "router", "scan_x", "scan_bc", "scan_z", "scan_step", "scan_out", "scan_gain", "scan_x_taps",
  "scan_x_bias", "scan_bc_taps", "scan_bc_bias", "sorter", "latent_in", "latent_gain", "shared_gain", "gate", "up", "down", "routed_gate",
  "routed_up", "routed_down", "shared_up", "picked_up", "shared_down", "picked_down", "latent_out"]
theorem MixLies.plain (H : MixLies Y given L weight) {i} (hi : i < (Z).layers) {key} (k : key ∈ mixKeys.diff keys ++ ["scan_bias", "scan_skip", "bonus"]) :
    Tells given L (state.V weight s!"layer{i}" key 0 (setOf 0 key) >>= fun _ => pure ()) (fun _ => True) [] (Kept i key) := by
  obtain ⟨m, e⟩ := (show ∀ key ∈ mixKeys.diff keys ++ ["scan_bias", "scan_skip", "bonus"], key ∈ furtherKeys ∧ key ∉ ["far", "sources", "heard", "dense", "unused",
    "turn_q", "turn_k", "heat", "scan_rate", "scan_numbers", "awake", "live", "scale", "lift"] by decide) key k
  obtain ⟨q, u, rfl⟩ := List.mem_map.1 (show key ∈ further.map (·.1) from m)
  exact (H.state hi _ u rfl ⟨by simp only [List.mem_cons, not_or] at e; simp [setOf, spanOf, Experts.span, e], rfl⟩).discard
theorem tells_mixed (H : (∀ x ∈ Mixed.oracles, x.2.length < 2 ^ 32) → Mixed.supported → MixLies Y given L weight) :
    Tells given L (mixed.V weight) (fun _ => Mixed.supported ∧ ∀ x ∈ Mixed.oracles, x.2.length < 2 ^ 32) mixCells fun W => ((∀ q ∈ (X).sets ++ ((S).plan Z).core.sets, q.Holds W.weights) ∧
      (Rules.all [(X).once, ((S).plan Z).core.once]).Hold W) ∧ (Mix.bitsOf (Sizes.bits Z)).Holds W.weights := by
  unfold mixed.V
  refine .made .require fun _ r => ?_
  obtain ⟨ok, few⟩ := of_decide_eq_true r; replace H := H few ok; have U := H.valid false; have f := H.facts.1.1
  have b := (sizes ok).1.2.1; have far := H.facts.2.2.2.1.resolve_left (by simp [b])
  have lt {i} (m : i ∈ List.range layers) : i < (Z).layers := List.mem_range.1 m
  have two {i : ℕ} {l ts} (t : List.Forall₂ (fun key a => Sees L (dict X false) a (Frame.normTotals (i, key))) l ts) :
    List.Forall₂ (fun q a => Sees L (dict X false) a (Frame.normTotals q)) (l.map (i, ·)) ts := List.forall₂_map_left_iff.2 t
  let R i key W := if key ∈ keys then ∀ q ∈ words Z i, q.1 = key → Listed Y i q W else Kept i key W
  have all i W : (∀ x ∈ Mixed.matrices, R i x.1.name W) ↔ (∀ key ∈ keys, ∀ q ∈ words Z i, q.1 = key → Listed Y i q W) ∧ ∀ key ∈ mixKeys.diff keys, Kept i key W := by
    rw [← List.forall_mem_map (P := (R i · W)), show Mixed.matrices.map (·.1.name) = mixKeys from rfl]
    obtain ⟨p, q, r⟩ : keys ⊆ mixKeys ∧ (∀ k ∈ mixKeys.diff keys, k ∈ mixKeys ∧ k ∉ keys) ∧ ∀ k ∈ mixKeys, k ∉ keys → k ∈ mixKeys.diff keys := by decide
    exact ⟨fun h => ⟨fun k m => (if_pos m).mp (h k (p m)), fun k m => (if_neg (q k m).2).mp (h k (q k m).1)⟩, fun h k m =>
      if c : k ∈ keys then (if_pos c).mpr (h.1 k c) else (if_neg c).mpr (h.2 k (r k m c))⟩
  have groups := H.groups; simp only [b, Bool.false_eq_true, if_false] at groups
  have matrix {i} (m : i ∈ List.range layers) {x} (k : x ∈ Mixed.matrices) :
      Tells given L (state.V weight s!"layer{i}" x.1.name 0 (setOf 0 x.1.name) >>= fun _ => pure ()) (fun _ => True) [] (R i x.1.name) := by
    by_cases c : x.1.name ∈ keys
    · exact (H.matrix (lt m) c).congr fun _ => (if_pos c).symm.to_iff
    exact (H.plain (lt m) (List.mem_append_left _ ((show ∀ k ∈ mixKeys, k ∉ keys → k ∈ mixKeys.diff keys by decide) _ (List.mem_map_of_mem (f := (·.1.name)) k) c))).congr
      fun _ => (if_neg c).symm.to_iff
  have turn {i} (m : i ∈ List.range layers) {key} (k : key ∈ ["turn_q", "turn_k"]) :
      Tells given L (state.V weight s!"layer{i}" key 0 (setOf 0 key) >>= fun _ => pure ()) (fun _ => True) [] (Listed Y i (key, angled)) := by
    rcases k with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
    · exact (H.toLies.state (lt m) (nth 8) (u := 52) rfl (by simp [setOf, Whole.among, Whole.turnSet, Whole.fixed, f, b])).discard
    · exact (H.toLies.state (lt m) (nth 9) (u := 52) rfl (by simp [setOf, Whole.among, Whole.turnSet, Whole.fixed, f, b, far])).discard
  clear r; dsimp only
  refine Tells.mono (.bind (.forIn fun i m => .bind (.forIn fun x k => .bind (matrix m k) fun _ _ => .pure rfl) fun _ _ => .pure rfl)
    fun _ _ => .bind H.vocabulary fun _ v => .bind (.forIn fun i m => .bind (H.furtherWords (lt m)) fun _ _ => .pure rfl) fun _ _ =>
    .bind (.flatMapM (f := fun i => ["numbers1", "numbers2"].map (i, ·)) fun i m =>
      .bind (.mapM fun key k => H.toLies.norm (i := i) (key := key) ?_ (List.mem_append_left [_] k)) fun _ t =>
      .bind (.forIn fun key k => .bind (turn m k) fun _ _ => .pure rfl) fun _ _ =>
      .bind (H.toLies.state (lt m) (nth 10) (u := 0)) fun _ x => .bind (.rule U ((x.summed U (nth 3)).sub .nat)) fun _ _ =>
      .bind (H.state (lt m) 0 (nth 0) (own := false)).discard fun _ _ =>
      .bind (.forIn fun key k => .bind (H.plain (lt m) (List.mem_append_right _ k)) fun _ _ => .pure rfl) fun _ _ => .pure (two t)) fun _ t =>
    H.lastWords.bind fun _ x => (Weighs.state (group := "all") (name := "tenants") H.bits (mix_valid ok _)).discard.bind fun _ _ =>
    H.onMenu.bind fun _ _ => H.routers.bind fun _ _ => groups.bind fun _ _ => H.narrow (List.rel_append t (.cons x .nil)) v)
    (fun _ _ => ⟨ok, few⟩) (by simp [mixCells, scanCells, cells, layers, b, List.flatMap_eq_nil_iff.2]) fun W => ?_
  · rcases k with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; exacts [H.layer i (lt m) _ (nth 6), H.layer i (lt m) _ (nth 7)]
  have keys i : (∀ key ∈ furtherKeys, Kept i key W) ↔ (∀ key ∈ mixKeys.diff keys, Kept i key W) ∧ (∀ key ∈ ["scan_rate", "scan_numbers", "live", "scale", "lift"], Kept i key W) ∧
      Kept i "awake" W ∧ ∀ key ∈ ["scan_bias", "scan_skip", "bonus"], Kept i key W := by
    rw [← List.forall_mem_cons (p := (Kept i · W)), ← List.forall_mem_append, ← List.forall_mem_append]
    exact forall_congr' fun _ => imp_congr_left (List.Perm.mem_iff (by decide))
  simp only [and_true, all, hold_all, List.forall_mem_cons (α := Rules), Plan.core, List.forall_mem_flatMap (f := fun _ => _ :: _), kept_iff, keys,
    Whole.sets, H.once_iff, List.forall_mem_append (α := Among), List.forall_mem_append (l₁ := lastShapes _), List.forall_mem_flatMap, List.forall_mem_map,
    ← Listed.eq_1, H.words_iff, List.forall_mem_cons (α := String) (l := [_]), List.mem_range, layers, List.removeAll, List.mem_filter, List.not_mem_nil, false_imp_iff, implies_true]
  simp only [show ((S).plan Z).parts = [(S).scan.part Z, (S).experts.part Z] from rfl, show ((S).plan Z).1 = Z from rfl, Scan.part, Experts.part, hold_iff, Mix.bitsOf,
    List.forall_mem_cons (p := fun j : Mix.Part => (j.once _).Hold W), List.forall_mem_cons (a := "numbers1"), List.forall_mem_cons (a := "numbers2"), List.forall_mem_singleton,
    b, far, List.elem_nil, Bool.not_false, Bool.false_eq_true, false_imp_iff, List.not_mem_nil, not_false_eq_true, true_imp_iff, implies_true, and_true, forall_and]
  exact iff_of_eq (by ac_rfl)
end Readable.Format
