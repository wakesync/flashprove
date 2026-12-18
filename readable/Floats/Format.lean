-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The format that the text states of weights in bf16 is that of the function. -/
import Floats.FormatParts
import KL.TurnPick
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Format
open Direct Direct.Once Finset Function KL KL.Spec KL.Nemotron Model
open KL.Bf16 hiding numbers
variable [Setting] [M : Bfloat] {Y : Bf16.Whole} {given : Atom.V → Prop} {L : Beside} {weight : String → Atom.V}
local notation "X" => framed Y
local notation "Z" => Bfloat.frame
local macro "nth " n:num : term => `(List.mem_of_getElem? (i := $n) rfl)
def cells : List Nm := let norm (i key) : List Nm := [⟨.cell, i, key ++ "/limbs0"⟩, ⟨.cell, i, key ++ "/limbs1"⟩]; let l := List.range (Z).layers
  l.flatMap (fun i => norm i "numbers1" ++ norm i "numbers2") ++ (norm 0 "last/numbers" ++
    ((l.removeAll (Z).far).flatMap (fun i => if (Z).lone then [] else [⟨.cell, i, "turn/hot"⟩]) ++ (⟨.cell, 0, "group/hot"⟩ ::
    l.flatMap (fun i => if (Z).bound then [] else [⟨.cell, i, "group/heard"⟩]) ++ [⟨.cell, 0, "width/live"⟩])))
omit [Setting] in
theorem cells_apart : cells.Nodup ∧ ∀ n ∈ cells, n.kind = .cell := by
  have one {l : List ℕ} {f : ℕ → List Nm} (n : l.Nodup) (h : ∀ i, (f i).Nodup ∧ ∀ x ∈ f i, x.layer = i) : (l.flatMap f).Nodup :=
    List.nodup_flatMap.2 ⟨fun i _ => (h i).1, n.imp fun ne x a b => ne (((h _).2 x a).symm.trans ((h _).2 x b))⟩
  unfold cells
  cases (Z).lone <;> cases (Z).bound <;> simp only [List.nodup_append, List.nodup_cons, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons] <;>
    simp [one List.nodup_range, one (List.nodup_range.filter _), List.removeAll]
def keys := ["gain1", "gain2", "q", "k", "v", "o", "router", "gate", "up", "down", "routed_gate", "routed_up", "routed_down"]
abbrev angled := each [(Z).turn, Bf16.pair, trig, half]
namespace Lies
variable (H : Lies Y given L weight) {i : ℕ} {W : Spec.World}
include H
theorem matrix (hi : i < (Z).layers) {key} (k : key ∈ keys) : Tells given L (state.V weight s!"layer{i}" key 0 (setOf 0 key) >>= fun _ => pure ())
    (fun _ => True) [] fun W => ∀ q ∈ words Z i, q.1 = key → Listed Y i q W := by
  obtain ⟨ixs, a, b, c⟩ : ∃ ixs, (key, ixs) ∈ words Z i ∧ (∀ q ∈ words Z i, q.1 = key → q = (key, ixs)) ∧
      (X).among i (key, ixs) = ⟨i, key, ixs, (setOf 0 key).1, (setOf 0 key).2.1, (setOf 0 key).2.2⟩ := by
    revert key; unfold words; cases (Z).bound <;> simp [keys, shapes, farShapes, H.facts, Whole.among, setOf]
  exact ((H.layer i hi _ a).state (H.valid _)).discard.congr fun W => by rw [← c]; exact ⟨fun h q m e => b q m e ▸ h, fun h => h _ a rfl⟩
theorem words_iff : (∀ q ∈ words Z i, Listed Y i q W) ↔ (∀ key ∈ keys, ∀ q ∈ words Z i, q.1 = key → Listed Y i q W) ∧
    (∀ key ∈ ["numbers1", "numbers2", "dense"], Listed Y i (key, each [Bf16.number, Bf16.piece]) W) ∧ Listed Y i ("turn_q", angled) W ∧ Listed Y i ("turn_k", angled) W ∧
    Listed Y i ("sources", each [(Z).head, (Z).source]) W ∧ ((Z).bound → ∀ q ∈ farShapes Z, Listed Y i q W) := by
  refine ⟨fun h => ⟨fun _ _ q m _ => h q m, ?_⟩, fun ⟨h, g⟩ q m => if c : q.1 ∈ keys then h _ c q m rfl else ?_⟩ <;> [revert h; (clear h; revert q g)] <;>
    unfold words <;> cases (Z).bound <;> simp +contextual [keys, shapes, farShapes, H.facts]
theorem once_iff : (X).once.Hold W ↔ (X).vocabularyOnce.Hold W ∧ (∀ i < (Z).layers, ((X).normOnce i "numbers1").Hold W ∧ ((X).normOnce i "numbers2").Hold W ∧
    Zero (.«sum» (Z).source (Whole.counted i "sources" (each [(Z).head, (Z).source]) 0) - .num (1 : ℕ)) W ∧ ((Z).bound → ∀ x ∈ (X).hearing i ++ (X).pins i, Zero x W) ∧
    (i ∉ (Z).far → ((Z).turnRules i).Hold W)) ∧ ((X).normOnce 0 "last/numbers").Hold W ∧ (Z).routerRules.Hold W ∧ (Z).groupRules.Hold W ∧
    ((Z).widthRules (X).ends.word).Hold W := by
  have f := H.facts
  have pins := (Frame.unpinned («Z» := Z) (by simp [Frame.pinned, f]) (X).ends.word (X).ends.lines 0).2.1
  have none : Rules.Hold {} W := fun _ _ => ⟨nofun, nofun, nofun⟩
  have fixed i : (if (X).fixed i then (Z).turnRules i else {}).Hold W ↔ (i ∉ (Z).far → ((Z).turnRules i).Hold W) := by
    by_cases c : i ∈ (Z).far <;> obtain b | b := f.2.2.2.1 <;> simp_all [Whole.fixed, Frame.isFar]
  simp only [Whole.once, Whole.layerOnce, Whole.strictOnce, hold_all, hold_iff, List.forall_mem_append (α := Rules), List.forall_mem_map, List.forall_mem_cons, pins, fixed,
    List.mem_range, List.not_mem_nil, false_imp_iff, implies_true, and_true, and_assoc, List.mem_ite_nil_right, and_imp, forall_comm (α := Spec.Ex) (β := _ = true)]; rfl
end Lies
theorem tells_floats (H : (∀ x ∈ Bfloat.oracles, x.2.length < 2 ^ 32) → Bfloat.supported → Lies Y given L weight) :
    Tells given L (floats.V weight) (fun _ => Bfloat.supported) cells fun W => (∀ q ∈ (X).sets, q.Holds W.weights) ∧ (X).once.Hold W := by
  unfold floats.V
  refine .made .require fun _ r => ?_
  obtain ⟨ok, few⟩ := of_decide_eq_true r; replace H := H few ok; have U := H.valid false; have f := H.facts.1.1; have far := H.facts.2.2.2.1
  have lt {i} (m : i ∈ List.range layers) : i < (Z).layers := List.mem_range.1 m
  have same key : key ∈ (if (Z).bound then "o" :: keys.erase "o" else keys) ↔ key ∈ keys := by
    split; exacts [(List.perm_cons_erase (nth 5)).mem_iff.symm, .rfl]
  have two {i : ℕ} {l ts} (t : List.Forall₂ (fun key a => Sees L (dict X false) a (Frame.normTotals (i, key))) l ts) :
    List.Forall₂ (fun q a => Sees L (dict X false) a (Frame.normTotals q)) (l.map (i, ·)) ts := List.forall₂_map_left_iff.2 t
  clear r few; rw [show Bfloat.matrices.map (·.1.name) = keys from rfl]; dsimp only
  refine Tells.mono (.bind (.forIn fun i m => .bind (.forIn fun key k => .bind (H.matrix (lt m) ((same key).1 k)) fun _ _ => .pure rfl) fun _ _ => .pure rfl)
    fun _ _ => .bind H.vocabulary fun _ v => .when (fun b => (Tells.forM fun i m => H.farWords (lt m) b).congr (fun _ => .rfl)) <|
    .bind (.flatMapM (f := fun i => ["numbers1", "numbers2"].map (i, ·)) fun i m =>
      .bind (.mapM fun key k => H.norm (i := i) (key := key) ?_ (List.mem_append_left [_] k)) fun _ t =>
      .when (R := Listed Y i ("turn_q", angled)) (fun b => (H.state (lt m) (nth 8) (u := 52) rfl ?_).discard) <|
      .when (R := Listed Y i ("turn_k", angled)) (fun b => (H.state (lt m) (nth 9) (u := 52)).discard) <|
      .bind (H.state (lt m) (nth 10) (u := 0)) fun _ x => .bind (.rule U ((x.summed U (nth 3)).sub .nat)) fun _ _ => .pure (two t)) fun _ t =>
    H.lastWords.bind fun _ x => H.onMenu.bind fun _ _ => H.routers.bind fun _ _ => H.groups.bind fun _ _ => H.narrow (List.rel_append t (.cons x .nil)) v)
    (fun _ _ => ok) (by simp [cells, layers, List.flatMap_eq_nil_iff.2]) fun W => ?_
  · rcases k with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; exacts [H.layer i (lt m) _ (nth 6), H.layer i (lt m) _ (nth 7)]
  · simp [setOf, Whole.among, Whole.turnSet, Whole.fixed, f, show (Z).bound = false by simpa using b]
  simp only [same, Whole.sets, H.once_iff, List.forall_mem_append (α := Among), List.forall_mem_append (l₁ := lastShapes _), List.forall_mem_flatMap, List.forall_mem_map,
    ← Listed.eq_1, H.words_iff, List.forall_mem_cons (α := String), List.mem_range, layers, List.removeAll, List.mem_filter, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  have k : (∀ i < (Z).layers, Listed Y i ("turn_k", angled) W) ↔ (∀ i < _, i ∈ (Z).far → _) ∧ ∀ i < _, i ∉ (Z).far → _ :=
    ⟨fun h => ⟨fun i a _ => h i a, fun i a _ => h i a⟩, fun h i a => (em _).elim (h.1 i a) (h.2 i a)⟩
  cases b : (Z).bound
  · simp [far.resolve_left (by simp [b]), forall_and, -List.mem_append, -Prod.forall]; exact iff_of_eq (by ac_rfl)
  simp [k, forall_and, -List.mem_append, -Prod.forall]; exact iff_of_eq (by ac_rfl)
omit [Setting] in
theorem based_once (h : Suits X) {T : Tensors} (small : ∀ i key l, 2 * |T i key l| < Spec.prime) :
    (∀ q ∈ (X).onceData, q.1.kind = .data) ∧ ∃ V, Based (X).onceData V ∧ V.weights = T := by
  have ok := of_decide_eq_true h.ok
  have n : (X).ends.lines = 2 ^ 18 ∧ (Z).width ≤ 2 ^ 13 := by rw [h.lines]; omega
  have turn : ∀ q ∈ (Z).turnNames, q.1.kind = .data ∧ q.1.key ∉ ["ends/odd", "width/odd", "group/live", "group/reads"] := by
    unfold Frame.turnNames; split_ifs <;> simp +contextual [or_imp, forall_and, -Prod.forall]
  let V : Spec.World := fun n l => if n.kind = .weight then T n.layer n.key l else if n.key = "ends/odd" then 2 * (2 ^ 18 - min (l.headD 0) (2 ^ 18)) - 1
    else if n.key = "width/odd" then 2 * min (l.headD 0) (2 ^ 13) + 1 else if n.key = "group/live" then if l.getD 0 0 < min (Z).heads (Z).sources then 1 else 0
    else if n.key = "group/reads" then if (Z).reads (l.getD 0 0 + 1) (l.getD 1 0) (l.getD 2 0) then 1 else 0 else (Z).turnAt (Z).rows (.mk fun _ => (Z).made) n l
  refine (fun a : ∀ q ∈ _, _ ∧ _ => ⟨(a · · |>.1), V, ⟨fun n l => ?_, (a · · |>.2)⟩, rfl⟩) ?_; swap
  · have := Frame.turnAt_le («Z» := Z) (Z).rows (.mk fun _ => (Z).made) n l
    simp only [V]; split_ifs; · exact small ..
    all_goals rw [prime_val, Int.abs_eq_natAbs] at *; omega
  simp only [Whole.onceData, (Frame.unpinned («Z» := Z) (by simp_all [Frame.pinned]) half _ 0).1, Frame.turnData, Frame.turnDataBy, Frame.groupData, Frame.widthData,
    Frame.groups, Frame.narrow, ok.2.1, if_true, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, n.1]
  refine ⟨⟨trivial, ?_⟩, fun q m => ⟨(turn q m).1, fun _ _ => by have := turn q m; simp_all [V]⟩, by simp [V], ⟨⟨trivial, ?_⟩, nofun⟩, nofun⟩ <;>
    rintro _ (_ | ⟨m, -⟩) <;> simp [V] <;> omega
end Readable.Format
