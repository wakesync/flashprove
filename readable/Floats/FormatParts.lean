-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The parts of the format of weights in bf16. -/
import Floats.FormatWords
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Format
open Direct Direct.Once Finset Function KL KL.Spec KL.Nemotron Model
open KL.Bf16 hiding numbers
open KL.Ends.Model (is)
variable [Setting] [M : Bfloat] (Y : Bf16.Whole) (given : Atom.V → Prop) (L : Beside) (weight : String → Atom.V)
local notation "X" => framed Y
local notation "Z" => Bfloat.frame
local notation "D" => dict X false
local notation "cnt" => Bf16.Whole.counted
/-- The worlds have the public tensors, and the weights that the text names. -/
structure Lies : Prop extends Suits X where
  based : ∀ θ W, L θ W → Based (X).onceData W
  layer : ∀ i < (Z).layers, ∀ q ∈ words Z i, Weighs given L (dict X (owned q.1)) (weight s!"layer{i}/{q.1}") i q.1 q.2
  last : ∀ q ∈ lastShapes Z ++ (X).endShapes, Weighs given L (dict X (owned q.1)) (weight q.1) 0 q.1 q.2
variable {Y given L weight} {L' : Beside} {i n : ℕ} {key : String} {ixs : List Spec.Ix} {a : Tensor.V} {g : Spec.Ex} {W : Spec.World}
omit [Setting] M in
theorem hold_all {l} : (Rules.all l).Hold W ↔ ∀ R ∈ l, R.Hold W := ⟨fun h _ => h.of_all, .all⟩
omit M in
theorem hold_iff {z w} : Rules.Hold ⟨z, [], w⟩ W ↔ (∀ a ∈ z, Zero a W) ∧
    ∀ q ∈ w, ∀ e, Ok e → q.2.2.1 ≤ W q.1 (vals e q.2.1) ∧ W q.1 (vals e q.2.1) ≤ q.2.2.2 :=
  ⟨fun h => ⟨fun a m e o => (h e o).zero a m, fun a m e o => (h e o).within a m⟩, fun h e o => ⟨fun a m => h.1 a m e o, nofun, fun a m => h.2 a m e o⟩⟩
omit M in
theorem makes_marked {E A p} (b : Bare A) (s : ∀ θ W, L θ W → ∀ η e, Match E η e → (if p (index A η) then 1 else 0) = g.val W e) :
    Makes (marking.V A p) fun y => Sees L E y g := (makes_marks b).mono fun _ k => .of k.2 fun θ W l η e m => by simp [← s θ W l η e m]
local macro "nth " n:num : term => `(List.mem_of_getElem? (i := $n) rfl)
def Listed (Y : Bf16.Whole) (i : ℕ) (q : String × List Spec.Ix) (W : Spec.World) : Prop := ((framed Y).among i q).Holds W.weights
namespace Lies
variable (H : Lies Y given L weight)
include H
theorem mono (s : ∀ θ W, L' θ W → L θ W) : Lies Y given L' weight :=
  ⟨H.1, fun θ W l => H.based θ W (s θ W l), fun i a q m => (H.layer i a q m).mono s, fun q m => (H.last q m).mono s⟩
theorem facts : ((Z).fixes ≠ [] ∧ (Z).strict = (true, true, true) ∧ (Z).pins = [] ∧ ∀ i, (Z).hidden i = 0) ∧ (M.cards = 8 ∧ 128 ∣ (Z).width ∧ 8 ∣ (Z).heads * (Z).sources) ∧
    (0 < (Z).width ∧ (Z).width ≤ 2 ^ 13 ∧ 0 < (Z).heads ∧ 0 < (Z).sources ∧ 0 < (Z).rows.length) ∧ ((Z).bound ∨ (Z).far = []) ∧ (X).ends.lines = 2 ^ 18 := by
  have := of_decide_eq_true H.ok
  simp only [List.append_eq_nil_iff, List.mem_cons, not_or, ← ne_eq, Nat.ne_zero_iff_zero_lt, ne_comm (a := 0)] at this
  simp [this, Frame.hidden, H.lines]; omega
theorem expert {q} (m : q ∈ expertShapes Z) : q ∈ words Z i := List.mem_append_left _ (List.mem_append_right _ (by rwa [if_pos (H.facts.1.2.2.2 i)]))
theorem bare {v A} (m : (v, A) ∈ D) : Bare A := (proper (H.valid _) m).2.1
theorem datum {θ q l} (k : L θ W) (m : q ∈ (X).onceData) (le : List.Forall₂ (· ≤ ·) l q.2.1) : W q.1 l = q.2.2 l := (H.based θ W k).data q m l le
section
variable (hi : i < (Z).layers)
include hi
theorem count (m : (key, ixs) ∈ words Z i) {own u set} (o : owned key = own := by rfl) (e : set.2.2 = u := by simp [setOf, *]) :
    Tells given L (counted.V weight s!"layer{i}" key n set) (Sees L (dict X own) · (cnt i key ixs u)) [] fun _ => True :=
  o ▸ e ▸ (H.layer i hi _ m).counted.mono (fun _ => And.left) rfl fun _ => .rfl
theorem state (m : (key, ixs) ∈ words Z i) {u set} (o : owned key = false := by rfl)
    (e : (X).among i (key, ixs) = ⟨i, key, ixs, set.1, set.2.1, set.2.2⟩ ∧ set.2.2 = u := by simp [setOf, Whole.among, Whole.turnSet, Whole.fixed, Frame.isFar, *]) :
    Tells given L (state.V weight s!"layer{i}" key n set) (Sees L D · (cnt i key ixs u)) [] (Listed Y i (key, ixs)) :=
  o ▸ e.2 ▸ ((H.layer i hi _ m).state (H.valid _)).mono (fun _ => And.left) rfl fun _ => by rw [Listed, e.1]
theorem hears (h : Sees L D a g) : Tells given L (hears.V weight s!"layer{i}" a) (fun _ => True) [] fun W =>
    Zero (g * (1 - cnt i "sources" (each [(Z).head, (Z).source]) 0)) W ∧ Zero ((1 - .«sum» (Z).source g) * cnt i "o" (.on [(Z).d] :: channel (Z).head) 133) W :=
  have U := H.valid false
  ((H.count hi (nth 10) (u := 0)).bind fun _ x => (Tells.rule U (h.mul (.sub .nat x))).bind fun _ _ => (H.count hi (nth 5) (u := 133)).bind fun _ y =>
    Tells.rule U (.mul (.sub .nat (h.summed U (nth 3))) y)).congr fun _ => by rw [true_and, true_and]; rfl
theorem farWords (b : (Z).bound) : let all := each [(Z).turn, Bf16.pair, trig, half]
    Tells given L (farWords.V weight i) (fun _ => True) [] fun W => (Listed Y i ("turn_q", all) W ∧ (i ∈ (Z).far → Listed Y i ("turn_k", all) W) ∧
      ∀ q ∈ farShapes Z, Listed Y i q W) ∧ ∀ x ∈ (X).hearing i ++ (X).pins i, Zero x W := by
  have U := H.valid false; have f := H.facts.1.1
  have far q (m : q ∈ farShapes Z) : q ∈ words Z i := List.mem_append_right _ (by rwa [if_pos b])
  have last {x y} (s : Sees L D x y) := (H.state (n := i) hi (far _ (.tail _ (.head _))) (set := setOf i "far") (u := 0)).bind fun _ u => (Tells.rule U (u.sub s)).bind fun _ _ =>
    (H.state (n := i) hi (far _ (.tail _ (.tail _ (.head _)))) (set := setOf i "heard") (u := 0)).bind fun _ => H.hears hi
  unfold Format.farWords.V; by_cases c : i ∈ (Z).far <;> simp only [c, if_true, if_false, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true]
  · refine Tells.congr ((H.state hi (u := 117) (nth 8)).bind fun _ q => Tells.made (makes_seen (g := .num (66856 * 2 ^ 101) * is trig 0) (H.bare (nth 9)) ?_) fun _ x =>
      (Tells.rule U ((q.summed U (nth 10)).sub x)).bind fun _ _ => (H.state hi (u := 133) (nth 9)).bind fun _ k =>
      Tells.made (makes_seen (g := .num (2 ^ 133) * (is trig 0 * is half 0)) (List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, (H.bare (nth 10))⟩) ?_) fun _ x =>
      (Tells.rule U (k.sub (x.congr (h := .num (2 ^ 133 % Spec.prime) * (is trig 0 * is half 0)) ?_))).bind fun _ _ => (H.state hi (u := 16) (far _ (.head _))).bind fun _ w =>
      Tells.made (makes_marked (g := .upTo 17 (is warmth)) (H.bare (nth 13)) ?_) fun _ x => Tells.made (makes_seen (g := .upTo 17 fun k => is warmth k * .num ((Z).heat k)) (H.bare (nth 13)) ?_) fun _ y =>
      (Tells.rule U ((x.mul (w.summed U (nth 14))).sub y)).bind fun _ _ => last .nat) fun W => ?_
    · intro _ _ _ η e m lt _; rw [← m.get (nth 9)] at *; change _ < 2 at lt; simp; interval_cases e trig <;> simp
    · intro _ _ _ η e m _ _
      have a := m.get (nth 9); have b := m.get (nth 10); have := m.ok trig; have := m.ok half
      rw [index, ← b, ← index_one (η := η), ← a]; simp [Bfloat.half, axis] at *; interval_cases e trig <;> interval_cases e half <;> simp
    · intro _ _ _ _ _; rw [Ex.val_mul, Ex.val_mul (.num _), Int.cast_mul, Int.cast_mul _ (Ex.val ..)]; congr 1; exact (Once.cast_eq.2 Int.dvd_emod_sub_self).symm
    · intro _ _ _ η e m; simp [← m.get (nth 13), Nat.lt_succ_iff, -index_one]
    · intro _ _ _ η e m lt _; rw [← m.get (nth 13)] at *; change _ < 256 at lt; simp [lt, Nat.lt_succ_iff]
    · simp only [farShapes, Whole.hearing, Whole.pins, c, if_true, List.forall_mem_append, List.forall_mem_cons]
      exact ⟨fun ⟨a, b, c, d, e, f, g, h, i, j, k⟩ => ⟨⟨a, fun _ => c, e, g, i, nofun⟩, ⟨j, k, nofun⟩, h, f, b, d, nofun⟩,
        fun ⟨⟨a, c, e, g, i, _⟩, ⟨j, k, _⟩, h, f, b, d, _⟩ => ⟨a, b, c trivial, d, e, f, g, h, i, j, k⟩⟩
  · refine Tells.congr ((H.state hi (u := 52) (nth 8)).bind fun _ q => (H.state hi (u := 16) (far _ (.head _))).bind fun _ w =>
      (Tells.rule U ((w.summed U (nth 14)).sub .two)).bind fun _ _ => last .nat) fun W => ?_
    simp only [farShapes, Whole.hearing, Whole.pins, c, if_false, List.forall_mem_append, List.forall_mem_cons, show ∀ x, Zero (x - .num (0 : ℕ)) W ↔ Zero x W by simp [Zero]]; tauto
end
theorem norm {group name : String} (h : Weighs given L D (weight s!"{group}/{name}") i key (each [Bf16.number, Bf16.piece])) (k : key ∈ ["numbers1", "numbers2", "last/numbers"]) :
    Tells given L (normWords.V weight group name (Z).width) (Sees L D · (Frame.normTotals (i, key))) [⟨.cell, i, key ++ "/limbs0"⟩, ⟨.cell, i, key ++ "/limbs1"⟩]
      fun W => Listed Y i (key, each [Bf16.number, Bf16.piece]) W ∧ ((X).normOnce i key).Hold W := by
  have U := H.valid false; have w := H.facts.2.2.1
  refine Tells.congr ((h.state U).bind fun a ⟨s, f, has, fixed⟩ => Tells.made (makes_numbers' (H.bare (nth 11))) fun y ⟨z, _⟩ => (Tells.of (N := [_, _]) (Adds.between (f := id) (fun θ =>
    ((has θ).summed (by simp) (H.bare (nth 12))).sub (z.2 θ)) (by omega) le_rfl) (fun x p _ _ e => by rw [fixed x p _ _ e]) fun θ => ?_).bind fun _ _ =>
    Tells.pure (s.summed U (nth 12))) (fun W => by rw [and_true, Listed, Whole.among, if_pos k]) rfl
  have s := (s.summed U (nth 12)).sub (Sees.of (g := .num (2 ^ 64) * is Bf16.number 0 + is Bf16.number 1) z.2 fun _ _ _ η e m => by
    have := m.ok Bf16.number; rw [← m.get (nth 11)]; simp at *; interval_cases e Bf16.number <;> simp)
  replace s W l η e m := ((((has θ).summed (by simp) (H.bare (nth 12))).sub (z.2 θ)).2 η (Match.range m)).symm.trans (s.2 θ W l η e m)
  have : ((Z).width - 1) * 2 ^ 64 < 128 ^ (((((Z).width - 1) * 2 ^ 64).size + 6) / 7) := (Nat.lt_size_self _).trans_le (by
    rw [show 128 = 2 ^ 7 from rfl, ← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
  have b x := between_iff (x := x) (a := 0) (b := ((Z).width - 1) * 2 ^ 64) (n := ((((Z).width - 1) * 2 ^ 64).size + 6) / 7) (by zify at this; omega) (by omega)
    (by have := Nat.size_le.2 (show ((Z).width - 1) * 2 ^ 64 < 2 ^ 77 by omega); omega)
  have most : ((((Z).width - 1) * 2 ^ 64 : ℕ) : ℤ) = ((Z).width - 1) * 2 ^ 64 := by omega
  simp only [id, ← b, Whole.normOnce, hold_all, List.forall_mem_cons, Int.cast_zero, sub_zero, most] at s ⊢
  generalize e : (Ex.«sum» Bf16.piece _ - _) = x at s
  refine ⟨fun c => ?_, fun W l c η r => let ⟨e, m⟩ := U.env r
    s W l η e m ▸ ⟨room_has c.1 (by simp) m.ok, by simpa using room_has c.2.1 (by simp) m.ok⟩⟩
  have r {l} (m : Inside l [(X).B.card, Bf16.number]) : InRange (update 0 Bfloat.quantity l[1]!) := by
    obtain _ | ⟨-, _ | ⟨m, -⟩⟩ := m; intro v p; by_cases k : v = Bfloat.quantity <;> simp_all [Bfloat.quantity, axis, Nat.lt_succ_iff]
  refine ((fill_room' (i := i) (key ++ "/limbs0") _ _ _ fun _ m => (c _ (r m)).1).appendAt (fill_room' (key ++ "/limbs1") _ _ _ fun _ m => (c _ (r m)).2) (by simp)).mono
    (by rintro ⟨_, _, _⟩ ⟨a, b, m⟩; simp_all) fun W z l => ?_
  refine (fun q : ∀ e, Ok e → (x.val W e : Direct.F) = _ => ⟨z.1 _ q, z.2 _ fun e o => by rw [Ex.val_sub, Int.cast_sub, q e o]; rfl, nofun⟩) fun u o => ?_
  obtain ⟨v, m⟩ := U.env (r (Ok.tops o _))
  have := m.get (nth 11)
  rw [s W l _ v m, ← e]; simp at this; simp [Whole.counted, this]
theorem vocabulary : Tells given L (vocabulary.V weight) (Sees L (dict X true) · (cnt 0 "embedding/lines" (each [(X).ends.word, (Z).d]) 133)) []
    fun W => (∀ q ∈ (X).endShapes, Listed Y 0 q W) ∧ (X).vocabularyOnce.Hold W := by
  have U := H.valid false; have v := U.size ((X).ends.word, embeddingLines) (nth 16); have n := H.facts.2.2.2.2
  refine Tells.congr ((Weighs.state (H.last ("embedding/lines", _) (nth 2)) (H.valid true)).bind fun _ x => (Weighs.state (H.last ("head/lines", _) (nth 3)) U).bind fun _ y =>
    (Weighs.state (H.last ("head/unused", _) (nth 4)) U).bind fun _ z => (Tells.leading U z.1 (key := "ends/odd") (nth 16) fun θ W l j m => ?_).bind fun _ _ =>
    (Tells.rule U (z.1.first U (h := cnt 0 "head/unused" [.num 0] 0) (nth 16) (by simp [Whole.counted, setOf]))).bind fun _ _ => (Tells.rule U (z.1.mul y.1)).bind fun _ _ => Tells.pure x.1) fun W => ?_
  · change volume embeddingLines = _ - 1 + 1 at v; change _ ≤ _ - 1 at m
    rw [H.datum l (.head _) (.cons m .nil), List.getD_eq_getElem _ _ (by simp; omega)]; simp; omega
  · simp [Whole.endShapes, Whole.vocabularyOnce, hold_iff, Listed, Whole.among, setOf, and_assoc]
theorem routers : Tells given L (routers.V weight) (fun _ => True) [] (Z).routerRules.Hold := by
  have U := H.valid false; have f := H.facts.1
  unfold Format.routers.V
  refine Tells.congr ((Tells.forIn fun i m => (H.count (List.mem_range.1 m) (H.expert (nth 7)) (u := 0)).bind fun _ x =>
    (H.count (List.mem_range.1 m) (H.expert (nth 0)) (u := 133)).bind fun _ y => (Tells.rule U (.mul (x.fix (h := cnt i "dense" [.num 0, .num 0] 0)
      ⟨by decide, by unfold Bare; decide, by decide⟩ fun _ _ ξ _ r _ z => ?_) y)).bind fun _ _ => .pure rfl).bind fun _ _ => .pure trivial)
    fun W => by simp [Frame.routerRules, Frame.routers, hold_iff, f]
  obtain ⟨u, m⟩ := U.env r; have a := m.get (nth 11); have b := m.get (nth 12)
  exact ⟨u, m, fun W => by simp [index, Bfloat.piece, axis] at z a b; simp [Whole.counted, a, b, z]⟩
theorem lastWords : Tells given L (lastWords.V weight) (Sees L D · (Frame.normTotals (0, "last/numbers")))
    [⟨.cell, 0, "last/numbers" ++ "/limbs0"⟩, ⟨.cell, 0, "last/numbers" ++ "/limbs1"⟩] fun W =>
      ((∀ i < (Z).layers, Listed Y i ("dense", each [Bf16.number, Bf16.piece]) W) ∧ ∀ q ∈ lastShapes Z, Listed Y 0 q W) ∧ ((X).normOnce 0 "last/numbers").Hold W := by
  unfold Format.lastWords.V
  exact Tells.congr ((Tells.forIn fun i m => ((H.state (List.mem_range.1 m) (H.expert (nth 7)) (u := 0)).bind fun _ _ => .pure (Q := fun _ => True) trivial).bind
    fun _ _ => .pure rfl).bind fun _ _ => (H.norm (group := "last") (name := "numbers") (H.last _ (nth 0)) (nth 2)).bind fun _ x =>
    (Weighs.state (group := "last") (name := "gain") (H.last _ (nth 1)) (H.valid _)).bind fun _ _ => .pure x) fun W => by simp [lastShapes, Listed, Whole.among, setOf, layers]; tauto
theorem narrow {totals} (t : List.Forall₂ (fun q a => Sees L D a (Frame.normTotals q)) (Z).norms totals)
    (h : Sees L (dict X true) a (cnt 0 "embedding/lines" (each [(X).ends.word, (Z).d]) 133)) :
    Tells given L (narrow.V weight totals a ["o", "down", "routed_down"]) (fun _ => True) [⟨.cell, 0, "width/live"⟩] ((Z).widthRules (X).ends.word).Hold := by
  have U := H.valid false; have f := H.facts; have v : volume channels = _ - 1 + 1 := U.size _ (nth 4)
  rw [Frame.norms_eq] at t; obtain _ | @⟨_, first, _, rest, x, t⟩ := t
  have all W : (∀ y ∈ rest.zip (Z).norms.tail, Zero (Frame.normTotals y.2 - Frame.normTotals (0, (Z).firstNorm)) W) ↔
      ∀ q ∈ (Z).norms.tail, Zero (Frame.normTotals q - Frame.normTotals (0, (Z).firstNorm)) W := by
    nth_rw 2 [← List.map_snd_zip t.length_eq.le]; rw [List.forall_mem_map]
  unfold Format.narrow.V; dsimp only [List.head!, List.tail]
  rw [← List.map_fst_zip t.length_eq.ge]; simp only [List.forIn_map]
  refine Tells.congr (Tells.bits (A := channels) U [((Z).d, channels)] (List.singleton_sublist.2 (nth 4)) (List.append_nil _) (f.2.1.1 ▸ by omega) 0 "width/live" fun live L' s y =>
    have H := H.mono s; have y own := y (dict X own) (List.singleton_sublist.2 (nth 4)).subset; have x := x.mono s
    have one {i key ixs own} (m : i ∈ List.range layers) (k : (key, ixs) ∈ words Z i) o e := (H.count (n := 0) (set := setOf 0 key) (List.mem_range.1 m) k (u := 133) o e).bind
      fun _ w => (Tells.rule (H.valid own) (((Sees.nat (n := 1)).sub (y own)).mul w)).bind fun _ _ => .pure (Q := Eq (ForInStep.yield PUnit.unit)) rfl
    (Tells.leading U (y _) (nth 4) (key := "width/odd") fun θ W l j m => ?_).bind fun _ _ =>
    (Tells.rule U ((x.first U (h := .«sum» Bf16.piece (cnt 0 (Z).firstNorm [.num 0, .on [Bf16.piece]] 64)) (nth 11) ?_).sub (.mul .two ((y _).summed U (nth 4))))).bind fun _ _ =>
    (Tells.forIn fun q m => (Tells.rule U ((Sees.mono (List.forall₂_zip t.flip m) s).sub x)).bind fun _ _ => .pure rfl).bind fun _ _ =>
    (Tells.forIn fun i m => (Tells.forIn (N := fun _ => []) (R := fun key W => ∀ q ∈ (Z).adding i, q.1 = key → Zero ((1 - (Z).live) * cnt i q.1 q.2 133) W) ?_).bind
      fun _ _ => .pure rfl).bind fun _ _ => Tells.rule (H.valid true) (((Sees.nat (n := 1)).sub (y _)).mul (h.mono s))) fun W => ?_
  · change _ ≤ _ - 1 at m
    rw [H.datum (q := (_, _, fun l => 2 * l.headD 0 + 1)) l (by simp [Whole.onceData, Frame.widthData, Frame.narrow, f]) (.cons m .nil), List.getD_eq_getElem _ _ (by simp; omega)]; simp; omega
  · simp [Frame.normTotals, Whole.counted]
  · simp only [List.forall_mem_cons, Frame.adding, f, if_true]
    exact ⟨(one m (nth 5) rfl (by simp [setOf])).congr (by simp; exact fun _ => .rfl), (one m (H.expert (nth 3)) rfl (by simp [setOf])).congr (by simp; exact fun _ => .rfl),
      (one m (H.expert (nth 6)) rfl (by simp [setOf])).congr (by simp; exact fun _ => .rfl), nofun⟩
  · simp only [Frame.widthRules, Frame.narrow, f, if_true, hold_iff, and_true, all, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap, Frame.adding]
    simp [Tells.Bits, Frame.live, each, layers]; tauto
theorem groups : Tells given L (groups.V fun i => if (Z).bound then counted.V weight s!"layer{i}" "heard" 0 (setOf 0 "heard") else do
      let heard ← bits.V (Bfloat.heads ++ [Bfloat.source]); hears.V weight s!"layer{i}" heard; pure heard) (fun _ => True)
    (⟨.cell, 0, "group/hot"⟩ :: (List.range (Z).layers).flatMap fun i => if (Z).bound then [] else [⟨.cell, i, "group/heard"⟩]) (Z).groupRules.Hold := by
  have U := H.valid false; have f := H.facts; have v : volume Bfloat.heads = (Z).heads := volume_splitAxis (by simp)
  have mem q (m : q ∈ (Z).groupData) : q ∈ (X).onceData := by simp [Whole.onceData, m]
  simp only [Frame.groupData, Frame.groups, f, if_true, List.forall_mem_cons] at mem
  unfold Format.groups.V; simp only [bind_assoc, pure_bind]
  refine Tells.congr (.made (makes_marked (L := L) (E := D) (g := .leaf ⟨.data, 0, "group/reads"⟩ (each [(Z).group, (Z).head, (Z).source])) (List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩,
    List.forall_mem_append.2 ⟨H.bare (nth 2), H.bare (nth 3)⟩⟩) fun θ W l η e m => ?_) fun _ r =>
    .made (makes_marked (g := .leaf ⟨.data, 0, "group/live"⟩ (each [(Z).group])) (H.bare (nth 1)) fun θ W l η e m => ?_) fun _ x =>
    .bits U [((Z).group, _)] (List.singleton_sublist.2 (nth 1)) rfl (by simp [f, roundUp, axis, Dict.axes]) 0 "group/hot" fun hot L' s y =>
    have c := (x.mono s).mul (y D (List.singleton_sublist.2 (nth 1)).subset)
    (Tells.rule U ((c.summed U (nth 1)).sub .nat)).bind fun _ _ => (Tells.forIn (R := fun i => ((Z).groupLayer i).Hold) fun i m => ?_).bind fun _ _ => .pure trivial) (fun W => ?_)
    (congrArg _ (List.append_nil _))
  · have a := m.get (nth 1); have b := m.get (nth 2); have c := m.get (nth 3); have p := m.ok (Z).head; have q := m.ok (Z).source
    rw [Ex.val_leaf, vals_each, H.datum l mem.2.1 (Ok.tops m.ok _), index_append, index, ← b, ← c, ← index_one (η := η), ← a, v]
    simp [Bfloat.source, axis, Frame.reads] at p q ⊢
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.mul_add_mod,
      Nat.mod_eq_of_lt (b := (Z).heads) (by omega), Nat.mod_eq_of_lt (b := (Z).sources) (by omega)]; simp [eq_comm]
  · rw [Ex.val_leaf, vals_each, H.datum l mem.1 (Ok.tops m.ok _), ← m.get (nth 1), v]; simp [Bfloat.source, axis]
  · replace H := H.mono s; replace m := List.mem_range.1 m
    have d := (Sees.nat (n := 1)).sub ((c.mul (r.mono s)).summed U (nth 1))
    unfold Frame.groupLayer Frame.heard; split
    · exact Tells.congr ((H.count m (List.mem_append_right _ (by rw [if_pos ‹_›]; exact nth 2)) (u := 0)).bind fun _ x => (Tells.rule U (x.mul d)).bind fun _ _ => .pure rfl)
        fun W => by simp [hold_iff]; rfl
    simp only [bind_assoc, pure_bind]
    have sub : List.Sublist [_, _] D := .cons _ (.cons _ (.cons_cons _ (.cons_cons _ (List.nil_sublist _))))
    exact Tells.congr (.bits U _ sub rfl (by simp [f, v, Dict.axes, Bfloat.source, axis]) i "group/heard"
      fun _ _ t y => have y := y D sub.subset
        ((H.mono t).hears m y).bind fun _ _ => (Tells.rule U (y.mul (d.mono t))).bind fun _ _ => .pure rfl) fun W => by
          simp only [hold_iff, List.forall_mem_cons]; exact ⟨fun ⟨a, ⟨b, c⟩, d, _⟩ => ⟨⟨d, b, c, nofun⟩, a, nofun⟩, fun ⟨⟨d, b, c, _⟩, a, _⟩ => ⟨a, ⟨b, c⟩, d, trivial⟩⟩
  · simp only [Frame.groupRules, Frame.groups, f, if_true, hold_all, hold_iff, List.forall_mem_cons, List.forall_mem_map]
    exact ⟨fun ⟨a, b, c, _⟩ => ⟨⟨⟨b, nofun⟩, a, nofun⟩, c⟩, fun ⟨⟨⟨b, _⟩, a, _⟩, c⟩ => ⟨a, b, c, trivial⟩⟩
theorem turned {A vs ix} (b : Bare A) (s : ∀ η e, Match D η e → ∀ k < 3, (ix (index A η)).getD k 0 = (vs.map e).getD k 0) : let x : Nm := ⟨.data, n, s!"turn/{key}"⟩
    Tells given L (StateT.lift (numbers.V A ((List.range (volume A)).map ((((Z).turnData.lookup x).getD default).2 ∘ ix))) >>= fun y =>
      pure (({ y with bulk := 0 } : Atom.V) : Tensor.V)) (fun a => (x, vs) ∈ (Z).turnNames → Sees L D a (.leaf x (each vs))) [] fun _ => True :=
  .made (makes_numbers' b) fun y ⟨k, _⟩ => .pure fun m => .of k.bulk.2 fun θ W l η e u => by
    have d := List.mem_map_of_mem (f := fun q => (q.1, KL.tops q.2, (Z).turnAt (Z).rows (.mk fun _ => (Z).made) q.1)) m
    obtain ⟨z, c⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨_, d, beq_self_eq_true _⟩)
    obtain ⟨⟨_, _⟩, -, ⟨⟩⟩ := List.mem_map.1 (let ⟨_, _, e, _⟩ := List.lookup_eq_some_iff.1 c; e ▸ List.mem_append_right _ (.head _) :)
    rw [Ex.val_leaf, vals_each, H.datum l (.tail _ (List.mem_append_left _ d)) (Ok.tops u.ok _), List.getD_eq_getElem _ _ (by simpa using index_lt u.range k.proper.volume_pos),
      List.getElem_map, List.getElem_range, comp, Frame.turnData, Frame.turnDataBy, c]
    simp only [Option.getD, Frame.turnAt, s η e u, Nat.reduceLT, Nat.ofNat_pos]
theorem onMenu : let l := (List.range (Z).layers).removeAll (Z).far; Tells given L (onMenu.V weight) (fun _ => True)
    (l.flatMap fun i => if (Z).lone then [] else [⟨.cell, i, "turn/hot"⟩]) fun W => ∀ i ∈ l, ((Z).turnRules i).Hold W := by
  have U := H.valid false; have f := H.facts
  let P (L n key vs a) := let x : Nm := ⟨.data, n, key⟩; (x, vs) ∈ (Z).turnNames → Sees L D a (.leaf x (each vs))
  let S (even j) (side : List (Tensor.V × Tensor.V)) := ∃ ps st, side = ps ++ [(st, even)] ∧ P L j "turn/still" ((Z).stillAxes j) st ∧ List.Forall₂ (fun n p =>
    P L n "turn/uses" [(Z).menu] p.1 ∧ P L n "turn/table" [(Z).turn, Bf16.pair, trig] p.2) (List.range' j ((Z).kinds j).length 2) ps
  unfold Format.onMenu.V; dsimp only
  refine Tells.congr ((Tells.made (makes_seen (g := is trig 0) (H.bare (nth 9)) ?_) fun _ x => .pure (Q := (Sees L D · _)) x).bind fun even ev =>
    (Tells.mapM (P := S even) fun j _ =>
      (Tells.mapM fun n _ => (H.turned (H.bare (nth 0)) ?_).bind fun _ x => (H.turned (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨H.bare (nth 6), H.bare (nth 7)⟩,
        H.bare (nth 9)⟩) ?_).bind fun _ y => .pure ⟨x, y⟩).bind fun _ x => (H.turned ?_ ?_).bind fun _ y => .pure ⟨_, _, rfl, y, x⟩).bind fun sides t =>
    (H.turned (vs := [(Z).menu]) (H.bare (nth 0)) ?_).bind fun live lv => (Tells.forIn (N := fun i => if (Z).lone then [] else [⟨.cell, i, "turn/hot"⟩])
      (R := fun i => ((Z).turnRules i).Hold) fun i m => ?_).bind fun _ _ => .pure trivial) (by simp [layers]) (by simp [layers, List.flatMap_eq_nil_iff.2])
  · intro _ _ _ η e m lt _; rw [← m.get (nth 9)] at *; change _ < 2 at lt; simp; interval_cases e trig <;> simp
  · intro η e m; simp [m.get (nth 0)]
  · intro η e m; have := m.ok trig; have := m.ok Bf16.pair
    rw [index_append, index_append, ← m.get (nth 9), ← m.get (nth 7), show index _ η = _ from (m.get (nth 6)).symm, U.size _ (nth 7), U.size _ (nth 9)]
    intro k _; congr 1; simp at *; omega
  · refine List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, ?_⟩; split; exacts [H.bare (nth 6), nofun]
  · intro η e m k _; have := m.ok (Z).turn; unfold Frame.stillAxes
    rw [index, ← index_one (η := η), ← m.get (nth 0)]; split
    · rw [← m.get (nth 6), show volume _ = (Z).turn.top + 1 from U.size _ (nth 6), Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; rfl
    · interval_cases k <;> simp [Nat.mod_one]
  · intro η e m; simp [m.get (nth 0)]
  obtain ⟨hi, far⟩ : i < (Z).layers ∧ i ∉ (Z).far := by simpa [List.removeAll, layers] using m
  obtain _ | ⟨k, _ | ⟨q, ⟨⟩⟩⟩ := t
  have both {L'} {g : ℕ → _} {y : List (Tensor.V × Tensor.V) → _} (H : Lies Y given L' weight) {a b} (k : Sees L' D (y a) (g 0)) (q : Sees L' D (y b) (g 1)) :=
    (Tells.forIn (l := ["turn_k", "turn_q"].zip [a, b]) (N := fun _ => []) (R := fun x => let j := if x.1 = "turn_k" then 0 else 1; Zero ((Z).total i j - g j))
      (k := fun x _ => do rule.V (Tensor.summed.V (← counted.V weight s!"layer{i}" x.1 i (setOf i x.1)) [Bfloat.half] - y x.2); pure (.yield ⟨⟩))
      (List.forall_mem_cons.2 ⟨((H.count hi (nth 9) (u := 52)).bind fun _ x => (Tells.rule U ((x.summed U (nth 10)).sub k)).bind fun _ _ => .pure rfl).congr (by simp; exact fun _ => .rfl),
        List.forall_mem_singleton.2 (((H.count hi (nth 8) (u := 52) rfl (by simp [setOf, far]; split <;> rfl)).bind fun _ x => (Tells.rule U ((x.summed U (nth 10)).sub q)).bind
          fun _ _ => .pure rfl).congr (by simp; exact fun _ => .rfl))⟩)).bind fun _ _ => .pure (Q := Eq (ForInStep.yield PUnit.unit)) rfl
  unfold Frame.turnRules; rw [if_neg f.1.1]
  by_cases c : (Z).lone <;> simp only [c, if_true, if_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, pure_bind]
  · suffices one : ∀ {j side}, j ∈ [0, 1] → S even j side → Sees L D side.head!.2 (.leaf ⟨.data, j, "turn/table"⟩ (each [(Z).turn, Bf16.pair, trig])) from
      (both (y := (·.head!.2)) (g := fun j => .leaf ⟨.data, j, _⟩ _) H (one (nth 0) k) (one (nth 1) q)).congr fun W => by simp [hold_iff]
    rintro j _ m ⟨ps, _, rfl, -, t⟩
    obtain ⟨one, p⟩ := of_decide_eq_true c; obtain ⟨r, e⟩ := List.length_eq_one_iff.1 one
    rw [show ((Z).kinds j).length = 1 by simp [Frame.kinds, e, p r (by simp [e])]; rfl] at t
    obtain _ | ⟨t, -⟩ := t
    exact t.2 (by rw [Frame.turnNames, if_neg f.1.1, if_pos c]; exact List.mem_map_of_mem m)
  refine Tells.congr (.bits U [((Z).menu, _)] (List.singleton_sublist.2 (nth 0)) rfl (by simp [f, axis, Dict.axes]; omega) i "turn/hot" fun hot L' s y =>
    have y := y D (List.singleton_sublist.2 (nth 0)).subset
    have pick {n key vs a} (p : P L n key vs a) m := (((p m).mono s).mul y).summed U (nth 0)
    suffices one : ∀ {j side}, j < 2 → S even j side → Sees L' D (added.V (List.map _ side)) ((Z).total i j - (Z).turnRule i j) from
      (Tells.rule U ((pick lv (by rw [Frame.turnNames, if_neg f.1.1, if_neg c]; exact .head _)).sub .nat)).bind fun _ _ =>
        both (y := fun x => added.V (x.map _)) (g := fun j => (Z).total i j - (Z).turnRule i j) (H.mono s) (one two_pos k) (one one_lt_two q)
    ?_) fun W => ?_
  · rintro j _ two ⟨ps, _, rfl, st, t⟩
    have m := Frame.named f.1.1 c two
    rw [show List.range' j _ 2 = (List.range ((Z).kinds j).length).map (j + 2 * ·) from List.ext_getElem (by simp) (by simp), List.forall₂_map_left_iff] at t
    rw [List.map_append]
    refine (Sees.added (List.rel_append (List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (((List.forall₂_and_left ..).2 ⟨fun k x => m.2 k (List.mem_range.1 x), t⟩).flip.imp
      fun _ _ x => by exact (pick x.2.1 x.1.1).mul ((x.2.2 x.1.2).mono s)))) (.cons ((pick st m.1).mul (ev.mono s)) .nil))).congr fun _ W _ e _ => congrArg _ ?_
    simp only [Frame.turnRule, Spec.Ex.upTo, Ex.val_total, Ex.val_sub, sub_sub, sub_sub_cancel, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, Ex.val_mul]
    rw [mul_comm]; rfl
  · have e (a b : Spec.Ex) : Zero (a - (a - b)) W ↔ Zero b W := by simp [Zero]
    simp only [hold_iff, List.zip_cons_cons, List.forall_mem_cons, e]
    exact ⟨fun ⟨a, b, ⟨c, d, _⟩, _⟩ => ⟨⟨b, c, d, nofun⟩, a, nofun⟩, fun ⟨⟨b, c, d, _⟩, a, _⟩ => ⟨a, b, ⟨c, d, nofun⟩, trivial⟩⟩
end Lies
end Readable.Format
