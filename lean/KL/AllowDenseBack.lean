-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AllowDenseBack.lean: the format against its plain conditions. From an earlier text of ../lean-spec. -/
import KL.AllowDenseForward
import KL.AllowLayers
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000
set_option maxRecDepth 20000
namespace Allow.DenseEq
open Finset Function KL KL.Spec KL.Ints KL.Sized
open KL.Nemotron hiding Layer cell line
open KL.Llama (Dial turnBits pA cA member position)
open KL.Menu (Mask wide layers)
open Conditions (Everywhere HasBits Unsigned IsSingle NeuronsInRange innerOver productBound HasRadius activationPart ActivationFits SmallCoefficients NormTakes)
open Conditions.Dense (LayerInRange HeadFits AttentionFits NeuronsFit LengthsFit)
open Allow.DenseRooms
variable {U : World} {i : ℕ} {K : Masks} {q : Room}
def sw (g : Ex) (q : Room) : Room := { q with a := g * q.a }
theorem good_sw {g} (h : ∀ e, (K.sums g).val U e = 1) (k : Allow.DenseRooms.Good K q U) : Allow.DenseRooms.Good K (sw g q) U := fun e he => (k e he).imp
  (fun z vs x s => z vs x fun _ m => s (List.mem_append_right _ m)) fun z => by
    rwa [show (K.sums (sw g q).a).val U e = (K.sums g).val U e * (K.sums q.a).val U e from rfl, h, one_mul]
theorem good_list {n} {qs qs' : List Room} (L : K.Lives n U) (nat : qs.map (Room.to (K.sized n)) = qs') (f : qs.all (K.fine ·.a) = true) (h : ∀ e, Ok e → ∀ q ∈ qs', FitAt U e q) : ∀ q ∈ qs, Allow.DenseRooms.Good K q U := fun q m =>
  have k e he := h e he _ (nat ▸ List.mem_map_of_mem m)
  .live L (List.all_eq_true.1 f q m) (fun e he => (k e he).1) (.inr fun e he => (k e he).2)
theorem good_dead {v m} (f : v ∈ q.a.free) (k : K.find v = some m) (z : ∀ j ≤ v.top, U m.2 [j] = 0) : Allow.DenseRooms.Good K q U := fun e he => .inl fun vs x s => by
  suffices k : ∀ l : List Var, v ∈ l → (l.foldr K.masked x).val U e = 0 by simp [Masks.live, k _ (List.mem_dedup.2 (s f))]
  intro l; induction l with
  | nil => nofun
  | cons u l ih =>
    intro p; rcases List.mem_cons.1 p with rfl | p
    · simp [Masks.masked, k, z _ (he v)]
    · exact fold_zero (ih p) [u]
theorem zeros_back {n} {l l' : List Ex} (L : K.Lives n U) (up : ∀ e, Ok e → K.switch.val U e = 1) (nat : l.map (Ex.to (K.sized n)) = l') (f : K.takes {zero := l} = true)
    (s : l.all (fun | .add a _ => (K.head a).isNone | _ => true) = true) (h : ∀ e, Ok e → ∀ a ∈ l', a.val U e = 0) : (K.rules {zero := l}).Hold U :=
  Masks.hold_back L up f (fun e he => ⟨fun a m => (h e he a (nat ▸ m)).symm ▸ dvd_zero _, nofun, nofun⟩)
    (fun a b m q k => by have := List.all_eq_true.1 s _ m; simp [Option.mem_def.1 k] at this) nofun nofun
theorem zeros_off {l : List Ex} (off : ∀ e, Ok e → K.switch.val U e = 0) (s : l.all (fun | .add a _ => (K.head a).isNone | _ => true) = true) : (K.rules {zero := l}).Hold U :=
  Masks.hold_off off (fun a b m q k => by have := List.all_eq_true.1 s _ m; simp [Option.mem_def.1 k] at this) nofun nofun
section
variable [Z : Shape] (i)
def gauges : List (String × List (List ℤ) × List Var × String) := [("words/cap", gaugeFinest, [gA, hA, pA, cA], "q"), ("words/cap", gaugeFinest, [hA, pA, cA], "k"), ("words/cap", gaugeFinest, [hA, pA, cA], "v"),
  ("words/inner_cap", gaugeFine, [dense, member], "gate"), ("words/inner_cap", gaugeFine, [dense, member], "up")]
def blockDefs : Rules := {zero := gauges.map fun x => gaugeRule i 1 x.2.1 x.2.2.1 x.2.2.2}
def routedDefs : Rules := {zero := ["routed_gate", "routed_up"].map (gaugeRule i Sized.live gaugeFine [expert, Sized.group, member])}
def blockRooms : List Room := firsts.flatMap (fun r => [⟨r.key ++ "/limbs0", r.axes, r.limbs, Ints.weight i r.key (each r.axes) - .num r.least⟩, ⟨r.key ++ "/limbs1", r.axes, r.limbs, .num r.most - Ints.weight i r.key (each r.axes)⟩]) ++
  gauges.map (fun x => capRoom i x.1 x.2.1 x.2.2.1 x.2.2.2) ++ headRooms i
def routedCaps : List Room := ["routed_gate", "routed_up"].map (capRoom i "words/inner_cap" gaugeFine [expert, Sized.group, member])
variable {i}
open Classical in
noncomputable def pick (A : ℕ × ℕ → ℕ × ℕ → ℤ) (r : ℤ) : ℕ × ℕ → ℕ × ℕ → ℤ := if h : HasRadius A r then h.choose else 0
noncomputable def rootsOf (w : Layer) : Layer := fun _ l => match l with
  | [q, h, a, b, c, d] => pick (headMatrix w "q" [q, h] 0) (w "words/q_reach" [q, h]) (a, b) (c, d)
  | [h, a, b, c, d] => pick (headMatrix w "k" [h] (w "first_k")) (w "words/k_reach" [h]) (a, b) (c, d) | _ => 0
def Rooted (U : World) (i : ℕ) : Prop := ∀ k ∈ rootKeys, ∀ l, -2 ^ 40 ≤ rootsOf (U.weights i) k l ∧ rootsOf (U.weights i) k l < 3 * 2 ^ 40 → ∑ j ∈ range 6, 128 ^ j * U ⟨.cell, i, k⟩ (j :: l) - 2 ^ 40 = rootsOf (U.weights i) k l
variable [ρ : Reach]
theorem block_to {sp top R e} (hW : Based boundData U) (S : Singles (U.weights (i + 1)) (i + 1)) (P : LayerOk U.weights (i + 1) sp top R) (r : ∀ r ∈ Sized.ranges (i + 1), r.Holds (U.weights (i + 1)))
    (df : (blockDefs (i + 1)).Hold U) (rt : Rooted U (i + 1)) (he : Ok e) : ∀ q ∈ blockRooms (i + 1), FitAt U e q := by
  have s1 := S ("cap", 44) (by simp [Sized.singles]); have s2 := S ("inner_cap", 44) (by simp [Sized.singles])
  have w1 : word (U.weights (i + 1)) "words/cap" = U.weights (i + 1) "words/cap" [0] := single_word s1
  have w2 : word (U.weights (i + 1)) "words/inner_cap" = U.weights (i + 1) "words/inner_cap" [0] := single_word s2
  have w3 : word (U.weights (i + 1)) "words/often" = U.weights (i + 1) "words/often" [0] := single_word (S ("often", 16) (by simp [Sized.singles]))
  have G (x) (m : x ∈ gauges) {e} (he : Ok e) : Gauged U (i + 1) x.2.2.2 x.2.1 1 (x.2.2.1.map e) := by
    have k e he := (df e he).zero _ (List.mem_map_of_mem m)
    simp only [gauges, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
    iterate 3 exact gauge_exact (g := 1) (f := three) hW (.inl rfl) (by simp [Apart]) k he nofun (.inr rfl) rfl (r _ (by simp [Sized.ranges]))
    iterate 2 exact gauge_exact (g := 1) (f := two) hW (.inr rfl) (by simp [Apart]) k he nofun (.inr rfl) rfl (r _ (by simp [Sized.ranges, Sized.halfRanges]))
  refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun x m => ?_, List.forall_mem_map.2 fun x m => ?_⟩, List.forall_mem_flatMap.2 ?_⟩
  · have := P.firsts x m _ (Ok.tops he x.axes)
    rcases List.mem_pair.1 m with rfl | rfl <;> refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 ?_⟩ <;> values [FitAt] at this ⊢ <;> omega
  · have g := G x m he; have l := P.lines _ (he gA) _ (he hA) _ (Nat.lt_succ_of_le (he pA)) _ (Nat.lt_succ_of_le (he cA)); have o := (P.own _ (he dense)).2.2
    simp only [gauges, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl <;> refine cap_to (by dsimp only; decide) (by simp [Apart]) g ?_ (.inr ⟨rfl, ?_⟩) <;> simp only [w1, w2]
    exacts [s1.1, l.1, s1.1, l.2.1, s1.1, l.2.2, s2.1, o "gate" (.head _) _ (Nat.lt_succ_of_le (he member)), s2.1, o "up" (.tail _ (.head _)) _ (Nat.lt_succ_of_le (he member))]
  · have one (key hs first) (m : ("words/cap", gaugeFinest, hs ++ [pA, cA], key) ∈ gauges) (ap : ∀ u ∈ hs, u.name = 11 ∨ u.name = 12) (mk : key ++ "/root" ∈ rootKeys) {A ρ}
        (hA : A = headMatrix (U.weights (i + 1)) key (hs.map e) (if first then U.weights (i + 1) ("first_" ++ key) else 0)) (hρ : ρ = U.weights (i + 1) ("words/" ++ key ++ "_reach") (hs.map e))
        (h : HasRadius A ρ) (lt : ρ ≤ 2 ^ 40 - 1) (eq : ∀ x y : ℕ × ℕ, rootsOf (U.weights (i + 1)) (key ++ "/root") (hs.map e ++ [x.1, x.2, y.1, y.2]) = pick A ρ x y) :
        let Q : Heads := ⟨key, hs, pA, cA, Sized.channel, first, 1, 1⟩; let on' := hs ++ [pA, cA, pB, cB]
        ∀ q ∈ [atMost (key ++ "/over") on' (rest (i + 1) Q) (16 * Q.reach (i + 1)) 45, atMost (key ++ "/under") on' (0 - rest (i + 1) Q) (16 * Q.reach (i + 1)) 45], FitAt U e q := by
      have sp := h.choose_spec; rw [← show pick A ρ = h.choose from dif_pos h] at sp
      have ro x mx y my : rootOf U (i + 1) key (hs.map e) x y = pick A ρ x y := (rt _ mk _ ((eq x y).symm ▸ (sp x mx y my).1)).trans (eq x y)
      have mx : (e pA, e cA) ∈ range 2 ×ˢ range 64 := mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (he pA)), mem_range.2 (Nat.lt_succ_of_le (he cA))⟩
      have my : (e pB, e cB) ∈ range 2 ×ˢ range 64 := mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le (he pB)), mem_range.2 (Nat.lt_succ_of_le (he cB))⟩
      have v := val_rest (key := key) (first := first) ap w3 hW he fun p hp c hc => by
        have := G _ m ((he.update (v := pA) (Nat.le_of_lt_succ hp)).update (v := cA) (Nat.le_of_lt_succ hc))
        dsimp only at this; rw [List.map_append, keeps fun u m => by have := ap u m; simp; omega, keeps fun u m => by have := ap u m; simp; omega] at this
        simpa using this
      dsimp only at v; rw [← hA, ← hρ, sum_congr rfl fun z mz => by rw [ro _ mx z mz, ro _ my z mz]] at v
      have b := abs_le.1 (sp _ mx _ my).2; rw [← v] at b
      refine List.forall_mem_cons.2 ⟨fit_atMost ?_ ?_, List.forall_mem_singleton.2 (fit_atMost ?_ ?_)⟩ <;> values [Heads.reach, ← hρ, Nat.reduceAdd, Nat.reduceDiv] <;> linarith only [b.1, b.2, lt]
    have R := P.radii _ (he gA) _ (he hA)
    exact List.forall_mem_cons.2 ⟨one "q" [gA, hA] false (.head _) (by simp) (.head _) rfl rfl R.1 (r ⟨"words/q_reach", [gA, hA], 0, 2 ^ 40 - 1, 0⟩ (by simp [Sized.ranges]) _ (Ok.tops he _)).2 fun _ _ => rfl,
      List.forall_mem_singleton.2 (one "k" [hA] true (.tail _ (.head _)) (by simp) (.tail _ (.head _)) rfl rfl R.2 (r ⟨"words/k_reach", [hA], 0, 2 ^ 40 - 1, 0⟩ (by simp [Sized.ranges]) _ (Ok.tops he _)).2 fun _ _ => rfl)⟩
theorem routed_to {e} (hW : Based boundData U) (S : Singles (U.weights (i + 1)) (i + 1)) (r : ∀ r ∈ Sized.ranges (i + 1), r.Holds (U.weights (i + 1))) (df : (routedDefs (i + 1)).Hold U) (he : Ok e)
    (l : U.weights 0 "live/experts" [e expert] = 0 ∨ U.weights 0 "live/experts" [e expert] = 1 ∧ ShortGroup (U.weights (i + 1)) "routed_" [e expert, e Sized.group]) : ∀ q ∈ routedCaps (i + 1), FitAt U e q := by
  have s2 := S ("inner_cap", 44) (by simp [Sized.singles])
  have w2 : word (U.weights (i + 1)) "words/inner_cap" = U.weights (i + 1) "words/inner_cap" [0] := single_word s2
  have v : Sized.live.val U e = U.weights 0 "live/experts" [e expert] := by values [Sized.live]
  rw [← v] at l
  refine List.forall_mem_map.2 fun key m => cap_to (by decide) (by simp [Apart]) (gauge_exact (f := two) hW (.inr rfl) (by simp [Apart]) (fun e he => (df e he).zero _ (List.mem_map_of_mem m)) he
    (show [expert] ⊆ _ by simp) (l.imp_right (·.1)) rfl (r _ (by rcases List.mem_pair.1 m with rfl | rfl <;> simp [Sized.ranges, Sized.halfRanges]))) (w2 ▸ s2.1) (l.imp_right fun k => ⟨k.1, ?_⟩)
  rw [w2]; rcases List.mem_pair.1 m with rfl | rfl
  exacts [k.2 "gate" (.head _) _ (Nat.lt_succ_of_le (he member)), k.2 "up" (.tail _ (.head _)) _ (Nat.lt_succ_of_le (he member))]
end
abbrev KB (i : ℕ) := Sized.under (Sized.whole i) 1
abbrev KA (i : ℕ) := Sized.under (Sized.whole i) (awake i)
abbrev KE (i : ℕ) := Sized.under Sized.part (Sized.switch i "experts")
abbrev KP := Sized.under Sized.part 1
/-- Only the rooms "output" and "floor" read the cells. They are filled last, so that the other rules are closed terms. -/
@[reducible] def d0 : Dial := ⟨some ⟨0, 0, [], [], [], [], [], 0, [], [], false⟩⟩
abbrev lateKeys : List String := ["output", "floor"]
variable [ρ : Reach]
section
attribute [local instance] Sized.rooms
def copyRoom (i : ℕ) (key : String) (us : List Var) (n : ℕ) (more : Ex) : Room := ⟨key ++ "/copy", us, n, Ints.weight i ("words/" ++ key) (each us) + more⟩
def copies (i : ℕ) : List (Masks × Room) := [(KB i, copyRoom i "q" [gA, hA, cA] 3 0), (KB i, copyRoom i "k" [hA, cA] 3 0), (KB i, copyRoom i "silu" [dense, three, planeAxis] 4 (pow2 24)), (KP, copyRoom i "routed_silu" [Sized.group, three, planeAxis] 4 (pow2 24))]
def more (i : ℕ) : List (Masks × Room) := (blockRooms i).map (KA i, ·) ++ (routedCaps i).map (KE i, ·) ++ [(KP, sw (awake i) (Sized.siluRoom i "routed_" Sized.group))] ++
  (halfRooms i "routed_" Sized.group).map (KP, sw (Sized.switch i "experts") ·) ++ copies i
def xs (i : ℕ) : List (Masks × Room) := ((@bounds _ d0 i _).filter (·.key ∉ lateKeys)).map (KB i, sw (awake i) ·) ++ if i = 0 then [] else more i
def others (i : ℕ) : Rules := .all ((Sized.singles i).map (told i) ++ (Sized.ranges i).map (·.rules i) ++
  if i = 0 then [] else [(KA i).rules {zero := curveZeros i "" dense}, (KE i).rules {zero := curveZeros i "routed_" Sized.group}, {zero := [0], within := Sized.heads.map (·.limbs i)}])
def R0 (i : ℕ) : Rules := let _ := d0; let R := onceAt i; { R with zero := if Reach.long then (R.zero.set 21 0).set 27 0 else R.zero.set 26 0, within := R.within.filter (·.1.key ∉ lateKeys) }
def keys : List String := (xs 0 ++ xs 1).map (·.2.key)
theorem splits_one : splits keys 1 (R0 1) (xs 1) (others 1) := by obtain ⟨_ | _⟩ := ρ <;> decide +kernel
theorem R0_eq (j) : R0 (j + 1) = Allow.Layers.rules j (R0 1) := by obtain ⟨_ | _⟩ := ρ <;> computes
theorem splits_ok {n} : ∀ i < n, splits keys i (R0 i) (xs i) (others i) ∧ (R0 i).bits.isEmpty ∧ (R0 i).names.all (·.key ∉ lateKeys) := by
  rintro (_ | j) -
  · obtain ⟨_ | _⟩ := ρ <;> decide +kernel
  · have a := splits_one; have b := R0_eq j
    obtain ⟨_ | _⟩ := ρ <;> exact ⟨Allow.Layers.dense_splits a (by computes) (by computes) b (by computes), by computes, by computes⟩
theorem defs_ok {n} : ∀ i < n, Allow.DenseRooms.sub ((KA (i + 1)).rules (blockDefs (i + 1))) (defRules (i + 1) (R0 (i + 1))) ∧ Allow.DenseRooms.sub ((KE (i + 1)).rules (routedDefs (i + 1))) (defRules (i + 1) (R0 (i + 1))) := fun j _ => by
  have e : defRules (j + 1) (R0 (j + 1)) = Allow.Layers.rules j (defRules 1 (R0 1)) := by obtain ⟨_ | _⟩ := ρ <;> computes
  obtain ⟨_ | _⟩ := ρ <;> exact ⟨Allow.Layers.dense_sub (R := (KA 1).rules (blockDefs 1)) (by decide +kernel) (by computes) e,
    Allow.Layers.dense_sub (R := (KE 1).rules (routedDefs 1)) (by decide +kernel) (by computes) e⟩
def out (s : ℤ) (i : ℕ) : Room := atMost "output" [gA, hA] (Ints.weight i "words/o" (each [gA, hA]) + .num s + 1) (wordOf i "words/peak" * pow2 (26 + Reach.more)) (41 + Reach.more)
def late (s top : ℤ) (i : ℕ) : List Room := floors i "words/o" [gA, hA] top ++ [out s i]
theorem within_ok {n} : ∀ i < n, let _ := d0; ∀ x ∈ (onceAt i).within, x ∈ (R0 i).within ∨ i ≠ 0 ∧ x ∈ (late 0 0 i).flatMap fun q => (q.rules i).within := by
  let _ := d0
  rintro (_ | j) -
  · exact fun x m => .inl ((by obtain ⟨_ | _⟩ := ρ <;> computes : (onceAt 0).within = (R0 0).within) ▸ m)
  intro _ x m
  by_cases k : x.1.key ∈ lateKeys
  · exact .inr ⟨nofun, (by clear * -; obtain ⟨_ | _⟩ := ρ <;> computes : (onceAt (j + 1)).within.filter (·.1.key ∈ lateKeys) = (late 0 0 (j + 1)).flatMap fun q => (q.rules (j + 1)).within) ▸
      List.mem_filter.2 ⟨m, decide_eq_true k⟩⟩
  · exact .inl (List.mem_filter.2 ⟨m, decide_eq_true k⟩)
end
theorem range_rules {r : Range} (z : r.limbs = 0) (h : r.Holds (U.weights i)) : (r.rules i).Hold U := fun e he => by
  simp only [Range.rules, z, if_true]; exact ⟨nofun, nofun, List.forall_mem_singleton.2 (by rw [vals_each]; exact h _ (Ok.tops he _))⟩
variable [Menu.Depth]
attribute [local irreducible] Mask.live
theorem own_ranges {C w} (O : Own layers C w) (hi : i < layers + 1) : Singles (w i) i ∧ ∀ r ∈ @Sized.ranges _ i Sized.rooms, r.Holds (w i) := by
  rcases i with _ | i
  · exact ⟨O.1.1 0 (by omega), angles_iff.2 O.1.2.2.1⟩
  · have l := O.1.2.1 i (by omega)
    exact ⟨List.forall_mem_append.2 ⟨O.1.1 _ (by omega), l.1.1⟩, ranges_iff.2 ⟨l.1.2, l.2⟩⟩
theorem asleep [Dial] (T : Sized.family.Tidy U.weights) (hi : i ≤ layers) : (∀ e, (awake i).val U e = 0) ∨ Sized.family.on i U.weights (Sized.family.lead i) = 1 :=
  (T.lead i hi).imp (fun z e => (val_awake e).trans z) (·.1)
theorem bounds_good [d : Dial] {C} (tb : turnBits = 24) (s : IsSpare C Llama.spare crest) (sp : 0 ≤ Llama.spare) (top : 0 ≤ crest) (hW : Based boundData U) (T : Sized.family.Tidy U.weights) (O : Own layers C U.weights) (hi : i < layers + 1) :
    ∀ q ∈ @bounds _ d i Sized.rooms, Allow.DenseRooms.Good (KB i) (sw (awake i) q) U := fun q m => by
  have hl : i ≤ layers := by omega
  rcases asleep T hl with z | up; · exact .zero z
  have S := (own_ranges O hi).1; have wd := T.words; simp only [Menu.numbers, List.forall_mem_cons, String.reduceAppend] at wd
  refine good_sw (fun e => (val_awake e).trans up) (good_list (whole_lives T hl up 1) (natural_rooms (shape i U.weights) i).1 (by clear * -; obtain ⟨_ | _⟩ := ρ <;> cases i <;> computes) (fun e he => ?_) q m)
  rcases i with _ | i; · exact start_to (Z := shape 0 U.weights) S (O.2.1 up) wd.2.2.1 he
  have z := sizes_of T hl up; have l := O.1.2.1 i (by omega); have ok := shape_ok (i + 1) U.weights
  have P := O.2.2 i (by omega) up; rw [z.2] at P; let _ := shape (i + 1) U.weights; replace P := (layer_iff z.1 s).1 P
  exact all_bounds.2 ⟨silu_to rfl he (P.own _ (he dense)).1, plain_to tb sp S z.1 ok (live_le _ _) P.plain l.1 l.2.1 l.2.2 wd.1.1 wd.2.1.1 wd.2.2.1.1 he,
    floor_to top he (P.plain.heads _ (he gA) _ (he hA)).2.2.2.2
      (l.1.2.2 ("o", 44, [16, 32]) (by simp) _ (.cons (Nat.lt_of_le_of_lt (he gA) ok.2.1) (.cons (Nat.lt_of_le_of_lt (he hA) ok.2.2.1) .nil))).2,
    (activation_to hW rfl he (P.own _ (he dense)).2.1 l.2.1 (Nat.lt_of_le_of_lt (he dense) ok.2.2.2.1)).1⟩
noncomputable def allRoots (w : Tensors) : Tensors := fun i => @rootsOf (shape i w) (w i)
theorem more_good [d : Dial] {C w} (s : IsSpare C Llama.spare crest) (rd : Ready w (allRoots w) (layers + 1) R0 U) (T : Sized.family.Tidy w) (O : Own layers C w) (hi : i < layers) :
    (∀ x ∈ more (i + 1), Allow.DenseRooms.Good x.1 x.2 U) ∧ ((KA (i + 1)).rules {zero := curveZeros (i + 1) "" (@dense Sized.rooms)}).Hold U ∧ ((KE (i + 1)).rules {zero := curveZeros (i + 1) "routed_" (@Sized.group Sized.rooms)}).Hold U := by
  obtain rfl := rd.weights
  have hW := rd.based; have hl : i + 1 ≤ layers := by omega
  have h0 := Nat.add_one_ne_zero i; have hi' : i + 1 < layers + 1 := by omega
  obtain ⟨S, r⟩ := own_ranges O hi'; have ok := shape_ok (i + 1) U.weights; have r' := ranges_at (Z := shape (i + 1) U.weights) ok r; have l := O.1.2.1 i hi
  have P (up : U.weights (i + 1) "mask/ints/block" [0] = 1) : @LayerOk _ (shape (i + 1) U.weights) U.weights (i + 1) Llama.spare crest (groupMask.live U.weights) := by
    have z := sizes_of T hl up; have P := O.2.2 i hi up; rw [z.2] at P; exact (layer_iff (Z := shape (i + 1) U.weights) z.1 s).1 P
  have nat (Z : Shape) : let s ms x := (Sized.under ms 0).sized (Z.top x)
      (@blockRooms (i + 1) Sized.rooms).map (.to (s (Sized.whole (i + 1)) Z.n)) = blockRooms (i + 1) ∧ (@blockDefs (i + 1) Sized.rooms).to (s (Sized.whole (i + 1)) Z.n) = blockDefs (i + 1) ∧
      (@routedCaps (i + 1) Sized.rooms).map (.to (s Sized.part Z.r)) = routedCaps (i + 1) ∧ (@routedDefs (i + 1) Sized.rooms).to (s Sized.part Z.r) = routedDefs (i + 1) ∧
      [Sized.siluRoom (i + 1) "routed_" (@Sized.group Sized.rooms)].map (.to (s Sized.part Z.r)) = [Sized.siluRoom (i + 1) "routed_" Sized.group] := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> computes
  replace nat := nat (shape (i + 1) U.weights)
  have A : (∀ q ∈ @blockRooms (i + 1) Sized.rooms, Allow.DenseRooms.Good (KA (i + 1)) q U) ∧ ((KA (i + 1)).rules {zero := curveZeros (i + 1) "" (@dense Sized.rooms)}).Hold U := by
    rcases asleep T hl with z | up; · exact ⟨fun _ _ => .off z, zeros_off (fun e _ => z e) (by computes)⟩
    have L := whole_lives T hl up (awake (i + 1)); have on' (e) (_ : Ok e) := (val_awake (W := U) e).trans up; have P := P up
    have df := Masks.hold L on' (R := @blockDefs (i + 1) Sized.rooms) (by computes) (hold_sub (defs_ok i hi).1 (rd.defs _ hi'))
    exact ⟨good_list L nat.1 (by computes) fun e he => block_to (Z := shape (i + 1) U.weights) hW S P r' (nat.2.1 ▸ df) (fun k m l b => rd.root hi' m b) he,
      zeros_back L on' (natural_rooms (shape (i + 1) U.weights) i).2.2.1 (by computes) (by computes) fun e he => let _ := shape (i + 1) U.weights
        (activation_to hW rfl he (P.own _ (he dense)).2.1 l.2.1 (Nat.lt_of_le_of_lt (he dense) ok.2.2.2.1)).2⟩
  have E : (∀ q ∈ @routedCaps (i + 1) Sized.rooms, Allow.DenseRooms.Good (KE (i + 1)) q U) ∧ (∀ q ∈ halfRooms (i + 1) "routed_" (@Sized.group Sized.rooms), Allow.DenseRooms.Good KP (sw (Sized.switch (i + 1) "experts") q) U) ∧
      ((KE (i + 1)).rules {zero := curveZeros (i + 1) "routed_" (@Sized.group Sized.rooms)}).Hold U := by
    have kd := Sized.kind T hl h0; dsimp only at kd
    rcases kd.2.2.1 with z | x
    · have z e := (val_switch (W := U) "experts" e).trans z
      exact ⟨fun _ _ => .off z, fun _ _ => .zero z, zeros_off (fun e _ => z e) (by computes)⟩
    have P := P (show Sized.family.on (i + 1) U.weights "block" = 1 by omega); have L := part_lives T hl h0 x; have on' e := (val_switch (W := U) "experts" e).trans x
    have pos : 0 < groupMask.live U.weights := T.needs i hl ("experts", groupMask) (by simp [Sized.family]) x
    have df := Masks.hold (L _) (fun e _ => on' e) (R := @routedDefs (i + 1) Sized.rooms) (by computes) (hold_sub (defs_ok i hi).2 (rd.defs _ hi'))
    have nr := (natural_rooms (shape (i + 1) U.weights) (i + 1)).2.2.2
    let _ := shape (i + 1) U.weights
    have Q {e} (he : Ok e) := (P.routed (e Sized.group) (by have : e Sized.group ≤ groupMask.live U.weights - 1 := he Sized.group; omega)).2 x
    have act {e} (he : Ok e) := activation_to (g := Sized.group) hW rfl he (Q he).1 l.2.2 (Nat.lt_of_le_of_lt (he Sized.group) ok.2.2.2.2)
    refine ⟨good_list (L _) nat.2.2.1 (by computes) fun e he => routed_to hW S r' (nat.2.2.2.1 ▸ df) he ?_, fun q m => good_sw on' (good_list (L 1) nr.2 (by computes) (fun e he => (act he).1) q m),
      zeros_back (L _) (fun e _ => on' e) nr.1 (by computes) (by computes) fun e he => (act he).2⟩
    have lt : e expert < 512 := Nat.lt_succ_of_le (he expert)
    have b := (O.1.2.2.2 _ lt).trans ((T.masks 0 (Nat.zero_le _) expertMask (by simp [Sized.family])).2 (e expert % 64) (show _ ≤ 63 by omega))
    split_ifs at b; exacts [.inr ⟨b, (Q he).2 _ lt b⟩, .inl b]
  refine ⟨?_, A.2, E.2.2⟩
  simp only [more, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton]
  refine ⟨⟨⟨⟨A.1, E.1⟩, ?_⟩, E.2.1⟩, ?_⟩
  · rcases asleep T hl with z | up; · exact .zero z
    refine good_sw (fun e => (val_awake e).trans up) ?_
    rcases Nat.eq_zero_or_pos (groupMask.live U.weights) with z | pos
    · exact good_dead (v := @Sized.group Sized.rooms) (m := (groupMask.axis, groupMask.name)) (of_decide_eq_true (by computes)) rfl fun j hj =>
        ((T.masks 0 (Nat.zero_le _) groupMask (by simp [Sized.family])).2 j hj).trans (if_neg (by omega))
    · let _ := shape (i + 1) U.weights
      exact good_list (part_alive (i := i + 1) T pos 1) nat.2.2.2.2 (by computes) (fun e he => List.forall_mem_singleton.2
        (silu_to rfl he ((P up).routed (e Sized.group) (by have : e Sized.group ≤ groupMask.live U.weights - 1 := he Sized.group; omega)).1)) _ (.head _)
  · have k (K key us m x lo hi) (s : Masks.sums K (copyRoom (i + 1) key us m x).a = (copyRoom (i + 1) key us m x).a) (v : ∀ e, Ex.val U x e = -lo) (b : hi - lo < 128 ^ m)
        (p : (⟨"words/" ++ key, us, lo, hi, 0⟩ : Range) ∈ @Sized.ranges _ (i + 1) Sized.rooms) : Allow.DenseRooms.Good K (copyRoom (i + 1) key us m x) U := fun e he => .inr <| by
      have := r _ p _ (Ok.tops he us); rw [s]; values [copyRoom, v] at this ⊢; omega
    simp only [copies, List.forall_mem_cons]
    exact ⟨k _ _ _ _ _ 0 65535 rfl (fun _ => rfl) (by norm_num) (by simp [Sized.ranges]), k _ _ _ _ _ 0 65535 rfl (fun _ => rfl) (by norm_num) (by simp [Sized.ranges]),
      k _ _ _ _ _ (-2 ^ 24) (2 ^ 24 - 1) rfl (fun _ => rfl) (by norm_num) (by simp [Sized.ranges, Sized.halfRanges]), k _ _ _ _ _ (-2 ^ 24) (2 ^ 24 - 1) rfl (fun _ => rfl) (by norm_num) (by simp [Sized.ranges, Sized.halfRanges]), nofun⟩
theorem own_to (c : Cells) {w C} : let _ : Dial := ⟨some c⟩; IsSpare C Llama.spare crest → 0 ≤ Llama.spare → 0 ≤ crest → (∀ i k l, 2 * |w i k l| < prime) → Sized.family.Tidy w → Own layers C w → Sized.family.Format w := by
  intro d s sp top small T O
  have same (i) : (@bounds _ d0 i Sized.rooms).filter (·.key ∉ lateKeys) = (@bounds _ ⟨some c⟩ i Sized.rooms).filter (·.key ∉ lateKeys) := by
    clear * -; obtain ⟨_ | _⟩ := ρ <;> cases i <;> computes
  obtain ⟨W, b, rfl, h⟩ := passes (n := layers + 1) (root := allRoots w) small (fun i hi => (splits_ok i hi).1) fun U rd i hi => by
    have M i hi := more_good (i := i) s rd T O hi
    obtain rfl := rd.weights
    obtain ⟨S, r⟩ := own_ranges O hi
    refine ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun q m => bounds_good (d := d) rfl s sp top rd.based T O hi q (List.mem_of_mem_filter (same i ▸ m)), ?_⟩,
      .all (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun q m => (told_iff rd.based (singles_le q m)).2 (S q m), List.forall_mem_map.2 fun x m => range_rules ?_ (r x m)⟩, ?_⟩)⟩
    · rcases i with _ | i; exacts [nofun, (M i (by omega)).1]
    · exact of_decide_eq_true (List.all_eq_true.1 (by cases i <;> computes : (@Sized.ranges _ i Sized.rooms).all (·.limbs = 0) = true) x m)
    · rcases i with _ | i; · nofun
      have M := (M i (by omega)).2
      refine List.forall_mem_cons.2 ⟨M.1, List.forall_mem_cons.2 ⟨M.2, List.forall_mem_singleton.2 fun e he => ⟨List.forall_mem_singleton.2 (dvd_zero _), nofun, List.forall_mem_map.2 fun Q m => ?_⟩⟩⟩
      simp only [Heads.limbs]; rw [rd.roots _ hi _ (by rcases List.mem_pair.1 m with rfl | rfl <;> simp)]; omega
  obtain ⟨U, b', eq, H⟩ := fill (keys := lateKeys) (xs := fun i => if i = 0 then [] else (late Llama.spare crest i).map (KB i, sw (awake i) ·)) (n := layers + 1) b (by simp [boundData])
    (fun i hi => by generalize Llama.spare = x; generalize crest = y; obtain h65 : i < 65 := hi.trans_le (Nat.succ_le_succ Menu.layers_le.2); clear * - h65; obtain ⟨_ | _⟩ := ρ <;> interval_cases i <;> computes) fun U b' eq i hi => by
      have ww : U.weights = W.weights := funext₂ fun _ _ => eq _ (by simp)
      rcases i with _ | i; · nofun
      refine List.forall_mem_map.2 fun q m => bounds_good (d := d) rfl s sp top b' (ww ▸ T) (ww ▸ O) hi _ (List.mem_of_mem_filter (p := (·.key ∈ lateKeys)) ?_)
      rwa [(by clear * -; obtain ⟨_ | _⟩ := ρ <;> computes : (@bounds _ d (i + 1) Sized.rooms).filter (·.key ∈ lateKeys) = late Llama.spare crest (i + 1))]
  have ww : U.weights = W.weights := funext₂ fun _ _ => eq _ (by simp)
  refine ⟨U, b', ww, .all (List.forall_mem_cons.2 ⟨fun e he => ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩, List.forall_mem_map.2 fun i m e he => ?_⟩)⟩
  · have x : e anyCard ≤ 7 := he _; have y : e ofCard ≤ 63 := he _
    have v : (Ix.on [anyCard, ofCard]).val e = 64 * e anyCard + e ofCard := by simp [Ix.val, radix, Aff.val, volume, tops, num]
    have k := O.1.2.2.2 (64 * e anyCard + e ofCard) (by omega); rw [show (64 * e anyCard + e ofCard) % 64 = e ofCard by omega, ← ww] at k
    have u : expertMask.on.val U e = U.weights 0 "mask/expert0*" [e ofCard] := congrArg (U _) (by simp [expertMask])
    values [v, k, u, sub_self]; exact dvd_zero _
  · have hi : i < layers + 1 := by have := List.mem_range.1 m; omega
    have k := ((h.of_all (List.mem_map_of_mem (List.mem_range.2 hi))).congr (List.isEmpty_iff.1 (splits_ok i hi).2.1) fun x m => eq x fun p =>
      of_decide_eq_true (List.all_eq_true.1 (splits_ok i hi).2.2 x m) p.2) e he
    have rest : (onceAt i).bits = [] ∧ (onceAt i).within = (let _ := d0; onceAt i).within := by clear * -; obtain ⟨_ | _⟩ := ρ <;> cases i <;> constructor <;> computes
    rcases i with _ | i
    · exact ⟨fun a m => k.zero a ((by clear * -; obtain ⟨_ | _⟩ := ρ <;> computes : (onceAt 0).zero = (R0 0).zero) ▸ m), by rw [rest.1]; nofun, fun x m => k.within x ((within_ok 0 hi x (rest.2 ▸ m)).resolve_right (·.1 rfl))⟩
    have o q (m : q ∈ late Llama.spare crest (i + 1)) := H _ hi _ (List.mem_map_of_mem m) e he
    refine ⟨fun a m => ?_, by rw [rest.1]; nofun, fun x m => (within_ok _ hi x (rest.2 ▸ m)).elim (k.within x) fun p => ?_⟩
    · let z q := (rulesOf (i + 1) (KB (i + 1), sw (awake (i + 1)) q)).zero.headD 0
      have oz q m : prime ∣ (z q).val U e := (o q m).zero _ (.head _)
      have last : out Llama.spare (i + 1) ∈ late Llama.spare crest (i + 1) := List.mem_append_right _ (.head _)
      let first := (late Llama.spare crest (i + 1)).headD (out 0 0)
      rw [(by clear * -; obtain ⟨_ | _⟩ := ρ <;> computes : (onceAt (i + 1)).zero =
        if Reach.long then ((R0 (i + 1)).zero.set 21 (z first)).set 27 (z (out Llama.spare (i + 1))) else (R0 (i + 1)).zero.set 26 (z (out Llama.spare (i + 1))))] at m
      split at m <;> rcases List.mem_or_eq_of_mem_set m with m | rfl
      · rcases List.mem_or_eq_of_mem_set m with m | rfl; · exact k.zero a m
        exact oz _ (by simp only [first, late, floors, if_pos ‹Reach.long = true›]; exact .head _)
      exacts [oz _ last, k.zero a m, oz _ last]
    · rw [(by clear * -; obtain ⟨_ | _⟩ := ρ <;> computes : ((late 0 0 (i + 1)).flatMap fun q => (q.rules (i + 1)).within) = (late Llama.spare crest (i + 1)).flatMap fun q => (q.rules (i + 1)).within)] at p
      obtain ⟨q, m, p⟩ := List.mem_flatMap.1 p.2
      exact (o q m).within x p
end Allow.DenseEq
