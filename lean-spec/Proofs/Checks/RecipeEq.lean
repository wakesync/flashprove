-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.ChosenEq
import Proofs.Standard.Oracle
open Statements Finset
open KL (Ef Gf)
noncomputable section
namespace Check
variable [KL.Big modulus]
theorem cube_id {F : Type} [CommRing F] (σ : Arrays F) (ts e ks κ) : sumOverCube σ ts e ks κ = KL.cube ks (KL.sumT σ e ts) κ :=
  cube_map (RingHom.id F) (fun _ _ => rfl) ts e ks κ κ fun _ _ => rfl
theorem value_id {F : Type} [CommRing F] (σ : Arrays F) (κ ts) : valueOfTerms σ κ ts 0 = KL.sumT σ (fun _ => 0) ts κ := cube_id σ ts 0 [] κ
theorem vanishes_iff (σ : Arrays Scalar) (c : KL.Claim) : Vanishes σ c ↔ c.Holds σ 0 0 := by
  simp only [Vanishes, cube_id]
  exact ⟨fun h e ok κ _ => h (fun v => e ⟨v.top, v.name⟩) (fun _ => ok _) κ, fun h e ok κ => h _ (fun _ => ok _) κ nofun⟩
theorem determined_eq (σ : Arrays Scalar) (g : KL.Ghost) : determinedOf σ g = g.val σ := by
  have := computed_all σ g
  cases g
  case sum | sumG | exp | residue | digits | bits | inverse => exact this rfl
  all_goals clear this
  case value => exact binary_eq ..
  case chart => exact best_eq ..
  case folded => exact folded_eq ..
  case hot => exact within_clip fun _ _ => by congr
  case below => exact within_clip fun _ _ => by congr
  case carries => exact within_clip fun _ _ => rfl
  case quotient => refine within_clip fun _ _ => ?_; simp only [value_id, ints_eq]; rfl
  case such i s cs =>
    have w (x : List ℕ → Scalar) : within s x = KL.clip s x := within_clip fun _ _ => rfl
    show within s _ = _; simp only [w, vanishes_iff]; rfl
  case tally s parts j top w =>
    refine within_clip fun l _ => ?_
    show ((multiplicities (fun i => KL.limbRow w (σ i)) parts j l.dropLast (l.getLastD 0) : ℕ) : Scalar) = _
    generalize l.getLastD 0 = v
    simp only [multiplicities, KL.countRows, KL.rowBag, boxes, List.count_eq_countP]
    by_cases h : ∃ u < v, KL.limbRow w (σ j) [u] = KL.limbRow w (σ j) [v]
    · rw [if_pos h, if_neg (by simpa using h)]; simp
    · rw [if_neg h, if_pos (by simpa using h)]; congr 2; funext x; rw [Bool.eq_iff_iff]; simp
theorem drop_past {F : Type} [CommRing F] (τ : Arrays F) {now k rest ts} (c : KL.closedIn now [] (k :: rest) ts) (x) :
    KL.cube rest (KL.sumT τ (fun _ => 0) ts) (Function.update (KL.coinsAt τ) k x) = KL.cube rest (KL.sumT τ (fun _ => 0) ts) (Function.update (KL.past τ now) k x) := by
  refine KL.cube_sumT_congr _ _ (fun _ _ => rfl) (fun j m out => ?_) fun _ _ _ _ => rfl
  by_cases e : j = k
  · simp [e]
  · simp only [Function.update_of_ne e]; exact (if_pos ((c.1 j m).resolve_right (by simp [e, out]))).symm
theorem round_map {F K : Type} [CommRing F] [CommRing K] (ψ : F →+* K) (bij : Function.Bijective ψ) {D} {ε : K → F} (back : ∀ a, ψ (ε a) = a)
    {τ τ'} (h : ∀ i l, ψ (τ i l) = τ' i l) {now k rest ts} (c : KL.closedIn now [] (k :: rest) ts) (l) :
    ψ (roundPolynomial ε τ (fun k i => τ k.2 [i]) k rest ts D l) =
      KL.coefsOf D (fun x => KL.cube rest (KL.sumT τ' (fun _ => 0) ts) (Function.update (KL.past τ' now) k fun _ => x)) (l.headD 0) := by
  refine coef_map ψ bij back (fun x => ?_) _
  rw [← drop_past τ' c]
  exact cube_map ψ h _ _ _ _ _ fun j i => by by_cases e : j = k <;> simp [e, h, KL.coinsAt]
theorem poly_eq (σ : Arrays Scalar) (a n x) : ψE (∑ k ∈ range n, binaryView σ (8 * a + 1) [k / 2, k % 2] * x ^ k) = KL.foldE (σ a) n (ψE x) := by
  simp only [map_sum, map_mul, map_pow, view_eq, KL.view_word]; rfl
theorem poly_from (σ : Arrays Scalar) (a s n x) : ψE (∑ k ∈ Ico s n, binaryView σ (8 * a + 1) [k / 2, k % 2] * x ^ k) = KL.foldFrom s (σ a) n (ψE x) := by
  simp only [map_sum, map_mul, map_pow, view_eq, KL.view_word, KL.foldFrom, KL.Fold.evK, KL.Fold.past, apply_ite Ef.ofB, Ef.ofB_zero, ite_mul, zero_mul]
  rw [← sum_filter]; exact sum_congr (by ext; simp; omega) fun _ _ => rfl
theorem fold_point (i j) : KL.Bin.x ^ j * KL.Bin.point (2 ^ 31 + i % 2 ^ 31) = Ef.ofB (KL.Fold.pt i j) := by
  let φ : HashCore.Bf →+* Ef := Ef.ofBHom
  show _ = φ _
  rw [KL.Fold.pt, KL.Fold.cp_eq, map_mul, map_pow, map_sum]
  refine congrArg₂ _ rfl (sum_congr rfl fun k m => ?_)
  rw [apply_ite φ, map_zero]; refine if_congr ?_ rfl rfl
  rcases Nat.lt_succ_iff_lt_or_eq.1 (mem_range.1 m) with lt | rfl
  · rw [Nat.testBit_two_pow_add_gt lt, Nat.testBit_mod_two_pow]; simp [lt, lt.ne]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_mod_two_pow]; simp
theorem masked_sum {F : Type} [CommRing F] (τ : Arrays F) (κ m e) : KL.sumT τ (fun _ => 0) (KL.masked m e) κ = τ (8 * m) [e.1] * KL.sumT τ (fun _ => 0) e.2.1 κ + KL.sumT τ (fun _ => 0) e.2.2 κ := by
  rw [KL.masked, KL.sumT_append]; congr 1
  simp only [KL.sumT, List.map_map, ← List.sum_map_mul_left]
  refine congrArg _ (List.map_congr_left fun t _ => ?_)
  rw [Function.comp_apply, KL.Term.val_times' _ _ _ (by simp [KL.num, KL.Aff.vars])]; simp [KL.Head.val, KL.num, KL.Aff.val]
theorem storeE1 {n a b} (h : ∀ l, KL.In l [n, 1] → ψE (a l.dropLast) = b l.dropLast) : wordsOf binaryElement [⟨n, 0⟩] a = KL.Bin.store [n, KL.extTop] b := storeE [⟨n, 0⟩] a b h
theorem storeG1 {n a b} (h : ∀ l, KL.In l [n, 1] → ψG (a l.dropLast) = b l.dropLast) : wordsOf thirdElement [⟨n, 0⟩] a = KL.storeG [n, 1] b := storeG' [⟨n, 0⟩] a b h
variable {slots size : ℕ} (t : KL.Tape modulus slots size)
set_option maxHeartbeats 800000 in
theorem recipe_eq (ω σ : Arrays Scalar) (κ) (how : KL.How) {now} (ok : how.ok now slots size ∨ ∃ v ts, how = .body v [] ts) :
    recipeFor size how ω (tapeOf t) (σ, κ) = how.val ω (KL.tapeLeaf t) σ κ := by
  have body (v ks ts) : recipeOf (.body v ks ts) ω (tapeOf t) (σ, κ) = KL.bodyVal σ κ v ks ts := within_clip fun l _ => by
    rw [cube_id]; rfl
  obtain ok | ⟨v, ts, rfl⟩ := ok; swap; · exact body ..
  cases how
  case witness => rfl
  case ghost g => exact determined_eq σ g
  case random s shape => exact array_eq t (of_decide_eq_true ok).2 s
  case words s shape => exact Eq.trans (within_clip fun l _ => by rw [flat_eq]) (words_eq t (of_decide_eq_true ok).2.2 s shape).symm
  case scalars s top =>
    refine within_clip fun l _ => ?_
    rw [← array_eq t (show KL.volume [] ≤ size from (of_decide_eq_true ok).2)]; simp [RandomTape.array, within, flatIndex]
  case longs s top n => exact within_clip fun l _ => by rw [tapeNumber_eq t (of_decide_eq_true ok).2.2, pow_mul]
  case lateMasks => exact within_clip fun l _ => by rw [tapeNumber_eq t (of_decide_eq_true ok).2.2]; rfl
  case fairFlag => funext l; dsimp only [recipeFor, recipeOf, KL.How.val]; exact @if_congr _ _ _ (_) (_) _ _ _ _ (and_congr Iff.rfl (forall₂_congr fun j _ => by rw [tapeNumber_eq t (of_decide_eq_true ok).2.2])) rfl rfl
  case elems s top =>
    refine within_clip ?_; rintro _ (_ | ⟨_, _ | ⟨le, ⟨⟩⟩⟩); rename_i i _ j
    have a := cell_lt t (s + i) 0; have b := cell_lt t (s + i) 1
    rw [words_eq t (of_decide_eq_true ok).2.2, KL.clip, if_pos (by simpa [KL.extTop] using le)]; refine congrArg Nat.cast ?_
    interval_cases j <;> simp [RandomTape.number, sum_range_succ, KL.flat, KL.volume] <;> omega
  case pairs s top =>
    refine within_clip ?_; rintro _ (_ | ⟨_, _ | ⟨le, ⟨⟩⟩⟩); rename_i i _ j
    have a := cell_lt t (s + i) 0; have b := cell_lt t (s + i) 1
    refine congrArg (fun n : ℕ => ((n / 2 ^ (64 * j) % 2 ^ 64 : ℕ) : Scalar)) ?_
    show (tapeOf t).number (s + i) 127 = (Gf.ofWords (KL.wordsOf (KL.tapeLeaf t (s + i)) [1] [0]).val (KL.wordsOf (KL.tapeLeaf t (s + i)) [1] [1]).val).toNat
    rw [word_at t (of_decide_eq_true ok).2.2 _ (by omega), word_at t (of_decide_eq_true ok).2.2 _ le_rfl, Gf.ofWords, Gf.toNat_ofNat]; simp [RandomTape.number, sum_range_succ]; omega
  case body => exact body ..
  case low v ts =>
    refine (lowE v _ (KL.bodyVal (KL.Bin.view σ) 0 v [] ts) fun l => ?_).trans (by rw [show v.map (·.top) = _ from tops_eq v]; rfl)
    refine (defined_eq ψE _ _ v ts l).trans ?_; simp only [view_eq, Pi.zero_apply, map_zero]; rfl
  case stack => exact within_clip fun l _ => value_id ..
  case extStack => dsimp only [recipeFor, recipeOf, KL.How.val]; exact storeE1 fun l _ => value_map ψE (view_eq σ) _
  case lateStack q _ es => exact within_clip fun l _ => congrArg (fun x : ZMod (KL.oddPart (σ q [0])) => (x.val : Scalar)) (value_map (RingHom.id _) (congrFun₂ (ints_eq σ _)) _)
  case coefs => funext l; simp only [recipeFor, recipeOf, roundPolynomial, cube_id]; rw [coefficients_eq_old]; rfl
  case extCoefs => dsimp only [recipeFor, recipeOf, KL.How.val]; exact storeE1 fun l m => round_map ψE ψE_bij coef_back (view_eq σ) (of_decide_eq_true ok).1 _
  case thirdCoefs => dsimp only [recipeFor, recipeOf, KL.How.val]; exact storeG1 fun l m => round_map ψG ψG_bij (fun a => (ψG_el _).trans (Gf.ofNat_toNat a)) (viewG_eq σ) (of_decide_eq_true ok).1 _
  case lateCoefs => funext l; simp only [recipeFor, recipeOf, roundPolynomial, cube_id, KL.How.val, ← drop_past _ (of_decide_eq_true ok).1, ints_eq]; rw [coefficients_eq_old]; rfl
  case extCube n ks rest ts D =>
    obtain ⟨closed, apart, small, each⟩ := of_decide_eq_true ok
    obtain ⟨a, b, off⟩ := List.nodup_append.1 apart
    have spec := Classical.epsilon_spec (KL.cube_poly (σ := 0) (e := fun _ => 0) (D := D) (KL.Bin.point_inj.mono fun i m => show i < _ by have := mem_range.1 m; omega) _ ks a
      (fun k m ρ => ⟨KL.cp_cube_first (σ := KL.Bin.view σ) (fun t x => (each k m t x).2) rest fun _ => 0, KL.small_cube (fun t x => (each k m t x).1) _ _ fun x => off k m k x rfl⟩) (KL.past (KL.Bin.view σ) n))
    dsimp only [recipeFor, recipeOf, KL.How.val]; refine storeE1 ?_; rintro _ (_ | ⟨le, _ | ⟨_, ⟨⟩⟩⟩)
    refine joint_of ψE ψE_bij _ (injE (by omega)) _ ks a _ _ (fun x same => ?_) _ (Nat.lt_of_le_sub_one (by positivity) le)
    simp only [← mono_eq]
    refine (cube_map ψE (view_eq σ) _ _ _ _ _ fun _ _ => rfl).trans (Eq.trans ?_ (spec _))
    refine KL.cube_sumT_congr _ _ (fun _ _ => rfl) (fun k m out => ?_) fun _ _ _ _ => rfl
    split; · rfl
    rename_i no; rw [KL.past, if_pos ((closed.1 k m).resolve_right (by simp [no, out])), same k no]; exact funext fun _ => view_eq ..
  case thirdStack n m es =>
    dsimp only [recipeFor, recipeOf, KL.How.val]; refine storeG1 fun l _ => ?_
    generalize l.dropLast.headD 0 = i
    by_cases lt : i < es.length
    · rw [if_pos lt, List.getD_eq_getElem _ _ lt, List.getElem?_eq_getElem lt]
      simp only [Option.elim, map_add, map_mul, ← value_map ψG (viewG_eq σ), viewG_eq, map_eq_zero_iff _ ψG_inj]; split <;> simp
    · rw [if_neg lt, List.getElem?_eq_none (by omega)]; exact map_zero _
  case fairStack q n m s b es =>
    refine within_clip fun l _ => ?_
    dsimp only
    rw [farNumber_eq t _ rfl, masked_sum, apply_ite ZMod.val, ZMod.val_natCast, apply_ite (Nat.cast (R := Scalar))]
    exact @if_congr _ _ _ (_) (_) _ _ _ _ (by rw [value_id, ints_eq]; rfl) (by rw [value_id, value_id, ints_eq]; rfl) rfl
  case rows n bs =>
    clear ok; simp only [recipeFor, recipeOf, KL.How.val]
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [List.foldr_cons, ih]; funext l; exact if_congr .rfl (congrFun (within_clip fun _ _ => rfl) l) rfl
  case join v ps =>
    clear ok; simp only [recipeFor, recipeOf, KL.How.val]
    induction ps with
    | nil => rfl
    | cons b bs ih => rw [List.foldr_cons, ih]; rfl
  case eval => exact within_clip fun _ _ => rfl
  case folded a n k => dsimp only [recipeFor, recipeOf, KL.How.val]; exact lowE [⟨k - 1, 0⟩, ⟨15, 1⟩] _ _ fun l => by rw [Nat.Ico_zero_eq_range, poly_eq, map_mul, map_pow, point_eq, view_eq]; exact congrArg _ (fold_point ..)
  case foldAt a n z => dsimp only [recipeFor, recipeOf, KL.How.val]; exact storeE1 fun l _ => by rw [poly_from, view_eq, KL.view_ext]
  case binary => exact within_clip fun _ _ => rfl
  case count s parts j top =>
    funext l; dsimp only [recipeFor, recipeOf, KL.How.val, KL.countsF, KL.countF]; refine congrFun (within_clip ?_) (l.drop s.length); rintro _ (_ | ⟨_, ⟨⟩⟩); rename_i v _
    simp only [multiplicities, KL.bag, boxes, List.count_eq_countP, List.headD_cons]
    by_cases h : ∃ u < v, σ j [u] = σ j [v]
    · rw [if_pos h, if_neg (by simpa using h)]; simp
    · rw [if_neg h, if_pos (by simpa using h)]; congr 2; funext x; rw [Bool.eq_iff_iff]; simp
def strategyOf {α : Type} : FlashProve.Iop.Prover ℕ α → Strategy
  | .done _ kept => .done kept
  | .message bytes next => .message bytes (strategyOf next)
  | .oracle _ _ symbols next => .oracle symbols (strategyOf next)
  | .toss _ next => .toss fun coins => strategyOf (next coins)
  | .answer _ _ next => strategyOf next
theorem bytes_eq (w s) (a : List ℕ → Scalar) : bytesOf w s a = KL.writeAt w s a := by rw [bytesOf, boxes]; rfl
theorem draw_eq (G : KL.Ground modulus) (counts) (made : List (ℕ × ℕ × KL.Made)) (n σ κ coins) :
    (Step.draw 0 counts made G.gen).next n (σ, κ) coins =
      (KL.make G (KL.rawOf counts coins) made σ, KL.drawAt κ n (KL.coinsOf modulus (KL.rawOf counts coins))) := by
  have raw : numbersOf counts coins = KL.rawOf counts coins := by unfold numbersOf; rw [number_eq_old]; rfl
  simp only [Step.next, raw]
  refine Prod.ext (funext fun i => ?_) rfl
  simp only [KL.make]
  induction made with
  | nil => rfl
  | cons q made ih => obtain ⟨j, run, kind⟩ := q; simp only [List.map_cons, List.lookup_cons]; cases i == j; exacts [ih, drawn_eq ..]
end Check
