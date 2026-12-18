-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TenTotal.lean: under settings that pass the checks, the function is total on weights that pass the one-time proof (after LlamaTotal). -/
import KL.TenFill
import KL.TenPass
import KL.LlamaTotal
import KL.SpecBeside
namespace KL.Ten
open Finset Function Spec
open Ints hiding Norm Input sixteenths Heads neurons_fill
open Nemotron (tok row each)
open Llama (Tables Stores made pA cA member shares halfKeys headKeys innerKeys)
deriving instance Inhabited for Router
theorem gap_range {n k j : ℕ} {x y G P : ℤ} (hk : k < n) (hj : j < n) (le : y ≤ x) (lt : k < j → y < x) (hx : x ≤ G) (hy : -G ≤ y) (h : 2 * n * G + (n - 1) < P) : 0 ≤ n * (x - y) + k - j ∧ n * (x - y) + k - j < P := by
  have a (u v : ℤ) (m : u ≤ v) := mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α := ℤ) n)
  have := a 0 (x - y) (by omega); have := a (x - y) (2 * G) (by omega); have := fun m => a 1 (x - y) (by have := lt m; omega)
  rw [mul_comm 2, mul_assoc] at h; omega
theorem Coding.short [Dims] (K : Coding) (n) : ∑ c ∈ range (K.features * K.columns - 1 + 1), K.feature n (c / K.columns) (c % K.columns) ^ 2 ≤ ((((3 * Dims.width).sqrt + 1) * 128 : ℕ) : ℤ) ^ 2 := by
  have z := K.axes; have z' := K.sizes; have := Nat.mul_pos z'.2.2.2.1 z'.2.2.1; have := Nat.mul_le_mul z.2.2.2.2.1 z.2.2.2.2.2.1; have s := Nat.lt_succ_sqrt' (3 * Dims.width)
  rw [Nat.cast_mul]
  exact entries_short (fun c m => Coding.abs_feature _ ((Nat.div_lt_iff_lt_mul z'.2.2.1).2 (by omega)) _) (by exact_mod_cast le_trans (by omega) s.le)
section
variable (L : Block) (R : Router) (H : Half) (sum : ℕ) (w : Layer) (V : ℕ → ℕ → ℕ → ℕ → ℤ) (n : ℕ → ℕ → ℕ → (List ℕ → ℤ) → ℤ) (name : String) (under : ℕ → ℕ → ℕ → List ℕ)
def Block.input [Dims] (V : ℕ → ℤ) (c : ℕ) : ℤ := L.inner.code (L.code.bits + 3) V c / 8
def Block.x [Dims] (V : ℕ → ℤ) (c : ℕ) : ℤ := halfSteps (L.code.bits + 3) L.inner.less (L.inner.code (L.code.bits + 3) V c)
def best [Dims] (V : ℕ → ℤ) : ℕ := first (logit w (L.x V)) (Dims.experts - 1)
def topLogit [Dims] (V : ℕ → ℤ) : ℤ := largest (logit w (L.x V)) (Dims.experts - 1)
def innerTables [Dims] : Tables := [("inner/length", fun | [a, s, t] => L.inner.rootFields (V a s t) | _ => []), ("inner/scale", fun | [a, s, t] => L.inner.scaleFields (L.code.bits + 3) (V a s t) | _ => []),
  ("inner", fun | [a, s, t, c] => L.inner.innerFields (L.code.bits + 3) (V a s t) (R.sigmoid.value R.share (topLogit L w (V a s t))) (R.cut L.code) (R.code L.code).bits c | _ => []),
  ("share", fun | [a, s, t] => R.placed.fields (topLogit L w (V a s t) + R.sigmoid.offset) [] | _ => []),
  ("choice", fun | [a, s, t, E] => [(R.gap, Dims.experts * (topLogit L w (V a s t) - logit w (L.x (V a s t)) E) + E - best L w (V a s t)), (1, if E = best L w (V a s t) then 1 else 0)] | _ => [])]
def innerStores [Dims] : Stores := [("middle", fun | [a, s, t, c] => V a s t c | _ => 0), ("inner/x", fun | [a, s, t, c] => L.x (V a s t) c | _ => 0),
  ("inner/features", fun | [a, s, t, k] => L.code.flat (L.input (V a s t)) k | _ => 0), ("routed/features", fun | [a, s, t, k] => (R.code L.code).flat (R.input L.code w (L.x (V a s t))) k | _ => 0),
  ("end", fun | [a, s, t, c] => ending L w (V a s t) c | _ => 0)]
def sumAt (key : String) (a s t g j : ℕ) : ℤ := n a s t fun k => w (name ++ key) (under a s t ++ g :: j :: k)
def halfTables : Tables := [(name ++ "neurons", fun | [a, s, t, g, j] => H.fields (H.coef sum g) ((H.group g).gate * sumAt w n name under "gate" a s t g j) (sumAt w n name under "up" a s t g j) | _ => [])]
def halfStores : Stores := let G := sumAt w n name under "gate"; let U := sumAt w n name under "up"
  [(name ++ "gate_sums", fun | [a, s, t, g, j] => G a s t g j | _ => 0), (name ++ "u", fun | [a, s, t, g, j] => U a s t g j | _ => 0),
   (name ++ "a", fun | [a, s, t, g, j] => H.form (H.coef sum g 0) (H.plane ((H.group g).gate * G a s t g j)) | _ => 0), (name ++ "b", fun | [a, s, t, g, j] => H.form (H.coef sum g 1) (H.plane ((H.group g).gate * G a s t g j)) | _ => 0),
   (name ++ "s", fun | [a, s, t, g, j] => H.curve (H.coef sum g) ((H.group g).gate * G a s t g j) | _ => 0), (name ++ "h", fun | [a, s, t, g, j] => H.neuron g (G a s t g j) (U a s t g j) | _ => 0)]
def HalfMade (W : World) (i : ℕ) : Prop := Llama.Made W i (halfTables H sum w n name under) (halfStores H sum w n name under)
end
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {Z : Sizes} {w : Layer} {V : ℕ → ℕ → ℕ → ℕ → ℤ} {S : Settings} {L : Block} {N : Norm} {R : Router}
variable (K : Rear S L w) (hw : W.weights i = w) (H : Here B a s t e)
attribute [local irreducible] line Ints.round logit Steps.form Norm.code
include K hw H
theorem half_fill {F : Half} {n name under us} (M : HalfMade F (S.bound F) w n name under W i) (hD : Based (F.data (S.bound F) i name) W) (P : (F, name, us) ∈ L.halves) (hu : List.Forall₂ (· ≤ ·) (under a s t) (tops us))
    (hn : ∀ key y, L.Short S F key y → |n a s t y| ≤ F.limit (S.bound F) key) : (∀ gate : Ex, gate.val W e = sumAt w n name under "gate" a s t (e F.axis) (e member) → (F.table B i name gate).own.At W e) ∧
    (F.on B i name "gate_sums").val W e = sumAt w n name under "gate" a s t (e F.axis) (e member) ∧ (F.on B i name "u").val W e = sumAt w n name under "up" a s t (e F.axis) (e member) ∧
    |(F.on B i name "h").val W e| ≤ 2 ^ 23 ∧ (us.map e = under a s t → (∀ v ∈ us, v.name < 16) → (F.down B i name us).val W e = F.adds (n a s t) w name (under a s t) (e channel)) := by
  simp only [HalfMade, Llama.Made, halfTables, halfStores, List.forall_mem_cons] at M
  obtain ⟨⟨T, -⟩, U1, U2, U3, U4, U5, U6, -⟩ := M
  have ok : F.ok (S.bound F) := (of_decide_eq_true K.ok).2.2.1 _ P
  have o := of_decide_eq_true ok; have hs : S.bound F ≤ _ := ((of_decide_eq_true (of_decide_eq_true K.ok).2.1.2.2.1).2 _ P).1
  have b (g) (hg : g < F.groups.size) (j) (hj : j < 128) := K.neuron P hu hn hg hj (G := sumAt w n name under "gate" a s t g j) (U := sumAt w n name under "up" a s t g j) rfl rfl
  have h (g hg j hj) : W ⟨.cell, i, name ++ "h"⟩ [a, s, t, g, j] = F.neuron g _ _ := U6 _ ((b g hg j hj).2.2.2.2.trans (by norm_num))
  have hj : e member < 128 := Nat.lt_succ_of_le (H.ok _)
  have hg : e F.axis < F.groups.size := by have := H.ok F.axis; rw [Half.axis_top] at this; omega
  have c := b _ hg _ hj; have og := o.2.2.2 _ hg; have d := F.told ok hD hg
  have f (k) (m : k < 3) (x) : |F.form (F.coef (S.bound F) (e F.axis) k) (F.plane x)| ≤ 2 ^ 40 := (Steps.abs_form (F.plane_bits _ _)).trans (og.2.2 k m)
  have u := U2 [a, s, t, e F.axis, e member] (c.2.1.trans (by omega))
  have q (U) : F.neuron (e F.axis) (sumAt w n name under "gate" a s t (e F.axis) (e member)) U = F.toSteps.neuron (F.coef (S.bound F) (e F.axis)) ((F.group (e F.axis)).gate * sumAt w n name under "gate" a s t (e F.axis) (e member)) U :=
    by rw [Half.neuron, ← F.curve_eq o.1 og.1 og.2.1 c.2.2.1]; rfl
  refine ⟨fun gate hG => neurons_fill o.1 (l := [a, s, t, e F.axis, e member]) (by values [H.token]) (T _) (fun k m l m' => by values [val_given]; exact d.1 k m l m')
      (by values [val_given, hG]; rw [← mul_assoc, ← d.2.2.2]) (U3 _ ((f 0 (by omega) _).trans (by norm_num))) (U4 _ ((f 1 (by omega) _).trans (by norm_num)))
      (U5 _ ((abs_add_le' (abs_mul_le (f 0 (by omega) _) (f 1 (by omega) _)) (f 2 (by omega) _)).trans (by norm_num))) u ((h _ hg _ hj).trans (q _))
      (F.left_lt o.1 (by omega) (by have := abs_le.1 c.2.2.1; have := og.2.1; zify at this ⊢; push_cast at *; omega)) (q _ ▸ c.2.2.2.2.trans (by norm_num)),
    by values [Half.on, H.tok]; exact U1 _ (c.1.trans (by have := F.limit_le hs "gate"; omega)), by values [Half.on, H.tok]; exact u, by values [Half.on, H.tok, h _ hg _ hj]; exact c.2.2.2.2,
    fun h1 h2 => H.sum _ (by simp; omega) fun g hg H => H.sum member rfl fun j hj H => ?_⟩
  values [List.foldr_nil, Half.on, H.tok, hw, val_given]
  rw [map_update fun v m => by have := h2 v m; simp; omega, map_update fun v m => by have := h2 v m; simp; omega, h1]
  simp [h g hg j hj, sumAt, (F.told ok hD hg).2.1]
/-- All but the last sum, and what the halves add to it. -/
theorem block_parts (hW : Based (((body S).data B).take 1) W) (plain : Based (L.plain.data (S.bound L.plain) i "") W) (more : ∀ R ∈ L.router, Based (R.half.data (S.bound R.half) i "routed_") W)
    (hR : L.router.getD default = R) (M : Llama.Made W i (innerTables L R w V) ((innerStores L R w V).take 4))
    (M1 : HalfMade L.plain (S.bound L.plain) w (fun a s t => line L.code (L.input (V a s t))) "" (fun _ _ _ => []) W i)
    (M2 : HalfMade R.half (S.bound R.half) w (fun a s t => R.sum L.code (R.input L.code w (L.x (V a s t)))) "routed_" (fun a s t => [best L w (V a s t)]) W i)
    (f : L.inner.Fits (L.code.bits + 3) (V a s t)) : ((L.inner.words B i "inner" "middle" 0).At W e ∧ (innerTable L B i).own.At W e ∧ (plainTable L B i).own.At W e ∧ (L.router.elim {} (routed L · B i) : Rules).At W e ∧
      prime ∣ (features B i L.code "inner/features" "inner" (L.inner.shift + (3 - L.inner.less))).val W e ∧ prime ∣ (L.plain.on B i "" "u" - plainSum L B i "up").val W e) ∧ (∀ c < Dims.width, W ⟨.cell, i, "middle"⟩ [a, s, t, c] = V a s t c) ∧
      ((L.plain.down B i "" []).val W e = L.plain.adds (line L.code (L.input (V a s t))) w "" [] (e channel) ∧ (L.router.elim 0 fun R => R.picked B i (R.half.down B i "routed_" [expert]) : Ex).val W e =
        L.router.elim 0 fun R => R.half.adds (R.sum L.code (R.input L.code w (L.x (V a s t)))) w "routed_" [best L w (V a s t)] (e channel)) ∧ ∀ q ∈ L.halves, |(q.1.on B i q.2.1 "h").val W e| ≤ 2 ^ 23 := by
  simp only [Llama.Made, innerTables, innerStores, List.take, List.forall_mem_cons] at M
  obtain ⟨⟨T1, T2, T3, T4, T5, -⟩, U1, U2, U3, U4, -⟩ := M
  have ok := K.inner; have s2 := K.routers; obtain ⟨-, ⟨-, -, -, kr⟩, -⟩ := of_decide_eq_true K.ok
  have v (c) (hc : c < Dims.width) : W ⟨.cell, i, "middle"⟩ [a, s, t, c] = V a s t c := U1 _ (Norm.entry_le ok f hc)
  have x (c) : W ⟨.cell, i, "inner/x"⟩ [a, s, t, c] = L.x (V a s t) c := U2 _ (Norm.abs_x ok c)
  have f1 : Featured W i "inner/features" a s t L.code (L.input (V a s t)) := featured_of fun _ => U3 _
  have f2 : Featured W i "routed/features" a s t (R.code L.code) (R.input L.code w (L.x (V a s t))) := featured_of fun _ => U4 _
  have cd (c) : spell _ (0 + L.inner.shift) (L.code.bits + 3 - L.inner.less) = L.inner.raw _ (V a s t) c := (T3 [a, s, t, c]).2.2.1 (Norm.raw_range ok c).1 (Norm.raw_range ok c).2
  simp only [zero_add] at cd
  have inn {e} (H : Here B a s t e) {share} (h) := Norm.inner_fill ok f H (T2 _) (share := share) h (v _ (channel_lt H.ok)) (T3 _) (x _)
  have pl (key) : (plainSum L B i key).val W e = _ := val_line H (us := [L.plain.axis, member]) (by simp) f1
  rw [hw] at pl
  have inp := L.sums K.ok w (V a s t)
  obtain ⟨p1, -, p2, p3, p4⟩ := half_fill K hw H M1 plain (.head _) .nil inp.1
  suffices k : (innerTable L B i).own.At W e ∧ (L.router.elim {} (routed L · B i) : Rules).At W e ∧ (L.router.elim 0 fun R => R.picked B i (R.half.down B i "routed_" [expert]) : Ex).val W e =
      (L.router.elim 0 fun R => R.half.adds (R.sum L.code (R.input L.code w (L.x (V a s t)))) w "routed_" [best L w (V a s t)] (e channel)) ∧ ∀ q ∈ L.halves, |(q.1.on B i q.2.1 "h").val W e| ≤ 2 ^ 23 from
    ⟨⟨(Norm.words_fill (name := "inner") ok f H v (T1 _) (T2 _) 0).1, k.1, p1 _ (pl _), k.2.1, features_fill H f1 fun c _ k hk => (less_bits ((T3 _).1 _) (by have := of_decide_eq_true ok; omega) hk le_rfl rfl).trans (by rw [cd, ← Norm.code_raw]; rfl),
      by rw [Ex.val_sub, pl]; exact dvd_eq p2⟩, v, ⟨p4 rfl nofun, k.2.2.1⟩, k.2.2.2⟩
  rw [innerTable, Block.halves]
  rcases hr : L.router with _ | R'; · exact ⟨inn H nofun, ⟨nofun, nofun, nofun⟩, rfl, List.forall_mem_singleton.2 p3⟩
  obtain rfl : R = R' := by rw [← hR, hr]; rfl
  have o := of_decide_eq_true (kr R hr); have kp := R.keeps (kr R hr); have su := of_decide_eq_true (s2 R hr); have lg := K.input (V a s t) R hr; have ax := R.sizes K.ok hr
  have fi : best L w (V a s t) ≤ Dims.experts - 1 ∧ (∀ k ≤ Dims.experts - 1, _ ≤ topLogit L w (V a s t)) ∧ ∀ k < best L w (V a s t), _ < topLogit L w (V a s t) := first_is (logit w (L.x (V a s t))) (Dims.experts - 1)
  have hj := (Nat.lt_succ_of_le fi.1).trans_eq expert_size
  have top : -_ ≤ topLogit L w (V a s t) ∧ topLogit L w (V a s t) ≤ _ := abs_le.1 (lg _ hj)
  have sh {e} (H : Here B a s t e) : ((∀ k, Bits ((shares B i).bits W e) k) ∧ Zero (R.placed.rules (shares B i)) W e) ∧ (R.placed.argument (shares B i)).val W e = topLogit L w (V a s t) ∧
      (R.placed.form (shares B i) R.share).val W e = R.sigmoid.value R.share (topLogit L w (V a s t)) := by
    have b4 : ∀ k, Bits ((shares B i).bits W e) k := by values [shares, H.tok]; exact (T4 _).1
    have g := o.2.2.2.2.2.2.2
    simp only [List.forall_mem_cons] at g
    obtain ⟨z, ar, -⟩ := Placed.fill (c := R.placed) (x := topLogit L w (V a s t)) kp.1.1 b4 (by values [shares, H.tok]; exact (T4 _).2) (Curve.everywhere ⟨g.1, g.2.1, g.2.2.1⟩ _).1
      ((Int.ediv_le_ediv (two_pow_pos _) (add_le_add_left top.2 _)).trans su.2.1) (su.2.2.trans (Int.ediv_le_ediv (two_pow_pos _) (add_le_add_left top.1 _)))
    exact ⟨⟨b4, z⟩, ar, (Placed.val_form _).trans (ar ▸ Placed.value (c := R.placed) kp.1.1 (b4 _) le_rfl ⟨o.2.2.1.trans (by omega), o.2.2.2.1.trans (by omega)⟩ z kp.1.2)⟩
  have own {e} (H : Here B a s t e) := inn H (share := some (R.placed.form (shares B i) R.share, R.cut L.code, (R.code L.code).bits)) fun _ m =>
    Option.some.inj m ▸ ⟨(sh H).2.2, rfl, ⟨ax.1.1, ax.2.1⟩, (inp.2 R hr).1 _ (channel_lt H.ok)⟩
  have hot (k) (_ : k < Dims.experts) : planes W ⟨.cell, i, "choice"⟩ [a, s, t, k] R.gap = if k = best L w (V a s t) then 1 else 0 :=
    zero_add R.gap ▸ spell_one.symm.trans ((T5 [a, s, t, k]).2.2.1 (by dsimp only; omega) (by dsimp only; omega))
  have rs := val_routed H hj hot (n := R.input L.code w (L.x (V a s t))) (inp.2 R hr).1 f2
  have half {e} (H : Here B a s t e) := half_fill K hw H M2 (more R hr) (mem_halves hr) (.cons fi.1 .nil) (inp.2 R hr).2
  obtain ⟨q1, q2, q3, q4, -⟩ := half H
  refine ⟨own H, .all ?_, (pick H hj hot _).trans (((half (H.update expert fi.1)).2.2.2.2 (by simp) (by simp)).trans (by simp)), List.forall_mem_cons.2 ⟨p3, List.forall_mem_singleton.2 q4⟩⟩
  simp only [List.forall_mem_cons]
  refine ⟨⟨zero_cons.2 ⟨?_, zero_cons.2 ⟨?_, zero_cons.2 ⟨?_, (sh H).1.2⟩⟩⟩, List.forall_mem_cons.2 ⟨(sh H).1.1 _, List.forall_mem_singleton.2 (by values [choice, H.tok]; exact (T5 _).1 _)⟩, nofun⟩, q1 _ q2,
    ⟨zero_cons.2 ⟨features_fill H f2 fun c m => ?_, zero_cons.2 ⟨by rw [Ex.val_sub, rs]; exact dvd_eq (q2.trans (by simp [sumAt, hw])), zero_cons.2 ⟨by rw [Ex.val_sub, rs]; exact dvd_eq (q3.trans (by simp [sumAt, hw])), zero_nil⟩⟩⟩, nofun, nofun⟩, nofun⟩
  on_goal 4 =>
    have H := H.update channel (Nat.le_sub_one_of_lt m)
    have := (Norm.routed_forced ax.1 hW H ax.2.1 ax.2.2 (own H) (by rw [(sh H).2.2, abs_le]; have := kp.2 (topLogit L w (V a s t)); have := two_pow_le o.2.2.2.2.2.1; omega) ((Norm.code_raw _).trans (congrArg _ (cd _).symm))).2
    rwa [(sh H).2.2, update_self] at this
  on_goal 2 => rw [Ex.val_sub]; exact dvd_eq ((H.sum expert (f := fun k => if k = best L w (V a s t) then 1 else 0) expert_size fun k m H => by values [choice, H.tok]; exact hot k m).trans (by simp [hj]))
  all_goals
    have he : e expert < Dims.experts := expert_lt H.ok
    have l : -_ ≤ logit w (L.x (V a s t)) (e expert) ∧ _ := abs_le.1 (lg _ he)
    have q := gap_range he hj (fi.2.1 _ (H.ok expert)) (fi.2.2 _) top.2 l.1 su.1
    have g : spell _ 0 R.gap = _ - _ := (T5 [a, s, t, e expert]).2.1 q.1 q.2
  · values [choice, H.tok, hot _ he, g]
    split_ifs with q
    exacts [dvd_or (.inr (by rw [q, topLogit, largest, best]; ring)), dvd_or (.inl rfl)]
  · have nu {e} (he : Ok e) : (datum "number" [expert]).val W e = e expert := hW.datum he (.head _)
    have s1 : _ = ∑ c ∈ range Dims.width, L.x (V a s t) c * w "router" [e expert, c] := H.sum (W := W) channel (x := held i "inner/x" (tok B [channel]) * weight i "router" (each [expert, channel])) channel_size
      fun c _ H => by values [H.tok, x c, hw]; simp
    have s2 := (H.sum (W := W) expert (x := datum "number" [expert] * (choice B i).plane R.gap) expert_size fun l _ H => by
      values [choice, H.tok, nu H.ok]; exact mul_comm ..).trans (sum_hot hj hot fun l => l)
    rw [← logit] at s1
    values [s1, s2, (sh H).2.1, nu H.ok]
    values [choice, H.tok, g]
    exact dvd_eq rfl
omit K
theorem block_fill [Reach] (K : Sound S L N Z w) (hW : Based ((body S).data B) W) (T : Told S L B W i) (hR : L.router.getD default = R) (M : Llama.Made W i (innerTables L R w V) (innerStores L R w V))
    (M1 : HalfMade L.plain (S.bound L.plain) w (fun a s t => line L.code (L.input (V a s t))) "" (fun _ _ _ => []) W i)
    (M2 : HalfMade R.half (S.bound R.half) w (fun a s t => R.sum L.code (R.input L.code w (L.x (V a s t)))) "routed_" (fun a s t => [best L w (V a s t)]) W i)
    (hV : 0 ≤ L.first N Z ∧ ∑ c ∈ range Dims.width, V a s t c ^ 2 ≤ L.first N Z ^ 2) : (block L B i).At W e ∧ (∀ c < Dims.width, W ⟨.cell, i, "middle"⟩ [a, s, t, c] = V a s t c ∧ W ⟨.cell, i, "end"⟩ [a, s, t, c] = ending L w (V a s t) c) ∧
      ∀ q ∈ L.halves, |(q.1.on B i q.2.1 "h").val W e| ≤ 2 ^ 23 := by
  obtain ⟨-, -, s1, -, -, s3⟩ := of_decide_eq_true K.fits; have oo := (of_decide_eq_true K.ok).2.1.2.1
  obtain ⟨⟨p1, p2, p3, p4, p5, p6⟩, v, d, k⟩ := block_parts K.rear hw H (hW.mono (List.take_subset ..)) T.plain T.routed hR ⟨M.1, fun q m => M.2 q (List.mem_of_mem_take m)⟩ M1 M2 (Norm.fits_of K.rear.inner s1 hV.2)
  have u (c) (hc : c < Dims.width) : W ⟨.cell, i, "end"⟩ [a, s, t, c] = ending L w (V a s t) c := M.2 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) _ (Norm.entry_le oo (Norm.closes_of oo s3 (K.ending hV)).1 hc)
  have hc : e channel < Dims.width := channel_lt H.ok
  refine ⟨.all ?_, fun c m => ⟨v c m, u c m⟩, k⟩
  simp only [List.forall_mem_cons]
  refine ⟨p1, p2, p3, p4, ⟨zero_cons.2 ⟨p5, zero_cons.2 ⟨p6, ?_⟩⟩, nofun, nofun⟩, nofun⟩
  values [H.tok, v _ hc, u _ hc, d]
  exact dvd_eq rfl
omit hw H

def Heads.room (Q : Heads) (x : ℕ) : ℤ := Q.reach.getD x 0 ^ 2 - 128 * 2 ^ (Q.bits + 4)
def Heads.plain (Q : Heads) (n : ℕ) : Bool := Q.bits ≤ 41 ∧ (2 : ℤ) ^ (Q.bits + 4) * 2 ≤ 128 ^ ((Q.bits + 5 + 6) / 7) ∧ ∀ x < n, 0 ≤ Q.room x ∧ (Q.room x).sqrt + 2 ^ Q.bits < 128 ^ Q.limbs ∧ 2 * (Q.room x).sqrt < 2 ^ (Q.bits + 4)
def adviceKeys (S : Settings) (i : ℕ) : List String := ((columns S i).flatMap ([·.key ++ "/limbs0"]) ++ (spreads S i).flatMap fun q => [q.key ++ "/ints_gram", q.key ++ "/limbs1"]) ++ ((shorts S i).flatMap ([·.key ++ "/limbs0"]) ++
  ((ranges S i).flatMap (·.keys) ++ ((caps S i).flatMap (·.keys) ++ (["q/root", "q/under", "q/over"] ++ ["k/root", "k/under", "k/over"]))))
set_option synthInstance.maxSize 1000 in
def Settings.strayed (S : Settings) : Bool := (Rules.all (bounding S)).only (fun n => ¬(n.kind = .cell ∧ n.key ∈ strayKeys)) ∧ ∀ i < S.layers.size + 1,
    ((strays S i).map (·.key)).Nodup ∧ (strays S i).map (·.key) ⊆ strayKeys ∧ ∀ q ∈ strays S i, q.a.free ⊆ q.axes ∧ ∀ x ∈ q.a.names, ¬(x.kind = .cell ∧ x.key ∈ strayKeys)
/-- Weights of 0 pass the one-time proof. -/
def Settings.plain (S : Settings) : Bool := (((onceData S).map (·.1)).Nodup ∧ S.strayed) ∧ (∀ q ∈ onceData S, q.1.kind = .data) ∧ ∀ j < S.layers.size, let i := j + 1
  (S.block i).q.plain (Dims.queries * Dims.heads) ∧ (S.block i).k.plain Dims.heads ∧ (adviceKeys S i).Nodup ∧ ∀ r ∈ ranges S i, (r.least ≤ 0 ∧ 0 ≤ r.most) ∧ (r.limbs = 0 ∨ r.most - r.least < 128 ^ r.limbs)
/-- **The native check for completeness.** -/
def Settings.full (S : Settings) : Bool := S.passes && (S.fits && (S.rows ≤ 1024 || @Settings.fits S .far)) && S.plain
def streamKeys := ["outer/length", "outer/scale", "stream/rest", "stream", "carry", "stream/x", "stream/features"]
def layerKeys : List String := streamKeys ++ (headKeys ++ (innerKeys ++ (halfKeys "" ++ halfKeys "routed_")))
def promised (S : Settings) (B : Batch) (i : ℕ) : Rules := ⟨[], [], honest ⟨.cell, i, "q"⟩ (tok B [gA, hA, pA, cA]) 15 :: honest ⟨.cell, i, "k"⟩ (tok B [hA, pA, cA]) 15 ::
  (S.block i).halves.map (fun q => honest ⟨.cell, i, q.2.1 ++ "h"⟩ (tok B [q.1.axis, member]) 23)⟩
def honest (S : Settings) : Body.Honest := ⟨(body S).Format, layerKeys, onceKeys, fun B => .all ((List.range S.layers.size).map fun i => promised S B (i + 1)), ((3 * Dims.width).sqrt + 1) * 128⟩
/-- The input of the norm that ends layer i. -/
def last (S : Settings) (T : Tensors) (u : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, t => u t
  | i + 1, t => ending (S.block (i + 1)) (T (i + 1)) (middle S (S.block (i + 1)) (T (i + 1)) (stream S T u i) t)
theorem stream_eq (T u i t) : stream S T u i t = (S.outer i).row (S.code.bits + 3) (last S T u i t) := by cases i <;> rw [stream, last]
theorem Settings.passes_of (h : S.full) : S.passes := by rw [full, Bool.and_eq_true, Bool.and_eq_true] at h; exact h.1.1
theorem Settings.fits_short (h : S.full) : S.fits := by rw [full, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h; exact h.1.2.1
theorem Settings.fits_at (h : S.full) (k : 32 * B.longest ≤ max 1024 S.rows) : @Settings.fits S B.reach := by
  rw [full, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  by_cases c : 32 < B.longest
  · rw [show B.reach = .far from congrArg Reach.mk (decide_eq_true c)]; exact h.1.2.2.resolve_left (by omega)
  · rw [show B.reach = .short from congrArg Reach.mk (decide_eq_false c)]; exact h.1.2.1
theorem Settings.of_fits [Reach] (h : S.fits) : S.start.closes (S.code.bits + 3) (Dims.root * 2 ^ (S.embedding - 1)) ∧
    ∃ x, (List.range (2048 * Reach.spans)).all (S.turn · ≤ x) ∧ ∀ i < S.layers.size, (S.block (i + 1)).fits S (S.outer i) ((S.block (i + 1)).sizes x) := by
  rw [fits] at h
  generalize List.foldl _ _ _ = x at h; rw [fitsBy] at h; generalize List.range (2048 * Reach.spans) = l at *
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.2, x, h.1.1, fun i m => List.all_eq_true.1 h.2 i (List.mem_range.2 m)⟩
theorem Settings.plain_of (h : S.full) : S.plain := by rw [full, Bool.and_eq_true] at h; exact h.2
attribute [local irreducible] Settings.full Settings.fits Block.sizes Capped rotated
variable (ok : S.ok) (full : S.full) {T : Tensors}
include ok full
theorem sound [Reach] (fit : S.fits) (h : (body S).Format T) (hi : i < S.layers.size) : ∃ Z, Sound S (S.block (i + 1)) (S.outer i) Z (T (i + 1)) := by
  obtain ⟨-, x, tn, f⟩ := S.of_fits fit; have p := S.passes_of full
  refine ⟨_, ok, S.block_ok ok hi, S.outer_ok ok hi.le, ((of_decide_eq_true ok).2.2.2.2.2.2 i hi).2, narrow ok p h hi, f i hi, facts ok h hi, fun _ ht _ => turned_of tn ht, fun g _ k _ j _ c _ => ?_,
    fun f k _ j _ c _ => shorts_hold ok h hi _ (List.mem_append_left _ (List.mem_ite_nil_left.2 ⟨f, .head _⟩)) [k, j, c] (by simp; omega), fun _ hg _ => reach ok p h i.succ_pos hi hg⟩
  have q := caps_hold ok p h i.succ_pos hi
  simp only [caps, List.map_cons, List.cons_append, List.forall_mem_cons, Cap.Holds, S.code.axes.2.1] at q ⊢
  exact ⟨fun _ => q.1 [g, k, j, c] (by simp; omega), fun _ => q.2.1 [k, j, c] (by simp; omega), fun f => S.code.axes.2.1 ▸ q.2.2 _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_ite_nil_right.2 ⟨f trivial, .head _⟩))) [k, j, c] (by simp; omega), nofun⟩
theorem rows [Reach] (fit : S.fits) (h : (body S).Format T) (i) (hi : i ≤ S.layers.size) : ∃ A, (S.outer i).closes (S.code.bits + 3) A ∧ ∀ u, (∀ t c, |u t c| ≤ ((body S).most : ℤ)) → ∀ t < 32 * Reach.spans,
    ∑ c ∈ range Dims.width, last S T u i t c ^ 2 ≤ A ^ 2 ∧ Good S (S.outer i) (stream S T u i t) := by
  suffices k : ∃ A, _ ∧ ∀ u, (∀ t c, |u t c| ≤ ((body S).most : ℤ)) → ∀ t < 32 * Reach.spans, ∑ c ∈ range Dims.width, last S T u i t c ^ 2 ≤ A ^ 2 from
    k.imp fun L k => ⟨k.1, fun u hu t ht => ⟨k.2 u hu t ht, stream_eq .. ▸ (Norm.closes_of (S.outer_ok ok hi) k.1 (k.2 u hu t ht)).2.2⟩⟩
  induction i with
  | zero => exact ⟨_, (S.of_fits fit).1, fun u hu t _ => entries_short (fun c _ => (hu t c).trans_eq (by simp [body])) Dims.roots.1⟩
  | succ i ih =>
    obtain ⟨Z, K⟩ := sound ok full fit h hi
    obtain ⟨L, k⟩ := ih (by omega)
    exact ⟨_, (of_decide_eq_true K.fits).2.2.2.2.2, fun u hu t ht => K.ending (K.middle (stream_eq .. ▸ (Norm.closes_of K.before k.1 (k.2 u hu t ht)).2.2) ht)⟩
/-- **The function's debts for completeness, under any layout.** -/
theorem packsTotal (hB : B.broad) (room : 32 * B.longest ≤ max 1024 S.rows) : (body S).PacksTotal (honest S) B where
  format _ := id
  once _ h := once_fill (S.passes_of full) h
  short _ _ _ _ _ _ := by simp only [body, honest]; exact S.code.short _
  batch L T u hA h hu := by
    letI := B.reach; have fit := S.fits_at full room; have hT := hB.tiled
    let X (i a s o) := stream S T (fun r => u a s (o + r)) (i - 1)
    let V (i a s t) := middle S (S.block i) (T i) (X i a s (B.start L a s t)) (t - B.start L a s t)
    let E (i a s t) := last S T (fun r => u a s (B.start L a s t + r)) i (t - B.start L a s t)
    let R (i) := (S.block i).router.getD default
    have lt {a s r} (m : r < 32 * B.spans) : r - B.start L a s r < 32 * Reach.spans := by have := hA.reach (a := a) (s := s) hT m; have := hT.sizes; omega
    have half (i F n name under) (nd : (halfKeys name).Nodup) : Fills (KeyedAt i (halfKeys name)) (HalfMade F (S.bound F) (T i) n name under · i) := made i _ _ rfl nd
    refine (Fills.layers fun i => (made (keys := streamKeys) i (streamTables S (S.outer i) (E i)) (streamStores S (S.outer i) (E i)) rfl).appendAt
      ((made (keys := headKeys) i (headTables S (S.block i) B (T i) (X i) L) (headStores S (S.block i) B (T i) (X i) L) rfl).appendAt
      ((made (keys := innerKeys) i (innerTables (S.block i) (R i) (T i) (V i)) (innerStores (S.block i) (R i) (T i) (V i)) rfl).appendAt
      ((half i (S.block i).plain (fun a s t => line (S.block i).code ((S.block i).input (V i a s t))) "" (fun _ _ _ => []) (by decide)).appendAt
      (half i (R i).half (fun a s t => (R i).sum (S.block i).code ((R i).input (S.block i).code (T i) ((S.block i).x (V i a s t)))) "routed_" (fun a s t => [best (S.block i) (T i) (V i a s t)]) (by decide)))))).imp ?_
    rintro W M both rfl given
    have based := both.mono (List.subset_append_left ..)
    have hL : Lays B L W := ⟨both.mono (List.subset_append_right ..), hA⟩
    have st (i) (hi : i ≤ S.layers.size) := (rows ok full fit h i hi).elim fun _ k => stream_fill (B := B) (n := 32 * B.spans) (key := source i) (M i).1 (S.outer_ok ok hi) k.1 fun a s t ht => (k.2 _ (fun _ => hu a s _) _ (lt ht)).1
    have one (i) (hi : i < S.layers.size) (e) (he : Ok e) : (layer S B (i + 1)).At W e ∧ (promised S B (i + 1)).At W e := by
      have H : Here B _ _ _ e := ⟨he, rfl, rfl, rfl⟩
      have ht : row B e < 32 * B.spans := by have := H.span hT; omega
      obtain ⟨Z, K⟩ := sound ok full fit h hi
      have G (a s o t ht) := ((rows ok full fit h i hi.le).choose_spec.2 (fun r => u a s (o + r)) (fun _ => hu a s _) t ht).2
      obtain ⟨p1, p2, p3, p4, p5⟩ := heads_fill hT (based.mono fun _ m => .tail _ (List.mem_append_left _ m)) hL K (told based hi) rfl (M _).2.1 G (by have := (st i hi.le).1; simp only [E, ← stream_eq, ← K.less] at this; exact this) H rfl rfl
      obtain ⟨q1, q2, q3⟩ := block_fill rfl H K based (told based hi) rfl (M _).2.2.1 (M _).2.2.2.1 (M _).2.2.2.2 (K.middle (G _ _ _ _ (lt ht)) (lt ht))
      refine ⟨.all ?_, nofun, nofun, List.forall_mem_cons.2 ⟨abs_le.1 p4, List.forall_mem_cons.2 ⟨abs_le.1 p5, List.forall_mem_map.2 fun q m => abs_le.1 (q3 q m)⟩⟩⟩
      simp only [i.succ_ne_zero, if_false, List.forall_mem_cons]
      exact ⟨((st _ hi).2 H ht).1 fun c hc => (q2 c hc).2, ⟨List.forall_mem_singleton.2 ((st _ hi).2 H ht).2, nofun, nofun⟩, p1, p2, ⟨List.forall_mem_singleton.2 (p3 (q2 _ (channel_lt he)).1), nofun, nofun⟩, q1, nofun⟩
    refine ⟨fun e he => .all (List.forall_mem_map.2 fun i m => ?_), fun e he => .all (List.forall_mem_map.2 fun i m => (one i (List.mem_range.1 m) e he).2)⟩
    have H : Here B _ _ _ e := ⟨he, rfl, rfl, rfl⟩
    have sp := H.span hT
    cases i with
    | zero =>
      have k := (st 0 (by omega)).2 H (by omega)
      exact .all (List.forall_mem_cons.2 ⟨k.1 fun c hc => (given _ (Nat.lt_of_le_sub_one hB.1 (he B.card)) _ (Nat.lt_of_le_sub_one hB.2.2.1 (he B.slot)) _ (by omega) c (Nat.le_sub_one_of_lt hc)).trans
        (by simp only [E, last, Nat.add_sub_cancel' start_le]), List.forall_mem_singleton.2 ⟨List.forall_mem_singleton.2 k.2, nofun, nofun⟩⟩)
    | succ i => exact (one i (Nat.lt_of_succ_lt_succ (List.mem_range.1 m)) e he).1
end KL.Ten
