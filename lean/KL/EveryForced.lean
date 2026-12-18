-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryForced.lean: the rules of the layers force the function, under any settings and plan that pass. -/
import KL.EveryFront
import KL.EveryJoin
namespace KL.Every
open Finset Function Spec Ints Ten
open Nemotron (tok each update_other row row_eq)
open Llama (pA cA member shares apart)
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {S : Settings} {P : Plan} {X : ℕ → Row}

/-- The world holds a row of the stream, with its features. -/
def Streams (S : Settings) (P : Plan) (W : World) (i a s t : ℕ) (X : Row) : Prop := (last S P i).Carried (S.code.bits + 3) W i a s t X ∧
  ∀ j < S.code.features, ∀ c < S.code.columns, W ⟨.cell, i, "stream/features"⟩ [a, s, t, S.code.columns * j + c] = S.code.feature (X.code · / 8) j c
theorem before_less (k : ok S P B) (hi : i < S.layers.size) : (last S P i).less = (S.block (i + 1)).before := last_less.trans ((of_decide_eq_true (of_decide_eq_true k).1.1).2.2.2.2.2.2 i hi).2.symm
theorem rows_forced (k : ok S P B) (hi : i < S.layers.size) (hW : Based (data S P B) W) (F : Facts S (S.block (i + 1)) (W.weights (i + 1))) (h : (project S P B (i + 1)).Hold W) (H : Here B a s t e)
    (hX : ∀ r ≤ t, Streams S P W i a s r (X r)) {g j} (hg : g < Dims.queries) (hj : j < Dims.heads) : let L := S.block (i + 1); let w := W.weights (i + 1)
    Rows W L.boost (i + 1) a s t g j (score S (longer S) L w X t g j) fun r p c => value S L w X r j p c :=
  have := (here_row (of_decide_eq_true k).1.2.2.1 H).2.2
  have pr (r) (hr : r ≤ t) := (H.move (r := r) (by omega)).elim fun _ H => project_forced (X := X) k hi hW F h H (hX r hr).2 (before_less k hi ▸ (hX r hr).1.x) g hg j hj
  ⟨fun r u => ⟨congrArg _ (sum_congr rfl fun p m => sum_congr rfl fun c m' => by rw [(pr t le_rfl p (mem_range.1 m) c (mem_range.1 m')).1, (pr r u p (mem_range.1 m) c (mem_range.1 m')).2.1]), abs_score k hi F t r hg hj⟩,
    fun r u p m c m' => ⟨(pr r u p m c m').2.2, (Value.abs_of (of_decide_eq_true (S.block_ok (of_decide_eq_true k).1.1 hi)).1.2.2.2.1 _).2⟩⟩
theorem middle_forced (k : ok S P B) (hi : i < S.layers.size) (hW : Based (data S P B) W) (F : Facts S (S.block (i + 1)) (W.weights (i + 1))) (h1 : (project S P B (i + 1)).Hold W) (h2 : (attention S P B (i + 1)).Hold W)
    (h3 : ∀ e, Ok e → prime ∣ (output S B (i + 1)).val W e) (H : Here B a s t e) (hX : ∀ r ≤ t, Streams S P W i a s r (X r)) : ∀ c < Dims.width,
    let y := middle S (longer S) (S.block (i + 1)) ((longer S).join (i + 1)) (W.weights (i + 1)) X t c; W ⟨.cell, i + 1, "middle"⟩ [a, s, t, c] = y ∧ |y| ≤ (S.block (i + 1)).middle := by
  obtain ⟨⟨o, -⟩, by_layer⟩ := of_decide_eq_true k
  have o := of_decide_eq_true (S.block_ok o hi)
  have att (g) (hg : g < Dims.queries) (j) (hj : j < Dims.heads) (p) (hp : p < 2) (c) (hc : c < 64) : let y := attended S (longer S) (S.block (i + 1)) ((longer S).join (i + 1)) (W.weights (i + 1)) X t g j p c
      W ⟨.cell, i + 1, "o/back"⟩ [a, s, t, g, j, p, c] + 128 = y ∧ |y| ≤ 2 ^ 15 := by
    obtain ⟨e, H, rfl, rfl, rfl, rfl⟩ : ∃ e, Here B a s t e ∧ e gA = g ∧ e hA = j ∧ e pA = p ∧ e cA = c :=
      ⟨_, (((H.update gA (i := g) (by simp; omega)).update hA (i := j) (by simp; omega)).update pA (i := p) (by simp; omega)).update cA (i := c) (by simp; omega), by simp⟩
    have := Device.attention_forced (by_layer i hi).2.2.1 (cover k hi) (site_data k hi hW) h2 H (rows_forced k hi hW F h1 H hX hg hj)
      ⟨by values [val_given]; exact ((told (numbers_based hW hi)).1 _ hg _ hj).1, within_le o.1.2.2.2.2.2.1 _⟩
    rwa [show (siteAt S B (i + 1)).spans = (site S B).spans from rfl, device_attend k hi (here_row (of_decide_eq_true k).1.2.2.1 H).2.2] at this
  intro c hc y
  have x := (hX t le_rfl).1; have u := before_less k hi ▸ x.x c hc
  have b : |y| ≤ (S.block (i + 1)).middle := abs_add_le' ((abs_mul_le x.carry.2 u.2).trans (by norm_num)) (abs_mul_le le_rfl
    ((abs_sum_le fun g hg => abs_sum_le fun j hj => abs_sum_le fun p hp => abs_sum_le fun d hd => abs_mul_le (att g hg j hj p hp d hd).2 (F.o c hc g hg j hj p hp d hd)).trans_eq (by push_cast; ring)))
  have H := H.update channel (i := c) (by simp; omega)
  have z := h3 _ H.ok
  have sm : (((held (i + 1) "o/back" (tok B [gA, hA, pA, cA]) + 128) * weight (i + 1) "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA]).val W _ = ∑ g ∈ range Dims.queries, ∑ h ∈ range Dims.heads, ∑ p ∈ range 2, ∑ k ∈ range 64,
      attended S (longer S) (S.block (i + 1)) ((longer S).join (i + 1)) (W.weights (i + 1)) X t g h p k * W.weights (i + 1) "o" [c, g, h, p, k] :=
    H.sum gA gA_size fun g hg H => H.sum hA hA_size fun k hk H => H.sum pA rfl fun p hp H => H.sum cA rfl fun d hd H => by
      values [List.foldr_nil, H.tok]
      simp [(att g hg k hk p hp d hd).1]
  values [output, sm, H.tok, Nat.add_sub_cancel, x.carry.1, u.1] at z
  exact ⟨eq_of_small z (hW.small ..) (b.trans (o.2.2.2.1.trans (by norm_num))), b⟩

theorem tables_one (k : ok S P B) {Format} : ∀ x ∈ (body S P).tabs B, x.One (data S P B) Format := by
  intro x m
  obtain ⟨i, hi, m⟩ := List.mem_flatMap.1 m
  have hi := Nat.le_of_lt_succ (List.mem_range.1 hi)
  rcases List.mem_cons.1 m with rfl | m
  · exact Ten.Norm.rest_one (last_ok k hi) (by unfold source; split <;> simp)
  obtain _ | i := i; · cases m
  obtain ⟨b, sh, dv, -⟩ := (of_decide_eq_true k).2 i hi
  obtain ⟨⟨-, o, -, v, -⟩, ⟨ni, -⟩, kh, -⟩ := of_decide_eq_true b
  have half {H : Half} {name sum} (o : H.ok sum) {W e} (he : Ok e) (b : Based (H.data sum (i + 1) name) W) : let x := (Ten.given (i + 1) (name ++ "times") (each [H.axis])).val W e; 0 ≤ x ∧ x ≤ 127 := by
    have := he H.axis; have := of_decide_eq_true o
    simpa using (H.told o b (g := e H.axis) (by simp at *; omega)).2.2.1
  simp only [i.succ_ne_zero, if_false, List.cons_append, List.nil_append, List.mem_cons, List.mem_append, List.mem_map, Option.mem_toList] at m
  rcases m with rfl | rfl | rfl | rfl | ⟨R, r, rfl⟩ | m
  · exact queries_one sh (apart (by unfold turned; split <;> simp [angle, queries, tab, cell]))
  · exact Ten.keys_one v (of_decide_eq_true o).2.2.1 (apart (by unfold turned; split <;> simp [angle, Ten.keys, tab, cell]))
  · refine Ten.Norm.inner_one ni fun x m => ?_
    obtain ⟨R, r, rfl⟩ := Option.mem_map.1 m
    exact ⟨by have := R.sizes b r; dsimp only; omega, fun n m' => by rw [names_form m']; simp [shares, cell]⟩
  · exact neurons_one (of_decide_eq_true (kh _ (.head _))).1 (.inl rfl) (by simp [plainSum, onFeatures, featured, Ten.neurons, tab, cell]) (by simp) fun W e he b => half (kh _ (.head _)) he (told (numbers_based b hi)).2.1
  · exact neurons_one (of_decide_eq_true (kh _ (mem_halves r))).1 (.inr rfl) (by simp [Half.on, Ten.neurons, tab, cell]) (by simp) fun W e he b => half (kh _ (mem_halves r)) he ((told (numbers_based b hi)).2.2 R r)
  · exact Device.tabs_one dv x m
/-- The rows up to t of each layer. -/
theorem carried (k : ok S P B) {u : ℕ → ℕ → ℤ} (hW : Based (data S P B) W) (hF : (Ten.body S).Format W.weights) (lay : ∀ i ≤ S.layers.size, (layer S P B i).Hold W)
    (hu : ∀ r ≤ t, ∀ c ≤ channel.top, W embedded [a, s, r, c] = u r c ∧ |u r c| ≤ (2 ^ (S.embedding - 1) : ℕ)) (H : Here B a s t e) (i) :
    i ≤ S.layers.size → ∀ r ≤ t, Streams S P W i a s r (chunked S (longer S) W.weights u i r) := by
  have o := (of_decide_eq_true k).1.1; have := (here_row (of_decide_eq_true k).1.2.2.1 H).2.2
  have norm {i r e' V} (hi) (H : Here B a s r e') (hV) : Streams S P W i a s r ((S.outer i).row (S.code.bits + 3) V) :=
    have x := Ten.Norm.outer_forced (last_ok k hi) hW H ((lay i hi).of_all (.head _)) hV
    last_row (P := P) ▸ ⟨x, Ten.features_forced hW H (fun e he => ((lay i hi).of_all (.tail _ (.head _)) e he).zero _ (.head _)) fun c hc n hn => by
      rw [x.code c hc]; exact less_bits (x.bits c hc) (by have := of_decide_eq_true (last_ok k hi); omega) hn (by omega) (by rw [last_less, zero_add])⟩
  induction i with
  | zero =>
    exact fun hi r hr => (H.move (r := r) (by omega)).elim fun e H => norm hi H fun c hc => (hu _ hr c (Nat.le_sub_one_of_lt hc)).imp_right
      (·.trans (by have := of_decide_eq_true o; exact_mod_cast Nat.pow_le_pow_right two_pos (show S.embedding - 1 ≤ 57 by omega)))
  | succ i ih =>
    refine fun hi r hr => (H.move (r := r) (by omega)).elim fun e H => ?_
    have F := facts o hF hi; have T := (told (numbers_based hW hi)).2
    have l {R} (m) := (lay _ hi).of_all (R := R) (.tail _ (.tail _ m))
    rw [if_neg i.succ_ne_zero] at l
    exact norm hi H (block_forced ((of_decide_eq_true k).2 i hi).1 hW T.1 T.2 (laid_facts F) (l (.tail _ (.tail _ (.tail _ (.head _))))) H
      (middle_forced k hi hW F (l (.head _)) (l (.tail _ (.head _))) (fun e he => (l (.tail _ (.tail _ (.head _))) e he).zero _ (.head _)) H fun r m => ih (by omega) r (by omega)))
/-- **Under any settings and plan that pass the check, the function pays its debts for soundness.** -/
theorem forced (k : ok S P B) : (body S P).Forced B := by
  refine ⟨fun W b h => ⟨W, b, rfl, h⟩, tables_one k, fun W u e n he hW hF h hn hu => ?_⟩
  rw [row_eq]
  intro t ht
  have H : Here B (e B.card) (e B.slot) t e := ⟨he, rfl, rfl, rfl⟩
  have all (i) (hi : i ≤ S.layers.size) : Streams S P W i (e B.card) (e B.slot) t (stream S W.weights u i t) := stream_eq (of_decide_eq_true k).1.2.1 ▸
    carried k hW hF (fun i hi => h.of_all (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)) (fun r m => hu r (by omega)) H i hi t le_rfl
  refine ⟨fun c (hc : c ≤ S.code.features * S.code.columns - 1) => ?_, fun c hc i (hi : i < S.layers.size + 1) => have x := last_less ▸ (all i (by omega)).1.x c ((Nat.lt_succ_of_le hc).trans_eq channel_size); ⟨x.1, x.2.trans (by norm_num), ?_⟩⟩
  · have z := S.code.sizes; have := Nat.mul_pos z.2.2.2.1 z.2.2.1
    have m : c / S.code.columns < S.code.features := (Nat.div_lt_iff_lt_mul z.2.2.1).2 (by omega)
    have := (all _ le_rfl).2 _ m _ (Nat.mod_lt c z.2.2.1)
    rw [Nat.div_add_mod] at this
    simp only [body, flat]
    exact ⟨this, (Coding.abs_feature _ m _).trans (by norm_num)⟩
  simp only [body, flat]
  split_ifs
  · simp
  · have := (all (i - 1) (by omega)).1.capped
    values [Ten.Norm.capped, Ten.Norm.scale, H.tok, String.reduceAppend]
    exact ⟨this.1, this.2.1, by omega⟩
end KL.Every
