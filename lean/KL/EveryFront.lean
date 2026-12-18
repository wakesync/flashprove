-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryFront.lean: q, k, v and the neurons of a layer are forced. After KL/TenFront. -/
import KL.EveryRun
import KL.TenForced
namespace KL.Every
open Finset Function Spec Ints Ten
open Nemotron (tok each update_other val_two row)
open Llama (pA cA member atStart pastStart)
variable {W : World} {e : Env} {B : Batch} {a s t i : ℕ} {S : Settings} {P : Plan} {X : ℕ → Row}

theorem here_row (z : (site S B).ok) (H : Here B a s t e) : e B.span = t / 32 ∧ e pos = t % 32 ∧ t < 32 * B.spans := by
  have := H.row; have := H.ok pos; have := H.ok B.span; have : 48 < B.spans := z.2.2.2.2.2.2.1; simp [row] at *; omega
theorem val_public (k : ok S P B) (hW : Based (data S P B) W) (H : Here B a s t e) : let n := 64 * (t % (longer S).chunk) + e cA
    ((angle P B "cos").val W e = S.cos.getD n 0 ∧ (angle P B "sin").val W e = S.sin.getD n 0) ∧ (Ten.given 0 "warmth" [.on [B.span, pos]]).val W e = (longer S).warm t ∧
    (atStart B).val W e = (if t = 0 then 1 else 0) ∧ (pastStart B).val W e = 1 - (if t = 0 then 1 else 0) := by
  obtain ⟨-, -, z, -, p, -⟩ := (of_decide_eq_true k).1
  obtain ⟨h1, h2, h3⟩ := here_row z H; obtain ⟨p0, ⟨n, p1 : B.spans = _⟩, p2⟩ := of_decide_eq_true p; have p4 : B.packed = false := z.2.2.1
  have m := Nat.mod_lt (t / 32) p0; have c := H.ok cA
  have d : t / 32 / P.turns < n := Nat.div_lt_of_lt_mul (by omega)
  have := Nat.zero_lt_of_lt d
  have an (key) : (angle P B key).val W e = W ⟨.data, 0, key⟩ [32 * (t / 32 % P.turns) + t % 32, e cA] := by
    generalize hy : W _ _ = y
    refine (H.sum (P.run B) (n := n) (f := fun u => if u = t / 32 / P.turns then y else 0) (by simp [p1, Nat.mul_div_cancel_left _ p0]; omega) fun u _ H => ?_).trans (by simp [d])
    refine (H.sum P.turn (n := P.turns) (f := fun v => if v = t / 32 % P.turns then if u = t / 32 / P.turns then y else 0 else 0) (by simp; omega) fun v hv _ => ?_).trans (by simp [m])
    have : t / 32 = u * P.turns + v ↔ v = t / 32 % P.turns ∧ u = t / 32 / P.turns :=
      ⟨fun q => by rw [q, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv, add_comm, Nat.add_mul_div_right _ _ p0, Nat.div_eq_of_lt hv]; simp, fun q => by rw [q.1, q.2, mul_comm, Nat.div_add_mod]⟩
    simp [Nat.sub_add_cancel p0, h1, h2, mul_comm P.turns, this]
    by_cases v = t / 32 % P.turns <;> simp [*]
  have same : (32 * (t / 32 % P.turns) + t % 32) % (longer S).chunk = t % (longer S).chunk := by
    rcases p2 with (q : _ = B.spans) | q
    · rw [Nat.mod_eq_of_lt (a := t / 32) (by omega), Nat.div_add_mod]
    · rw [add_comm, ← Nat.mod_mul]; exact Nat.mod_mod_of_dvd _ q
  have q := hW.data
  simp only [data, small, List.cons_append, List.forall_mem_cons] at q
  refine ⟨⟨(an _).trans ((q.2.1 _ (by simp at *; omega)).trans (by simp [same])), (an _).trans ((q.2.2.1 _ (by simp at *; omega)).trans (by simp [same]))⟩, ?_, ?_⟩
  · exact (q.2.2.2.1 _ (by simp; omega)).trans (by simp [h1, h2, Nat.div_add_mod])
  · simp [atStart, pastStart, byPosition, p4, show e B.span = 0 ∧ e pos = 0 ↔ t = 0 by omega]
theorem numbers_based (hW : Based (data S P B) W) (hi : i < S.layers.size) : Based (numbers S P (i + 1)) W :=
  hW.mono fun _ m => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, m⟩)))
/-- The public numbers of a layer. -/
theorem told (hW : Based (numbers S P i) W) : let L := S.block i; (∀ g < Dims.queries, ∀ h < Dims.heads, W ⟨.data, i, "o"⟩ [g, h] = L.scale.getD (Dims.heads * g + h) 0 * 2 ^ (device S P i).more ∧ ∀ c < 64,
    W ⟨.data, i, "q"⟩ [g, h, c] = L.q.scale.getD (64 * (Dims.heads * g + h) + c) 0 ∧ W ⟨.data, i, "k"⟩ [h, c] = L.k.scale.getD (64 * h + c) 0) ∧
    Based (L.plain.data (S.bound L.plain) i "") W ∧ ∀ R ∈ L.router, Based (R.half.data (S.bound R.half) i "routed_") W := by
  have q := hW.data
  simp only [numbers, List.cons_append, List.forall_mem_cons, Ten.listed] at q
  have sc (A : Array ℤ) (n : ℕ) (x : ℤ) : (A.map (· * x)).getD n 0 = A.getD n 0 * x := by by_cases h : n < A.size <;> simp [h]
  refine ⟨fun g _ h _ => ⟨(q.2.2.1 _ (by simp; omega)).trans ((sc ..).trans (congrArg (· * _) ?_)), fun c _ => ⟨(q.1 _ (by simp; omega)).trans ?_, (q.2.1 _ (by simp; omega)).trans ?_⟩⟩,
    hW.mono fun x m => by simp [numbers, m], fun R r => hW.mono fun x m => by simp [numbers, Option.mem_def.1 r, m]⟩ <;> congr 1 <;> simp [KL.flat, volume, Nat.sub_add_cancel Dims.sizes.2.2.1.1] <;> ring
theorem abs_query (k : ok S P B) (hi : i < S.layers.size) {y : ℕ → ℤ} {n p c} (hp : p < 2) (hy : ∀ p < 2, |y p| ≤ Dims.most) : let L := S.block (i + 1)
    let x := L.q.scale.getD n 0 * if L.rotary then rotated S L (t % (longer S).chunk) y p c else (longer S).warm t * y p; |x| ≤ 2 ^ 63 ∧ |round x (shift S (i + 1))| ≤ 2 ^ 54 + 1 := by
  obtain ⟨o, -, -, -, -, wm, -⟩ := (of_decide_eq_true k).1
  have q := (of_decide_eq_true (S.block_ok o hi)).1.1; have q' := of_decide_eq_true q
  intro L x
  unfold x shift; split; · exact abs_rotated o q hp hy
  have := abs_mul_le (within_le q'.1 n) (abs_mul_le (within_le wm ((t + (longer S).offset) / (longer S).chunk)) (hy p hp)); have m := Dims.most_le; have u := q'.2.2.2
  exact ⟨this.trans (by omega), abs_round (this.trans (by have := two_pow_le (Nat.le_add_right (S.block (i + 1)).q.shift (longer S).bits); rw [pow_add] at u; omega))⟩
theorem query_eq {w g h p c} : let L := S.block i; let y p := Ten.sums S w X "q" t [g, h, p, c]; query S (longer S) L w X t g h p c =
    round (L.q.scale.getD (64 * (Dims.heads * g + h) + c) 0 * if L.rotary then rotated S L (t % (longer S).chunk) y p c else (longer S).warm t * y p) (shift S i) := by
  simp only [query, shift]; split <;> rfl
theorem abs_score (k : ok S P B) (hi : i < S.layers.size) {w} (F : Facts S (S.block (i + 1)) w) (t r) {g h} (hg : g < Dims.queries) (hh : h < Dims.heads) : |score S (longer S) (S.block (i + 1)) w X t g h r| ≤ 2 ^ 126 :=
  have ok := (of_decide_eq_true k).1.1; have o := (of_decide_eq_true (S.block_ok ok hi)).1
  (abs_mul_le o.2.2.1 (abs_sum_le fun _ hp => abs_sum_le fun _ hc => abs_mul_le (query_eq ▸ (abs_query k hi hp fun _ m => F.sums X t hg hh m hc).2)
    (abs_rotated ok o.2.1 hp fun _ m => F.opened X r (by simp) (.inl rfl) hh m hc).2)).trans (by norm_num)
theorem val_sums (k : ok S P B) (hW : Based (data S P B) W) (H : Here B a s t e) {L : Block}
    (hf : ∀ j < S.code.features, ∀ c < S.code.columns, W ⟨.cell, i, "stream/features"⟩ [a, s, t, S.code.columns * j + c] = S.code.feature (fun c => (X t).code c / 8) j c)
    (hx : ∀ c < Dims.width, W ⟨.cell, i, "stream/x"⟩ [a, s, t, c] = halfSteps (S.code.bits + 3) L.before ((X t).code c)) : let w := W.weights (i + 1)
    (sumsOf S B (i + 1) "q" [gA, hA, pA, cA]).val W e = Ten.sums S w X "q" t [e gA, e hA, e pA, e cA] ∧ (openedOf S B (i + 1) "k").val W e = opened S w X "k" t [e hA, e pA, e cA] ∧
      (valueOf S L B (i + 1)).val W e = valueSum S L w X t [e hA, e pA, e cA] := by
  have sm (key) {us} (ho) : (sumsOf S B (i + 1) key us).val W e = Ten.sums S (W.weights (i + 1)) X key t (us.map e) := val_line H ho hf
  have op (key) : (openedOf S B (i + 1) key).val W e = opened S (W.weights (i + 1)) X key t [e hA, e pA, e cA] := by
    values [openedOf, (val_public k hW H).2.2, sm key (us := [hA, pA, cA]) (by simp), opened]
    split_ifs <;> simp
  refine ⟨sm _ (by simp), op _, ?_⟩
  have sm : _ = dot _ fun k => W.weights (i + 1) "v" ([e hA, e pA, e cA] ++ k) := H.sum (W := W) channel (x := held (i + 1 - 1) "stream/x" (tok B [channel]) * weight (i + 1) "v" (each [hA, pA, cA, channel])) channel_size
    fun c m H => show _ = halfSteps (S.code.bits + 3) L.before ((X t).code c) * _ by values [H.tok, Nat.add_sub_cancel, hx c m]; simp
  rw [valueOf, valueSum]; split; · exact op _
  values [(val_public k hW H).2.2, sm]
  split_ifs <;> simp
theorem val_turned (k : ok S P B) (hi : i < S.layers.size) (hW : Based (data S P B) W) (H : Here B a s t e) {x y : ℕ → ℤ} (hx : ∀ u < 2, W ⟨.cell, i + 1, "q/sum"⟩ [a, s, t, e gA, e hA, u, e cA] = x u)
    (hy : ∀ u < 2, W ⟨.cell, i + 1, "k/sum"⟩ [a, s, t, e hA, u, e cA] = y u) : let L := S.block (i + 1); let G := longer S
    (turned S P B (i + 1) "q" [gA, hA] (Ten.given 0 "warmth" [.on [B.span, pos]])).val W e =
      L.q.scale.getD (64 * (Dims.heads * e gA + e hA) + e cA) 0 * (if L.rotary then rotated S L (t % G.chunk) x (e pA) (e cA) else G.warm t * x (e pA)) ∧
    (turned S P B (i + 1) "k" [hA] 1).val W e = L.k.scale.getD (64 * e hA + e cA) 0 * rotated S L (t % G.chunk) y (e pA) (e cA) := by
  have pb := val_public k hW H; have hp : e pA < 2 := Nat.lt_succ_of_le (H.ok pA)
  have T := ((told (numbers_based hW hi)).1 _ (gA_lt H.ok) _ (hA_lt H.ok)).2 _ (Nat.lt_succ_of_le (H.ok cA))
  by_cases R : (S.block (i + 1)).rotary
  · values [turned, R, if_true, String.reduceAppend, H.tok, pb.1, val_given, T, rotated, hx _ hp, hy _ hp, hx 0 (by omega), hx 1 (by omega), hy 0 (by omega), hy 1 (by omega)]
    rcases show e pA = 0 ∨ e pA = 1 by omega with p | p <;> simp [p]
  · values [turned, R, Bool.false_eq_true, if_false, String.reduceAppend, H.tok, pb.2.1]
    values [val_given, T, rotated, R, Bool.false_eq_true, if_false, hx _ hp, hy _ hp, one_mul]
theorem project_forced (k : ok S P B) (hi : i < S.layers.size) (hW : Based (data S P B) W) (F : Facts S (S.block (i + 1)) (W.weights (i + 1))) (h : (project S P B (i + 1)).Hold W) (H : Here B a s t e)
    (hf : ∀ j < S.code.features, ∀ c < S.code.columns, W ⟨.cell, i, "stream/features"⟩ [a, s, t, S.code.columns * j + c] = S.code.feature (fun c => (X t).code c / 8) j c)
    (hx : ∀ c < Dims.width, let x := halfSteps (S.code.bits + 3) (S.block (i + 1)).before ((X t).code c); W ⟨.cell, i, "stream/x"⟩ [a, s, t, c] = x ∧ |x| ≤ 2 ^ 14 + 7) :
    let L := S.block (i + 1); let w := W.weights (i + 1); ∀ g < Dims.queries, ∀ h < Dims.heads, ∀ p < 2, ∀ c < 64, W ⟨.cell, i + 1, "q"⟩ [a, s, t, g, h, p, c] = query S (longer S) L w X t g h p c ∧
      W ⟨.cell, i + 1, "k"⟩ [a, s, t, h, p, c] = key S (longer S) L w X t h p c ∧ W ⟨.cell, i + 1, "v"⟩ [a, s, t, h, p, c] = value S L w X t h p c := by
  intro L w g hg j hj
  have ok := (of_decide_eq_true k).1.1; have o := S.block_ok ok hi; have bv {p c} := F.value X (p := p) (c := c) o t (fun c m => (hx c m).2) hj; have o := (of_decide_eq_true o).1
  have at4 (p) (hp : p < 2) (c) (hc : c < 64) : ∃ e, Here B a s t e ∧ e gA = g ∧ e hA = j ∧ e pA = p ∧ e cA = c :=
    ⟨_, (((H.update gA (i := g) (by simp; omega)).update hA (i := j) (by simp; omega)).update pA (i := p) (by simp; omega)).update cA (i := c) (by simp; omega), by simp⟩
  have bq {p c} (hp : p < 2) (hc : c < 64) : |Ten.sums S w X "q" t [g, j, p, c]| ≤ Dims.most := F.sums X t hg hj hp hc
  have bk {p c} (hp : p < 2) (hc : c < 64) : |opened S w X "k" t [j, p, c]| ≤ Dims.most := F.opened X t (by simp) (.inl rfl) hj hp hc
  have st (p) (hp : p < 2) (c) (hc : c < 64) : W ⟨.cell, i + 1, "q/sum"⟩ [a, s, t, g, j, p, c] = Ten.sums S w X "q" t [g, j, p, c] ∧
      W ⟨.cell, i + 1, "k/sum"⟩ [a, s, t, j, p, c] = opened S w X "k" t [j, p, c] ∧ W ⟨.cell, i + 1, "v/sum"⟩ [a, s, t, j, p, c] = valueSum S L w X t [j, p, c] := by
    obtain ⟨e, H, rfl, rfl, rfl, rfl⟩ := at4 p hp c hc
    have z : Zero _ W e := ((h e H.ok).of_all (.tail _ (.tail _ (.head _)))).zero
    values [H.tok, val_sums k hW H hf fun c m => (hx c m).1] at z
    exact ⟨eq_of_small z.2.1 (hW.small ..) ((bq hp hc).trans (Dims.most_le.2.trans (by norm_num))), eq_of_small z.2.2.1 (hW.small ..) ((bk hp hc).trans (Dims.most_le.2.trans (by norm_num))), eq_of_small z.2.2.2 (hW.small ..) ((bv hp hc).trans (by norm_num))⟩
  intro u hp c hc
  obtain ⟨e, H, rfl, rfl, rfl, rfl⟩ := at4 u hp c hc
  have tn := val_turned k hi hW H (fun u m => (st u m _ hc).1) fun u m => (st u m _ hc).2.1
  have q := queries_forced ((h e H.ok).of_all (.head _)) ((of_decide_eq_true k).2 i hi).2.1 (tn.1 ▸ (abs_query k hi hp fun _ m => bq m hc).1.trans (by norm_num))
  have kv := Ten.keys_forced o.2.2.2.1 ((h e H.ok).of_all (.tail _ (.head _))) (of_decide_eq_true o.2.1).2.2.1 (tn.2 ▸ (abs_rotated ok o.2.1 hp fun _ m => bk m hc).1.trans (by norm_num))
    (by values [H.tok, st _ hp _ hc]; exact (bv hp hc).trans (by norm_num))
  have z := ((h e H.ok).of_all (.tail _ (.tail _ (.head _)))).zero _ (.head _)
  values [H.tok, tn, st _ hp _ hc] at z q kv
  rw [kv.2] at z
  exact ⟨q.trans query_eq.symm, kv.1, eq_of_small z (hW.small ..) ((Value.abs_of o.2.2.2.1 _).2.trans (by norm_num))⟩

/-! ## The plan -/
theorem site_data (k : ok S P B) (hi : i < S.layers.size) (hW : Based (data S P B) W) : Based ((device S P (i + 1)).data (siteAt S B (i + 1)) (pieces S P B (i + 1))) W := hW.mono fun _ m => by
  have n : i < P.layers.size := (of_decide_eq_true k).1.2.2.2.2.2.2 ▸ hi
  have all {x : Site × List Piece} (a : x ∈ grounds S P B) : x.1.data x.2 ⊆ data S P B := fun _ m => (List.mem_append.1 m).elim
    (fun m => List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨x, a, m⟩))) fun m => List.mem_append_right _ (List.map_subset _ (fun _ m => List.mem_flatMap.2 ⟨x, a, m⟩) m)
  rcases List.mem_append.1 m with m | m; · exact all (x := (_, _)) (List.mem_dedup.2 (List.mem_flatMap.2 ⟨i, List.mem_range.2 n, .head _⟩)) m
  unfold Device.leading at m; split_ifs at m with u; · cases m
  exact all (x := ((siteAt S B (i + 1)).lead, [.lead])) (List.mem_dedup.2 (List.mem_flatMap.2 ⟨i, List.mem_range.2 n, List.mem_cons_of_mem _ (by simp [Device.leading, u])⟩)) (by simpa using m)
theorem cover (k : ok S P B) (hi : i < S.layers.size) : (device S P (i + 1)).Covers (siteAt S B (i + 1)) (pieces S P B (i + 1)) :=
  have k := of_decide_eq_true k; have c := of_decide_eq_true (k.2 i hi).2.2.2.1
  ⟨Site.cover (Z := siteAt S B (i + 1)) k.1.2.2.1 rfl c.2.1 c.2.2.2.1 c.1 c.2.2.1, ⟨rfl, by simp only [device, siteAt]; split <;> simp⟩, fun h => Site.cover_lead (c.2.2.2.2.1 h), c.2.2.2.2.2⟩
theorem stream_eq (h : S.longer.isSome) : stream S = chunked S (longer S) := by
  obtain ⟨G, h⟩ := Option.isSome_iff_exists.1 h; simp [stream, longer, h]
theorem laid_facts {w} (F : Facts S (S.block i) w) : Facts S (laid S P i) w := ⟨F.q, F.kv, F.v, F.o, F.router, F.halves⟩
theorem last_ok (k : ok S P B) (hi : i ≤ S.layers.size) : (last S P i).ok (S.code.bits + 3) := by
  cases i; exacts [(of_decide_eq_true (of_decide_eq_true k).1.1).2.2.2.2.1, (of_decide_eq_true ((of_decide_eq_true k).2 _ hi).1).2.1.2.1]
theorem last_less : (last S P i).less = (S.outer i).less := by cases i <;> rfl
theorem last_row : (last S P i).row = (S.outer i).row := by cases i <;> rfl

/-- KL/TenForced's, on the data that it reads. -/
theorem block_forced {L : Block} (k : L.ok S) (hW : Based (data S P B) W) (Tp : Based (L.plain.data (S.bound L.plain) i "") W) (Tr : ∀ R ∈ L.router, Based (R.half.data (S.bound R.half) i "routed_") W)
    (F : Facts S L (W.weights i)) (h : (block L B i).Hold W) (H : Here B a s t e) {V : ℕ → ℤ} (hV : ∀ c < Dims.width, W ⟨.cell, i, "middle"⟩ [a, s, t, c] = V c ∧ |V c| ≤ L.middle) :
    ∀ c < Dims.width, W ⟨.cell, i, "end"⟩ [a, s, t, c] = ending L (W.weights i) V c ∧ |ending L (W.weights i) V c| ≤ 2 ^ 57 := fun c hc => by
  obtain ⟨-, ⟨ni, -, hs, kr⟩, kh, km, ke⟩ := of_decide_eq_true k
  have hs := (of_decide_eq_true hs).2; have k' := k
  have code := Ten.Norm.inner_forced ni H (h.of_all (.head _)) (h.of_all (.tail _ (.head _))) fun c m => (hV c m).imp_right (·.trans km)
  have inp := L.sums k (W.weights i) V
  have h5 := h.of_all (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have ft := Ten.features_forced hW H (n := (L.inner.code (L.code.bits + 3) V · / 8)) (fun e he => (h5 e he).zero _ (.head _)) fun c m k hk => by rw [(code c m).2]; exact less_bits (code c m).1 (by have := of_decide_eq_true ni; omega) hk
  have pl {e} (H : Here B a s t e) (key) : (plainSum L B i key).val W e = _ := val_line H (us := [L.plain.axis, member]) (by simp) ft
  have H := H.update channel (i := c) (by simp; omega)
  have p := half_forced (kh _ (.head _)) (hs _ (.head _)).1 Tp (F.halves _ (.head _) _ .nil) (h.of_all (.tail _ (.tail _ (.head _)))) inp.1 (fun e H => ⟨by simp [pl H], by
    have := (h5 e H.ok).zero _ (.tail _ (.head _)); simpa [pl H] using this⟩) H (us := []) (by simp)
  have z := (h5 _ H.ok).zero _ (.tail _ (.tail _ (.head _)))
  have k := abs_add_le' (abs_mul_le (le_refl |L.keep|) (hV c hc).2) p.2
  have h4 := h.of_all (.tail _ (.tail _ (.tail _ (.head _))))
  rcases hr : L.router with _ | R
  · values [hr, Option.elim, p.1, H.tok, (hV c hc).1, ending, add_zero] at z k ke ⊢
    exact ⟨eq_of_small z (hW.small ..) (by omega), k.trans ke⟩
  rw [hr] at h4
  have h6 := Rules.Hold.of_all h4 (.tail _ (.tail _ (.head _)))
  obtain ⟨⟨hj, hot⟩, rf⟩ := router_forced k' (kr R hr) (hW.mono fun _ m => List.mem_singleton.1 m ▸ .head _) (F.router R hr) hr (Rules.Hold.of_all h4 (.head _)) (h.of_all (.tail _ (.head _))) H fun c m => (code c m).2
  have rf := Ten.features_forced hW H (fun e he => (h6 e he).zero _ (.head _)) rf
  have rs {e} (H : Here B a s t e) := val_routed H hj hot (inp.2 R hr).1 rf
  have q := half_forced (kh _ (mem_halves hr)) (hs _ (mem_halves hr)).1 (Tr R hr) (F.halves _ (mem_halves hr) _ (.cons (Nat.le_sub_one_of_lt hj) .nil)) (Rules.Hold.of_all h4 (.tail _ (.head _)))
    (inp.2 R hr).2 (fun e H => by
      have z : Zero _ W e := (h6 e H.ok).zero
      simpa [rs H] using (zero_cons.1 z).2) (H.update expert (Nat.le_sub_one_of_lt hj)) (us := [expert]) (by simp)
  rw [update_other (by simp)] at q
  values [hr, Option.elim, Ten.pick H hj hot, p.1, q.1, H.tok, (hV c hc).1, ending] at z k ke q ⊢
  have k := (abs_add_le' k q.2).trans ke
  exact ⟨eq_of_small z (hW.small ..) (k.trans (by norm_num)), k⟩
end KL.Every
