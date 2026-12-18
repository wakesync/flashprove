-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridExperts.lean: the experts' tables have one setting, and their rules force the update. After SuperExperts. -/
import KL.HybridCut
import KL.HybridSizes
import KL.SuperExperts
namespace KL.Super.Hybrid.ExpertRules
open Finset Function Spec Super.Axis
open Nemotron hiding Cut Row rectifier rectified Weight times Carries expertWeights anyExpert val_times
open Nemotron.Axis
open Nemotron.ExpertRules (line_scale)
open Super.ExpertRules (router_lay)
open Hybrid.Experts (live mem_live both over_picks)
variable [Shape] {W : World} {B : Batch} {i a s n : ℕ} {e : Env} {S : Source} {r : ℕ → Row} {z coded : Ex} {finer : Bool}
omit [Shape] in
theorem small_ok : (small i).ok := show (small 0).ok by unfold Site.ok; decide +kernel
@[simp] theorem vals_which : vals e which = [e home, e expert] := by simp [which]
theorem sum_experts {g : ℕ → ℕ → ℤ} {c} (hc : c ∈ live) (h : ∀ j ≤ 7, ∀ k ≤ expert.top, z.val W (Function.update (Function.update e home j) expert k) = (if 64 * j + k = c then 1 else 0) * g j k) :
    (Ex.sums [home, expert] z).val W e = g (c / 64) (c % 64) := by
  obtain ⟨p, q⟩ := mem_live.1 hc; have := fits
  refine (sum_congr rfl fun j hj => sum_congr rfl fun k hk => h j (Nat.le_of_lt_succ (mem_range.1 hj)) k (Nat.le_of_lt_succ (mem_range.1 hk))).trans ?_
  rw [sum_eq_single_of_mem (c / 64) (mem_range.2 (Nat.lt_succ_of_le p)) fun j _ _ => sum_eq_zero fun k hk => by have := mem_range.1 hk; rw [if_neg (by omega), zero_mul],
    sum_eq_single_of_mem (c % 64) (mem_range.2 (Nat.lt_succ_of_le q)) fun k hk _ => by have := mem_range.1 hk; rw [if_neg (by omega), zero_mul], if_pos (Nat.div_add_mod ..), one_mul]
theorem numbered (he : Ok e) : let E := 64 * e home + e expert; E ∈ live ∧ E / 64 = e home ∧ E % 64 = e expert := by
  have : e home ≤ 7 := he _; have := he expert; have := fits; simp only [mem_live]; omega
variable [Bytes]
/-- The latent features are those of this kind. -/
def Coding (W : World) (B : Batch) (i : ℕ) (finer : Bool) (coded : Ex) : Prop := piece.top + 1 = Experts.bytes finer ∧ ∀ e, coded.val W e = (forms (Experts.latentCode finer) ((small i).value B) piece).val W e
theorem raised_val {c y} (K : piece.top + 1 = Experts.bytes finer) (hc : c ∈ live) (he : In B a s n e) (h : ∀ e', In B a s n e' → row B e' = row B e → e' pick = e pick →
    (hot B i).val W e' = (if 64 * e' home + e' expert = c then 1 else 0) ∧ (features B i).val W e' = y (e' piece) (e' latent)) :
    (raised B i).val W e = Super.coded (Experts.bytes finer) 1024 y (W.weights i "up") [c / 64, c % 64, e neuron] :=
  sum_experts (g := fun j k => Super.coded (Experts.bytes finer) 1024 y (W.weights i "up") [j, k, e neuron]) hc fun j hj l hl => by
    rw [Super.coded, ← K, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have p := ((he.update (v := home) hj).update (v := expert) hl).update (v := piece) (Nat.le_of_lt_succ (mem_range.1 hk))
    rw [← line_scale, val_times fun m hm => by have := h _ (p.update hm) (by simp) (by simp); rw [Ex.val_mul, this.1, this.2]]; simp
theorem one {D F} (hs : S.named) : ∀ t ∈ tabs B i S, t.One D F := by
  simp only [tabs, List.forall_mem_cons]
  refine ⟨rest_one small_ok (by simp [small, Site.name, cell]), one_of fun W W' e H => ?_, mirror_one ?_, rectifier_one ?_, one_of fun W W' e H => clamp_same H.bits H.bits' H.zero H.zero' (H.outer _ (by
    change Avoids _ _; simp [down, share, rounded, mirrored, plus, datum, times, hot, high, low, routed, shares, total, entry, stored, weights, cell])), by simp⟩
  · obtain ⟨A, p, L, q, r, -, u⟩ := router_lay (y := score B i) H.bits (H.small ..) H.zero
    obtain ⟨A', p', L', q', r', -, u'⟩ := router_lay (y := score B i) H.bits' (H.small' ..) H.zero'
    have o (y) (h : Avoids [cell i "experts/route/table", cell i "experts/route/score"] y) := H.outer y h
    rw [o _ (by simp [times, Source.x, weights, hs.ne "x" "experts/route/table", hs.ne "x" "experts/route/score"]; simp [cell])] at q'
    obtain rfl := same_mod q q' (by omega) (by omega)
    simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_ofNat, r, r', o (weights i "bonus" which) (by simp [weights, cell]), o (datum "super/count" [home, expert]) (by simp [datum, cell]),
      o ((edgeAt B i).number 0 42) (by simp [edgeAt, entry, cell])] at u u'
    exact (L.same L' H.bits H.bits' (by decide)).trans (same_of H.bits H.bits' 114 42 (same_mod u u' ((H.bits.abs_spell 114 42).trans (by norm_num)) ((H.bits'.abs_spell 114 42).trans (by norm_num)))) le_rfl
  · change Avoids _ _; simp [raised, times, hot, high, low, routed, entry, features, stored, weights, cell]
  · change Avoids _ _; simp [timesCoded, times, Source.features, common, entry, weights, hs.ne "features" "experts/after_experts/table"]; simp [cell]

variable (has : Has B a s n) (based : Based data W) (format : Kept (expertWeights finer) (W.weights i)) (hold : (rules B i S coded).Hold W) (hx : Carries S B W a s n r) (K : Coding W B i finer coded)
include hold in
theorem parts (he : Ok e) : (∀ r ∈ others B i S coded, r.At W e) ∧ ∀ t ∈ tabs B i S, t.own.At W e :=
  ⟨fun _ m => (hold e he).of_all (List.mem_append_left _ m), fun _ m => (hold e he).of_all (List.mem_append_right _ (List.mem_map_of_mem m))⟩
include has hold in
theorem picks : ∃ c : ℕ → ℕ → ℕ, ∀ e, In B a s n e → c (row B e) (e pick) ∈ live ∧ (hot B i).val W e = if 64 * e home + e expert = c (row B e) (e pick) then 1 else 0 := by
  have one {t : Cell} {v : Var} {e} (b : Bits (fun k => t.bits W (Function.update e v k) 0) (v.top + 1)) (q : prime ∣ (Ex.sum v (t.plane 0) - 1).val W e) (hv : v.top ≤ 63) :
      ∃ j < v.top + 1, ∀ k < v.top + 1, t.bits W (Function.update e v k) 0 = if k = j then 1 else 0 := by
    have := b.sum
    simp only [Ex.val_sub, Ex.val_sum, Cell.val_plane, Ex.val_one] at q
    exact b.one_hot (by have := zero_of_le q (by omega) (by omega); omega)
  have : ∀ t < n, ∀ p ≤ pick.top, ∃ c ∈ live, ∀ j ≤ 7, ∀ k ≤ expert.top, W (high B i).table [0, a, s, t, p, j] * W (low B i expert).table [0, a, s, t, p, k] = if 64 * j + k = c then 1 else 0 :=
    has.index1 _ fun e he => by
      have f := fits; have u {e} (he : Ok e) := And.intro (laid_at ((parts hold he).1 _ (.tail _ (.tail _ (.head _))))) (laid_at ((parts hold he).1 _ (.tail _ (.tail _ (.tail _ (.head _))))))
      obtain ⟨j, hj, p⟩ := one (t := high B i) (v := home) (fun k hk => (u (ok_at he.ok (mem_range.2 hk))).1.1 0 (by omega)) ((u he.ok).1.2 _ (.head _)) (by simp)
      obtain ⟨k, hk, q⟩ := one (t := low B i expert) (v := expert) (fun k hk => by simpa [Cell.bits, low, entry] using (u (he.ok.update (v := every) (i := k) (by simp; omega))).2.1 0 (by omega)) ((u he.ok).2.2 _ (.head _)) (by omega)
      simp [Cell.bits, high, low, entry, he.card, he.slot] at hj hk p q ⊢
      exact ⟨64 * j + k, mem_live.2 (by omega), fun j' _ k' _ => by rw [p j' (by omega), q k' (by omega)]; split_ifs <;> omega⟩
  choose! c h1 h2 using this
  exact ⟨c, fun e he => ⟨h1 _ he.row _ (he.ok _), by simpa [hot, Cell.bits, high, low, entry, he.card, he.slot] using h2 _ he.row _ (he.ok _) _ (he.ok home) _ (he.ok expert)⟩⟩
include based format hold hx
theorem scored (he : In B a s n e) : let E := 64 * e home + e expert
    (score B i).val W e = Experts.score (W.weights i) (r (row B e)) E ∧ |Experts.score (W.weights i) (r (row B e)) E| ≤ 2 ^ 40 ∧
    (router B i).bits W e 155 = if spell ((edgeAt B i).bits W e) 0 42 - 2 ^ 41 ≤ Experts.rank (W.weights i) (r (row B e)) E then 1 else 0 := by
  intro E
  obtain ⟨-, e1, e2⟩ := numbered he.ok; have : e home ≤ 7 := he.ok _; have := he.ok expert; have := fits
  obtain ⟨o, t⟩ := parts hold he.ok
  simp only [tabs, others, List.forall_mem_cons] at o t
  obtain ⟨b, z⟩ := laid_at t.2.1
  obtain ⟨A, p, -, q, u, l, v⟩ := router_lay (y := score B i) b (based.small ..) z
  have l1 := abs_le.1 (abs_mul_le (both format "router_scale" [home, expert] 128 (l := [e home, e expert]) (by shape)) (row_le (hx.x_le he.row) fun j hj => both format "router" [home, expert, d] (2 ^ 16) (l := [e home, e expert] ++ [j]) (by shape)))
  have l3 := abs_le.1 (both format "bonus" [home, expert] (2 ^ 23) (l := [e home, e expert]) (by shape))
  have k : (datum "super/count" [home, expert]).val W e = E := by simpa [E, datum] using based.data _ (.head _) [e home, e expert] (by shape)
  simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_ofNat, hx.line he "router" which, val_weights, vals_which, u, k, Cell.val_number] at q v l1
  obtain rfl := eq_of_near q (by omega) (abs_le.2 (by omega))
  simp only [Experts.rank, Experts.score, E, e1, e2]
  refine ⟨u, l, ?_⟩
  have := (laid_at o.2.1).1.spell 0 42; have := b.spell 114 41; have := b 155 (by omega); rw [abs_le] at l
  rw [spell_succ] at v; simp only [E, Nat.reduceAdd] at v
  have := zero_of_le v (by omega) (by omega); omega
include has K
/-- The latent row's excess, and what the routed total clamps. -/
theorem braided : (∀ e, In B a s n e → (small i).Over B W e 0 fun l => line width (r (row B e)).x (W.weights i "latent") [l]) ∧ ∀ e, In B a s n e →
    let y := ∑ j ∈ range 5, Experts.braid (e quarter) j * Experts.down finer (W.weights i) (r (row B e)) j (e narrow); (Ex.sum strand (datum "super/braid" [quarter, strand] * down B i)).val W e = y ∧ |y| ≤ 2 ^ 120 := by
  have V {e} (he : Ok e) := laid_at ((parts hold he).1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have f := fits
  have L' :=
    cut_lays (a := a) (s := s) (n := n) (E := 0) small_ok (V := fun t l => line width (r t).x (W.weights i "latent") [l]) (fun _ => rfl) (fun e he => ⟨(V he.ok).1, by
      have := (V he.ok).1.spell 0 11; exact eq_of_small (show _ ∣ _ - (spell _ 0 11 - 1024) by simpa using (V he.ok).2 _ (.head _)) (based.small ..) (abs_le.2 (show _ ≤ spell _ 0 11 - 1024 ∧ spell _ 0 11 - 1024 ≤ _ by omega))⟩) based.small
      (fun e he => .all (List.forall_mem_cons.2 ⟨(parts hold he).2 _ (.head _), List.forall_mem_singleton.2 ((parts hold he).1 _ (.head _))⟩)) (fun _ => rfl) (by norm_num) fun e he =>
      ⟨by rw [hx.line he "latent" (each [latent]), vals_each]; rfl, (row_le (hx.x_le he.row) fun j hj => both format "latent" [latent, d] (2 ^ 16) (by change List.Forall₂ _ [e latent, j] _; shape)).trans (by norm_num)⟩
  have L (e he) : (small i).Pins B W e (Experts.latent (W.weights i) (r (row B e))) := (L' e he).1
  obtain ⟨c, hc⟩ := picks has hold
  have pair {e} (he : In B a s n e) {j k} (hj : j ≤ 7) (hk : k ≤ expert.top) := (he.update (v := home) hj).update (v := expert) hk
  have lt {e} (he : In B a s n e) (p) (hp : p < pick.top + 1) : c (row B e) p ∈ live := by simpa using (hc _ (he.update (v := pick) (i := p) (by omega))).1
  have best {e} (he : In B a s n e) (g : ℕ → ℤ) : ∑ p ∈ range (pick.top + 1), g (c (row B e) p) = ∑ E ∈ Experts.chosen (W.weights i) (r (row B e)), g E := by
    refine over_picks (edge := spell ((edgeAt B i).bits W e) 0 42 - 2 ^ 41) (lt he) (fun E hE => ?_) g
    have h := pair he (j := E / 64) (k := E % 64) (mem_live.1 hE).1 (mem_live.1 hE).2
    have q := (laid_at ((parts hold h.ok).1 _ (.tail _ (.head _)))).2 _ (.head _)
    rw [Ex.val_sub, Ex.val_sum, Cell.val_plane, (scored based format hold hx h).2.2, bits_congr (e := e) (by simp [edgeAt, entry]),
      sum_congr rfl fun p hp => (hc _ (h.update (by simpa [Nat.lt_succ_iff] using hp))).2] at q
    simp only [update_self, update_other, row_update, Nemotron.Axis.home_name, expert_name, pick_name, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Nat.div_add_mod] at q
    exact eq_of_near q ((abs_sum_le (A := 1) fun _ _ => by split_ifs <;> simp).trans (by omega)) (by split_ifs <;> simp)
  have own {e} (he : In B a s n e) : (((shares B i).number 0 31).val W e = Experts.score (W.weights i) (r (row B e)) (c (row B e) (e pick)) ∧ |((shares B i).number 0 31).val W e| ≤ 2 ^ 31) ∧
      ((shares B i).number 31 11 - 1024).val W e = W.weights i "expert_scale" [c (row B e) (e pick) / 64, c (row B e) (e pick) % 64] ∧ |W.weights i "expert_scale" [c (row B e) (e pick) / 64, c (row B e) (e pick) % 64]| ≤ 2 ^ 10 := by
    have o := (parts hold he.ok).1
    simp only [others, List.forall_mem_cons] at o
    obtain ⟨b, z⟩ := laid_at o.2.2.2.2.1
    have q := z _ (.head _); have q' := z _ (.tail _ (.head _)); have l := b.abs_spell 0 31; have l' := b.spell 31 11; have := (hc e he).1; obtain ⟨e1, e2⟩ := mem_live.1 this
    have h := (scored based format hold hx (pair he (j := c (row B e) (e pick) / 64) (k := c (row B e) (e pick) % 64) e1 e2)).2.1
    have k := both format "expert_scale" [home, expert] (2 ^ 10) (l := [c (row B e) (e pick) / 64, c (row B e) (e pick) % 64]) (by shape)
    rw [Ex.val_sub, sum_experts (g := fun j k => Experts.score (W.weights i) (r (row B e)) (64 * j + k)) this fun j hj k hk => by
      rw [Ex.val_mul, (hc _ (pair he hj hk)).2, (scored based format hold hx (pair he hj hk)).1]; simp] at q
    rw [Ex.val_sub, Ex.val_add, sum_experts (g := fun j k => W.weights i "expert_scale" [j, k]) this fun j hj k hk => by rw [Ex.val_mul, (hc _ (pair he hj hk)).2]; simp] at q'
    simp [Nat.div_add_mod] at h q q' ⊢
    exact ⟨⟨eq_of_near q (by omega) (by omega), l⟩, by rw [abs_le] at k; have := zero_of_le q' (by omega) (by omega); omega, k⟩
  have sh {e} (he : In B a s n e) : (share B i).val W e = Experts.share (W.weights i) (r (row B e)) (c (row B e) (e pick)) ∧ |(share B i).val W e| ≤ 2 ^ 19 := by
    have o := (parts hold he.ok).1
    simp only [others, List.forall_mem_cons] at o
    obtain ⟨b, z⟩ := laid_at o.2.2.2.2.1
    obtain ⟨b', z'⟩ := laid_at o.2.2.2.2.2.1
    have k (p) (hp : p < pick.top + 1) := (own (he.update (v := pick) (i := p) (by omega))).1
    have st := (L e he).2; have u : |(Experts.latent (W.weights i) (r (row B e))).step| ≤ 2 ^ 14 := st.2.1
    have f := divide_forces b' z' (by rw [Ex.val_mul, Ex.val_mul, st.1]; exact (abs_mul_le le_rfl (abs_mul_le u u)).trans (by norm_num)) ((abs_sum_le fun p hp => (k p hp).2).trans (by omega))
    refine ⟨?_, rounded_le b⟩
    rw [share, round_forces b (z _ (.tail _ (.tail _ (.head _)))) ((abs_mul_le (abs_mul_le (own he).1.2 ((own he).2.1 ▸ (own he).2.2)) (Cell.val_number .. ▸ b'.abs_spell 0 40)).trans (by norm_num)), Ex.val_mul, Ex.val_mul,
      (own he).1.1, (own he).2.1, Cell.val_number, f, Ex.val_sum, sum_congr rfl fun p hp => (k p (mem_range.1 hp)).1, Experts.share, ← best he]
    simp [st.1]
  have neu {e} (he : In B a s n e) : (mirrored (routed B i) (plus B i)).val W e = Experts.neuron finer (W.weights i) (r (row B e)) (c (row B e) (e pick)) (e neuron) ∧
      |Experts.neuron finer (W.weights i) (r (row B e)) (c (row B e) (e pick)) (e neuron)| ≤ 2 ^ 22 := by
    obtain ⟨b, z⟩ := laid_at ((parts hold he.ok).2 _ (.tail _ (.tail _ (.head _))))
    have ok : (Experts.latentCode finer).ok 11 ∧ (Experts.latentCode finer).forms.length = Experts.bytes finer ∧ Experts.bytes finer ≤ 3 := by cases finer <;> decide +kernel
    obtain ⟨e1, e2⟩ := mem_live.1 (hc e he).1; have := K.1
    have v := raised_val (y := (Experts.latent (W.weights i) (r (row B e))).feature (Experts.latentCode finer)) K.1 (hc e he).1 he fun e' h p q => ⟨p ▸ q ▸ (hc _ h).2, eq_of_small (by
      have := (V h.ok).2 _ (.tail _ (.head _)); rwa [Ex.val_sub, K.2, forms_val ok.1 (V h.ok).1 (L _ h).1 (by have := h.ok piece; omega), p] at this) (based.small ..) ((feature_le ok.1 ..).trans (by norm_num))⟩
    have p := mirror_forces b z (based.small ..) (v ▸ (coded_le (fun _ _ _ _ => feature_le ok.1 ..) fun k hk j hj => both format _ [home, expert, neuron, piece, latent] (2 ^ 7) (by shape)).trans (by omega))
    exact ⟨p.trans (congrArg _ v), (rectify_range (by omega) _).trans (by norm_num)⟩
  have dn {e} (he : In B a s n e) : (down B i).val W e = Experts.down finer (W.weights i) (r (row B e)) (e strand) (e narrow) ∧ |Experts.down finer (W.weights i) (r (row B e)) (e strand) (e narrow)| ≤ 2 ^ 76 := by
    have k (p) (hp : p < pick.top + 1) : let E := c (row B e) p; let g := Experts.share (W.weights i) (r (row B e)) E * line (neuron.top + 1) (fun n => Experts.neuron finer (W.weights i) (r (row B e)) E n * W.weights i "grade" [E / 64, E % 64, n]) (W.weights i "down") [E / 64, E % 64, e strand, e narrow]
        (share B i * Ex.sums [home, expert] (times i (hot B i * (mirrored (routed B i) (plus B i) * weights i "grade" (which ++ each [neuron]))) "down" (which ++ each [strand, narrow]) neuron)).val W (Function.update e pick p) = g ∧
        |g| ≤ 2 ^ 19 * 2 ^ 50 := by
      have h := he.update (v := pick) (i := p) (by omega); have := lt he p hp; obtain ⟨e1, e2⟩ := mem_live.1 this; have u := sh h
      rw [u.1] at u
      refine ⟨?_, abs_mul_le (by simpa using u.2) ((line_le (n := neuron.top) (fun j hj => abs_mul_le (by simpa using (neu (h.update (v := neuron) hj)).2) (both format "grade" [home, expert, neuron] (2 ^ 7) (by shape)))
        fun j hj => both format "down" [home, expert, strand, narrow, neuron] (2 ^ 7) (by clear h; shape)).trans (by omega))⟩
      rw [Ex.val_mul, (sh h).1, sum_experts (g := fun j k => line (neuron.top + 1) (fun n => Experts.neuron finer (W.weights i) (r (row B e)) (c (row B e) p) n * W.weights i "grade" [j, k, n]) (W.weights i "down") [j, k, e strand, e narrow]) this fun j hj l hl => by
        rw [← line_scale, val_times fun m hm => by rw [Ex.val_mul, Ex.val_mul, (neu ((pair h hj hl).update hm)).1, (hc _ ((pair h hj hl).update hm)).2]]; simp]
      simp
    rw [Experts.down, ← best he]
    exact ⟨sum_congr rfl fun p hp => (k p (mem_range.1 hp)).1, (abs_sum_le fun p hp => (k p hp).2).trans (by omega)⟩
  refine ⟨fun e he => (L' e he).2, fun e h => ?_⟩
  have δ (j) (hj : j < 5) := dn (h.update (v := strand) (Nat.le_of_lt_succ hj)); have : e quarter ≤ 3 := h.ok _
  exact ⟨sum_congr rfl fun j hj => by rw [Ex.val_mul, (δ j (mem_range.1 hj)).1, based.datum (ok_at h.ok hj) (.tail _ (.head _))]; simp,
    (abs_sum_le fun j hj => abs_mul_le ((show ∀ q < 4, ∀ j < 5, |Experts.braid q j| ≤ 4 by decide) _ (by omega) j hj) (by simpa using (δ j hj).2)).trans (by norm_num)⟩
theorem gathers : Reads B W a s n (stored B i "experts/routed/gathered" [latent]) latent (fun t => Experts.gathered finer (W.weights i) (r t)) (2 ^ 22) := by
  intro e he l (hl : l ≤ 1023)
  have h := (he.update (v := quarter) (i := l / 256) (by simp; omega)).update (v := narrow) (i := l % 256) (by simp; omega)
  obtain ⟨b, z⟩ := laid_at ((parts hold h.ok).2 _ (List.getLast_mem (List.cons_ne_nil _ _)))
  obtain ⟨v, y⟩ := (braided has based format hold hx K).2 _ h
  simp only [update_self, update_other (show quarter.name ≠ narrow.name by decide), row_update (v := narrow) (by decide) (by decide), row_update (v := quarter) (by decide) (by decide)] at v y
  have p := clamp_forces b z (v ▸ y)
  have q := ((parts hold h.ok).1 _ (List.getLast_mem (List.cons_ne_nil _ _))).zero _ (.head _)
  rw [Ex.val_sub, p.1] at q; rw [v] at p q
  rw [← Experts.gathered.eq_1 finer _ (r _) l] at p q
  exact ⟨by simpa [total, Nat.div_add_mod] using eq_of_small q (based.small ..) (p.2.trans (by norm_num)), p.2⟩
theorem forces (he : In B a s n e) : (update B i).val W e = Experts.update finer (W.weights i) (r (row B e)) (e d) := by
  have g := gathers has based format hold hx K e he
  have h (j) (hj : j ≤ shared.top) : (rectified (common B i) 13 6).val W (Function.update e shared j) = Experts.shared (W.weights i) (r (row B e)) j ∧ |Experts.shared (W.weights i) (r (row B e)) j| ≤ 2 ^ 22 := by
    have h := he.update (v := shared) hj
    obtain ⟨b, z⟩ := laid_at ((parts hold h.ok).2 _ (.tail _ (.tail _ (.tail _ (.head _)))))
    have v := hx.coded (i := i) h "shared_up" (each [shared])
    have p := rectifier_forces b z (v ▸ (onStream_le fun c hc k hk => both format "shared_up" [shared, byte 3, d] _ (by simp only [vals_each, List.map, update_self]; shape)).trans (by norm_num))
    simpa [v, Experts.shared] using p
  rw [update, Ex.val_add, Ex.val_mul, val_times fun j hj => (g j hj).1, val_times fun j hj => (h j hj).1]; simp [Experts.update]
end KL.Super.Hybrid.ExpertRules
