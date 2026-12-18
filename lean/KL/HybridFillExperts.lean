-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HybridFillExperts.lean: the experts' tables can always be filled. -/
import KL.HybridExperts
namespace KL.Super.Hybrid.ExpertRules
open Finset Function Spec Super.Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries expertWeights val_times
open Nemotron.Axis hiding c
open Nemotron.ExpertRules (line_scale)
open Super.Experts (bytes latentCode braid)
open Hybrid.Experts (rank mem_live)
variable [Shape] [Bytes] {w : Layer} {finer : Bool} {B : Batch} {i : ℕ} {S : Source} {coded : Ex}
def cellKeys : List String := (small 0).keys ++ ["route/table", "route/words", "choice0/table", "choice1/table", "shares/words", "shares/ratio", "routed/table", "routed/total", "after_experts/table", "latent/value",
  "route/score", "routed/gathered", "routed/plus", "latent/out", "latent/features"].map ("experts/" ++ ·)
theorem fill (hB : B.broad) (F : Kept (expertWeights finer) w) (few : Experts.Few) (X : ℕ → ℕ → ℕ → Row) (short : ∀ a s t, Short (X a s t)) : Fills (KeyedAt i cellKeys) fun W =>
    Based data W → W.weights i = w → Coding W B i finer coded → (∀ e, Ok e → Carries S B W (e B.card) (e B.slot) (32 * B.spans) (X (e B.card) (e B.slot))) → (rules B i S coded).Hold W := by
  choose last c pk using Experts.exists_picks few w
  have f := fits
  let N (y) := 2 ^ 24 * ((Experts.latent w y).step * (Experts.latent w y).step)
  let D (y) := ∑ E ∈ Experts.chosen w y, Experts.score w y E
  let A (y l) := ∑ j ∈ range 5, braid (l / 256) j * Experts.down finer w y j (l % 256)
  let lifted (y E n) := Super.coded (bytes finer) 1024 ((Experts.latent w y).feature (latentCode finer)) (w "up") [E / 64, E % 64, n]
  have ok : (small i).ok := small_ok
  have kc : (latentCode finer).ok 11 ∧ (latentCode finer).forms.length = bytes finer := by cases finer <;> decide +kernel
  refine ((Site.fill (B := B) (u := times i (S.x B) "latent" (each [latent]) d) ok (show (small 0).boxed 6656 16 by unfold Site.boxed; decide +kernel)
    (fun a s t l => line width (X a s t).x (w "latent") [l]) le_rfl (v := 0) fun a s t =>
      Experts.latentCut.fits_of (fun l hl => Experts.latent_le F (short a s t) (Nat.le_of_lt_succ hl)) (by decide +kernel)).appendAt (fills_all
    [("experts/route/table", fun | [a, s, t, j, k] => sigmoid.knots.fields (w "router_scale" [j, k] * line width (X a s t).x (w "router") [j, k]) [(42, rank w (X a s t) (64 * j + k) - rank w (X a s t) (last (X a s t)) + 2 ^ 41)] | _ => []),
     ("experts/route/words", fun | [a, s, t] => [(42, rank w (X a s t) (last (X a s t)) + 2 ^ 41)] | _ => []),
     ("experts/choice0/table", fun | [a, s, t, p, j] => [(1, if j = c (X a s t) p / 64 then 1 else 0)] | _ => []),
     ("experts/choice1/table", fun | [a, s, t, p, j] => [(1, if j = c (X a s t) p % 64 then 1 else 0)] | _ => []),
     ("experts/shares/words", fun | [a, s, t, p] => let y := X a s t
                                                    [(31, Experts.score w y (c y p)), (11, w "expert_scale" [c y p / 64, c y p % 64] + 1024), (63, Experts.score w y (c y p) * w "expert_scale" [c y p / 64, c y p % 64] * (N y / D y) + (2 ^ 62 + 2 ^ 43 / 2))] | _ => []),
     ("experts/shares/ratio", fun | [a, s, t] => divided 40 35 (N (X a s t)) (D (X a s t)) | _ => []),
     ("experts/routed/table", fun | [a, s, t, p, n] => mirroring (lifted (X a s t) (c (X a s t) p) n) | _ => []),
     ("experts/routed/total", fun | [a, s, t, l] => clamping 25 22 16 (A (X a s t) l) [] | _ => []),
     ("experts/after_experts/table", fun | [a, s, t, j] => rectifying 13 6 10 (onStream (X a s t) (w "shared_up") [j]) | _ => []),
     ("experts/latent/value", fun | [a, s, t, l] => [(11, (Experts.latent w (X a s t)).code l)] | _ => [])]
    [("experts/route/score", fun | [a, s, t, j, k] => Experts.score w (X a s t) (64 * j + k) | _ => 0), ("experts/routed/gathered", fun | [a, s, t, l] => Experts.gathered finer w (X a s t) l | _ => 0),
     ("experts/routed/plus", fun | [a, s, t, p, n] => max 0 ((lifted (X a s t) (c (X a s t) p) n + 2112) / 2 ^ 12) | _ => 0),
     ("experts/latent/out", fun | [a, s, t, l] => (Experts.latent w (X a s t)).x l | _ => 0), ("experts/latent/features", fun | [a, s, t, k, l] => (Experts.latent w (X a s t)).feature (latentCode finer) k l | _ => 0)]
    (by simp)) (by simp [small, Site.keys])).imp fun W ⟨C, T, U⟩ based hw K hx => ?_
  simp only [List.forall_mem_cons] at T U
  obtain ⟨T1, T2, T3, T4, T5, T6, T7, T8, T9, T0, -⟩ := T
  obtain ⟨U1, U3, U4, U5, U6, -⟩ := U
  have hn {e} (he : Ok e) : In B (e B.card) (e B.slot) (32 * B.spans) e := ⟨he, rfl, rfl, by have := he B.span; have := hB.2.2.2.1; have : e pos ≤ 31 := he _; simp only [row, span_top] at *; omega⟩
  have V (e) : (∀ n, Bits (((small i).value B).bits W e) n) ∧ (small i).Coded B W e ∧ spell (((small i).value B).bits W e) 0 11 = (Experts.latent w (X (e B.card) (e B.slot) (row B e))).code (e latent) := by
    obtain ⟨b, q, -⟩ := T0 ((small i).value B) e _ rfl (vals_tok _)
    have k (v) : 0 ≤ Experts.latentBox.code v ∧ Experts.latentBox.code v < 2 ^ 11 := by simp only [Box.code, Experts.latentBox]; omega
    replace q := q (k _).1 (k _).2
    exact ⟨b, ⟨b _, by rw [Site.x, Ex.val_leaf, vals_tok]; exact (U5 [_, _, _, _] (abs_le.2 ⟨le_trans (by decide) (sub_le_sub_right (k _).1 _), (sub_le_sub_right (k _).2.le _).trans (by decide)⟩)).trans (congrArg (· - 1024) q.symm)⟩, q⟩
  have ft (e) : (features B i).val W e = (Experts.latent w (X (e B.card) (e B.slot) (row B e))).feature (latentCode finer) (e piece) (e latent) := (val_stored ..).trans (U6 _ ((feature_le kc.1 ..).trans (by norm_num)))
  replace C := C (fun e he => by rw [(hx e he).line (hn he) "latent" (each [latent]), vals_each, hw]; rfl) (fun _ => rfl) (fun _ => rfl) fun e _ => (V e).2
  intro e he
  obtain ⟨a, s, n, he, has, hx⟩ : ∃ a s n, In B a s n e ∧ Has B a s n ∧ Carries S B W a s n (X a s) := ⟨_, _, _, hn he, ⟨he _, he _, le_rfl⟩, hx e he⟩
  have L : ∀ e, In B a s n e → (small i).Pins B W e (Experts.latent w (X a s (row B e))) := cut_forces ok (V := fun t l => line width (X a s t).x (w "latent") [l]) (fun _ => rfl) (fun e _ => (V e).2.1) based.small C (fun _ => rfl) (by norm_num) fun e he =>
    ⟨by rw [hx.line he "latent" (each [latent]), vals_each, hw]; rfl, (Experts.latent_le F (short ..) (he.ok latent)).trans (by norm_num)⟩
  have tk {e} (he : In B a s n e) (fs) : vals e (tok B fs) = a :: s :: row B e :: fs.map e := by rw [vals_tok, he.card, he.slot]
  have lt {e} (he : In B a s n e) := (pk (X a s (row B e))).2.1 _ (Nat.lt_succ_of_le (he.ok pick))
  have hi {e} (he : In B a s n e) : (high B i).bits W e 0 = if e home = c (X a s (row B e)) (e pick) / 64 then 1 else 0 := spell_one.symm.trans ((T3 (high B i) e _ rfl (tk he _)).2.1 (by dsimp only; omega) (by dsimp only; omega))
  have lo {e} (he : In B a s n e) (v) : (low B i v).bits W e 0 = if e v = c (X a s (row B e)) (e pick) % 64 then 1 else 0 := spell_one.symm.trans ((T4 (low B i v) e _ rfl (tk he _)).2.1 (by dsimp only; omega) (by dsimp only; omega))
  have hc {e} (he : In B a s n e) : (hot B i).val W e = if 64 * e home + e expert = c (X a s (row B e)) (e pick) then 1 else 0 := by
    have := he.ok expert
    rw [hot, Ex.val_mul, Cell.val_plane, Cell.val_plane, hi he, lo he]; split_ifs <;> omega
  have pair {e} (he : In B a s n e) {j k} (hj : j ≤ 7) (hk : k ≤ expert.top) := (he.update (v := home) hj).update (v := expert) hk
  have hE {e} (he : In B a s n e) := (numbered he.ok).1
  have sr (t) {E} (h : E ∈ Experts.live) := Experts.score_range F (short a s t) h
  have sc {e} (he : In B a s n e) : (score B i).val W e = Experts.score w (X a s (row B e)) (64 * e home + e expert) := by
    have := sr (row B e) (hE he); rw [score, stored, Ex.val_leaf, tk he]; exact U1 [_, _, _, _, _] (abs_le.2 (by dsimp only; omega))
  have sh (t) := Experts.shares_le F (short a s t) few (pk _) (N := N (X a s t)) (T := D (X a s t)) rfl rfl
  have own {e} (he : In B a s n e) : ((shares B i).number 0 31).val W e = Experts.score w (X a s (row B e)) (c (X a s (row B e)) (e pick)) ∧ ((shares B i).number 31 11).val W e = w "expert_scale" [c (X a s (row B e)) (e pick) / 64, c (X a s (row B e)) (e pick) % 64] + 1024 := by
    have := sr (row B e) (lt he); obtain ⟨e1, e2⟩ := mem_live.1 (lt he); have := abs_le.1 (Experts.both F "expert_scale" [home, expert] 640 (l := [c (X a s (row B e)) (e pick) / 64, c (X a s (row B e)) (e pick) % 64]) (by shape))
    exact ⟨(Cell.val_number ..).trans ((T5 (shares B i) e _ rfl (tk he _)).2.1 (by dsimp only; omega) (by dsimp only; omega)), (Cell.val_number ..).trans ((T5 (shares B i) e _ rfl (tk he _)).2.2.1 (by dsimp only; omega) (by dsimp only; omega))⟩
  have dv {e} (he : In B a s n e) := divide_of (n := .num (2 ^ 24) * ((small i).step B * (small i).step B)) (d := .sum pick ((shares B i).number 0 31)) (T6 (ratio B i) e _ rfl (tk he _)).2
    (by simp only [Ex.val_mul, Ex.val_num, (L e he).2.1, N]) ((sum_congr rfl fun p hp => by
      simpa using (own (he.update (v := pick) (Nat.le_of_lt_succ (mem_range.1 hp)))).1).trans ((pk _).sum _)) (sh _).1.1 (sh _).1.2.1 (sh _).1.2.2.1 (sh _).1.2.2.2
  have rd {e} (he : In B a s n e) := round_of (f := 42) (total := 62) (a := (shares B i).number 0 31 * ((shares B i).number 31 11 - 1024) * (ratio B i).number 0 40) (T5 (shares B i) e _ rfl (tk he _)).1 (T5 (shares B i) e _ rfl (tk he _)).2.2.2
    (by rw [Ex.val_mul, Ex.val_mul, Ex.val_sub, (own he).1, (own he).2, Cell.val_number, (dv he).2]; simp) ((sh _).2.1 _ (Nat.lt_succ_of_le (he.ok pick)))
  have up {e} (he : In B a s n e) := abs_le.1 (Experts.up_le (x := X a s (row B e)) F K.1 (lt he) (he.ok neuron))
  have neu {e} (he : In B a s n e) : (∀ t ∈ (tabs B i S)[2]?, t.own.At W e) ∧ (mirrored (routed B i) (plus B i)).val W e = Experts.neuron finer w (X a s (row B e)) (c (X a s (row B e)) (e pick)) (e neuron) := by
    obtain ⟨b, q⟩ := T7 (routed B i) e _ rfl (tk he _); have := lt he; have u := up he
    have v := raised_val (y := (Experts.latent w (X a s (row B e))).feature (latentCode finer)) K.1 this he fun e' h p q => ⟨p ▸ q ▸ hc h, by rw [ft, h.card, h.slot, p]⟩
    rw [hw] at v
    have z := mirror_of (q := plus B i) q v (by rw [plus, stored, Ex.val_leaf, tk he]; exact U4 [_, _, _, _, _] (by simp only [lifted, abs_le]; omega)) (abs_le.2 u)
    exact ⟨fun _ h => Option.some.inj h ▸ laid_of b nofun z, (mirror_forces (b 20) (dvd_of z) (based.small ..) (by rw [v, abs_le]; omega)).trans (by rw [v]; rfl)⟩
  have dn {e} (he : In B a s n e) : (down B i).val W e = Experts.down finer w (X a s (row B e)) (e strand) (e narrow) :=
    (sum_congr rfl fun p hp => by
      have h := he.update (v := pick) (Nat.le_of_lt_succ (mem_range.1 hp)); have := lt h
      rw [Ex.val_mul, share, (rd h).2, sum_experts (g := fun j k => line (neuron.top + 1) (fun n => Experts.neuron finer w (X a s (row B e)) (c (X a s (row B e)) p) n * w "grade" [j, k, n]) (w "down") [j, k, e strand, e narrow]) this fun j hj l hl => by
        rw [← line_scale, val_times fun m hm => by rw [Ex.val_mul, Ex.val_mul, (neu ((pair h hj hl).update hm)).2, hc ((pair h hj hl).update hm)]]; simp [hw]]
      simp [Experts.share, N, D]).trans ((pk _).sum fun E => Experts.share w (X a s (row B e)) E * line (neuron.top + 1) (fun n => Experts.neuron finer w (X a s (row B e)) E n * w "grade" [E / 64, E % 64, n]) (w "down") [E / 64, E % 64, e strand, e narrow])
  have last' : ((others B i S coded).getD 7 {}).At W e ∧ ((tabs B i S).getLast (List.cons_ne_nil _ _)).own.At W e := by
    have hq : e quarter ≤ 3 := he.ok _; have hl : e narrow ≤ 255 := he.ok _
    have ix : vals e (total B i).ixs = [a, s, row B e, 256 * e quarter + e narrow] := by simp [total, he.card, he.slot]
    obtain ⟨b, q⟩ := T8 (total B i) e _ rfl ix
    have v : (Ex.sum strand (datum "super/braid" [quarter, strand] * down B i)).val W e = A (X a s (row B e)) (256 * e quarter + e narrow) := sum_congr rfl fun j hj => by
      have h := he.update (v := strand) (Nat.le_of_lt_succ (mem_range.1 hj))
      rw [Ex.val_mul, dn h, based.datum h.ok (.tail _ (.head _)), show (256 * e quarter + e narrow) / 256 = e quarter by omega, show (256 * e quarter + e narrow) % 256 = e narrow by omega]; simp
    have l : |A (X a s (row B e)) (256 * e quarter + e narrow)| ≤ _ := Experts.braided_le F (short ..) few (by omega) (by omega)
    obtain ⟨z, z'⟩ := clamp_of b q v (by rw [abs_le] at l; omega)
    exact ⟨⟨dvd_of (List.forall_mem_singleton.2 (by
      rw [Ex.val_sub, (clamp_forces (b 65) (dvd_of z) (by rw [v]; omega)).1, v, Ex.val_leaf, ix]; exact sub_eq_zero.2 (U3 [_, _, _, _] ((Experts.gathered_le _).trans (by norm_num))))), nofun, nofun⟩, laid_of b nofun z⟩
  obtain ⟨b1, s1⟩ := T1 (router B i) e _ rfl (tk he _)
  obtain ⟨b2, s2, z2⟩ := T2 (edgeAt B i) e _ rfl (tk he _)
  obtain ⟨b9, s9⟩ := T9 (common B i) e _ rfl (tk he _)
  have g := abs_le.1 (Experts.logit_le F (short a s (row B e)) (hE he)); have nu := (numbered he.ok).2; rw [nu.1, nu.2] at g
  obtain ⟨z1, v1, m1, -⟩ := Curve.fill (a := weights i "router_scale" which * times i (S.x B) "router" which d) Curve.sigmoid_ok b1 s1 (by rw [Ex.val_mul, hx.line he "router" which, val_weights, hw, vals_which])
    ⟨le_trans (by decide) g.1, g.2.trans_lt (by decide)⟩
  have k1 := Experts.rank_range F (short a s (row B e)) (hE he); have k2 := Experts.rank_range F (short a s (row B e)) (pk (X a s (row B e))).1
  replace m1 : spell _ 114 42 = _ - _ + _ := m1 (by dsimp only; omega) (by dsimp only; omega)
  have m2 : spell _ 0 42 = _ + _ := s2 (by dsimp only; omega) (by dsimp only; omega)
  have u9 := abs_le.1 (Experts.shared_le F (short a s (row B e)) (he.ok shared))
  have r9 := rectifier_of (holds := true) (a := timesCoded i (S.features B) "shared_up" (each [shared]) d) b9 s9 (by rw [hx.coded he "shared_up" (each [shared]), vals_each, hw]; rfl) (by simp only [↓reduceIte]; omega)
  have := lt he; have e1 := mem_live.1 this; have q7 := (neu he).1 _ rfl
  refine .all ?_
  simp only [others, tabs, List.map, List.forall_mem_append, List.forall_mem_cons]
  refine ⟨⟨(C e he.ok).of_all (.tail _ (.head _)), laid_of b2 (fun _ => z2 2) ?_, laid_of (T3 (high B i) e _ rfl (tk he _)).1 nofun ?_, laid_of (T4 (low B i every) e _ rfl (tk he _)).1 nofun ?_,
    laid_of (T5 (shares B i) e _ rfl (tk he _)).1 (fun _ => (T5 (shares B i) e _ rfl (tk he _)).2.2.2.2 3) ?_, laid_of (T6 (ratio B i) e _ rfl (tk he _)).1 (fun _ => (T6 (ratio B i) e _ rfl (tk he _)).2.2.2.2 2) (dv he).1, laid_of (V e).1 nofun ?_, last'.1, nofun⟩,
    (C e he.ok).of_all (.head _), laid_of b1 nofun (List.forall_mem_append.2 ⟨?_, z1⟩), q7, laid_of b9 nofun r9, last'.2, nofun⟩
  all_goals simp only [List.forall_mem_cons, Ex.val_sub, sub_eq_zero, Ex.val_sum, Cell.val_plane, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  · have := (b1 156).spell 114 41; have := b1 156 155 (by omega); have q := (pk (X a s (row B e))).2.2 _ (hE he)
    rw [spell_succ] at m1
    exact (sum_congr rfl fun p hp => by simpa using hc (he.update (v := pick) (Nat.le_of_lt_succ (mem_range.1 hp)))).trans (q.trans (by simp only [Nat.reduceAdd] at m1; omega))
  · rw [sum_congr rfl fun j hj => hi (he.update (Nat.le_of_lt_succ (mem_range.1 hj)))]; simp; omega
  · constructor <;> rw [sum_congr rfl fun j hj => lo (he.update (Nat.le_of_lt_succ (mem_range.1 hj))) _] <;> simp <;> omega
  · exact ⟨(own he).1.trans ((sum_experts (g := fun j k => Experts.score w (X a s (row B e)) (64 * j + k)) this fun j hj k hk => by rw [Ex.val_mul, hc (pair he hj hk), sc (pair he hj hk)]; simp).trans (by rw [Nat.div_add_mod])).symm,
      (own he).2.trans (congrArg (· + 1024) (sum_experts (g := fun j k => w "expert_scale" [j, k]) this fun j hj k hk => by rw [Ex.val_mul, hc (pair he hj hk)]; simp [hw]).symm), (rd he).1⟩
  · exact ⟨(V e).2.1.2.trans (by simp; rfl), by rw [ft, K.2, forms_val kc.1 ((V e).1 _) (V e).2.2 (by have := he.ok piece; have := K.1; omega)]⟩
  · have k : (datum "super/count" [home, expert]).val W e = (64 * e home + e expert : ℕ) := by
      simpa [datum] using based.data _ (.head _) [e home, e expert] (by have := he.ok expert; exact .cons (he.ok home) (.cons (by omega) .nil))
    simp only [Ex.val_add, Ex.val_mul, Ex.val_num, Ex.val_ofNat, Cell.val_number, v1, val_weights, hw, vals_which, sc he, k, m1, m2]
    exact ⟨by rw [Experts.score, nu.1, nu.2], by rw [rank, nu.1, nu.2]; ring⟩
end KL.Super.Hybrid.ExpertRules
