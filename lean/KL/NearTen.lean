-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NearTen.lean: tests that public curves in integers lie near the real functions. No key asks them. -/
import KL.CardsSays
namespace KL.Says
open KL.Klv KL.Bridge KL.Ends
open StatementLanguage hiding Model Meaning Term
def fullOk (Z : KL.Ten.Settings) (L : KL.Ten.Block) : Bool := 1024 < Z.rows → Z.rows ≤ 8192 ∧ tailOk L.soft ∧ (List.range (Z.dims.heads * Z.dims.queries)).all fun j => 18 * Z.rows * L.soft.weight 0 ≤ L.scale.getD j 0
/-- A layer's curves, and the factors that join segments. -/
def layerOk (Z : KL.Ten.Settings) (i : ℕ) : Bool := let L := Z.block (i + 1)
  ((expOk L.soft ∧ fullOk Z L) ∧ ∀ G ∈ Z.longer, let J := G.join (i + 1); J.weights ≠ [] → Joined.joinOk L.soft J ∧ (¬L.rotary → Joined.context G ≤ G.chunk * 2 ^ J.finer)) ∧
    (∀ H ∈ L.halves, siluOk H.1 (H.1.limit (Z.bound H.1) "gate")) ∧ ∀ R ∈ L.router, sigmoidOk R.sigmoid R.share R.bits
def tenOk (Z : KL.Ten.Settings) : Bool := ∀ i < Z.layers.size, layerOk Z i
theorem head_lt {a b n : ℕ} (h : n < a * b) : a * (n % b) + n / b < a * b := have p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  (Nat.add_lt_add_left (Nat.div_lt_of_lt_mul (mul_comm a b ▸ h)) _).trans_le (Nat.mul_le_mul_left a (Nat.mod_lt n p))
theorem full_of {Z : KL.Ten.Settings} {w i R} (c : 64 * R ≤ Z.cos.size) (e : expOk (Z.block (i + 1)).soft) (f : fullOk Z (Z.block (i + 1))) (k : 1024 < R) : Ints.Full (Ten.layer Z w i).heads (Z.dims.heads * Z.dims.queries) R := by
  have : R ≤ Z.rows := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  obtain ⟨x, y, z⟩ := of_decide_eq_true f (by omega)
  exact ⟨by omega, tail_of y, by rcases (Z.block (i + 1)).soft.near_is with n | n <;> exact le_of_le_of_eq (by norm_num) n.symm,
    fun n m => le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_left 18 this) (exp_of e).1.le) (of_decide_eq_true (List.all_eq_true.1 z _ (List.mem_range.2 (head_lt m))))⟩
theorem ten_follows {Z : KL.Ten.Settings} {base w M i R} (b : base ≠ 0) (c : 64 * R ≤ Z.cos.size) (r : rotaryOk base Z.cos Z.sin) (ok : Z.ok) (F : (KL.Ten.body Z).Format w) (hi : i < Z.layers.size) : let L := Z.block (i + 1)
    expOk L.soft ∧ fullOk Z L → (∀ H ∈ L.halves, siluOk H.1 (H.1.limit (Z.bound H.1) "gate")) → (∀ R ∈ L.router, sigmoidOk R.sigmoid R.share R.bits) →
    ∀ x ∈ [Ints.block [.attention (Ten.mixer base L)], Ten.second L], ∀ q ∈ x.parts.zipIdx, Ints.Follows (Ten.numbers Z w M) R KL.Ten.Dims.width i q.2 (Ints.normed x.before KL.Ten.Dims.width (Ten.scale L.inner L.code)) q.1.operation := by
  intro L ⟨e, f⟩ s g
  have full := full_of (w := w) c e f
  have half (H) (m : H ∈ L.halves) (k) (lt : k < H.1.groups.size * 128) := And.intro (silu_of (s H m) (g := k / 128) (by omega)) (show k / 128 < H.1.groups.size ∧ k % 128 < 128 by omega)
  have K := KL.Ten.facts ok F hi; have y (x : Ints.Stream) := KL.Ten.Block.sums (Z.block_ok ok hi) (w (i + 1)) x.V
  have turn (d s t p x y) (k : (Ten.mixer base L).position = .rotary d s t p x y) : ¬d.negative ∧ IsRotary (d.mantissa * 10 ^ d.exponent) R (p / 2) (fun t c => Z.cos.getD (64 * t + c) 0) (fun t c => Z.sin.getD (64 * t + c) 0) := by
    simp only [Ten.mixer, Ints.forties] at k; split_ifs at k; obtain ⟨rfl, -, -, rfl, -⟩ := Position.rotary.inj k
    obtain ⟨x, y, z⟩ := Decimal.of_whole false base b
    have : IsRotary base R 64 _ _ := (rotary_of r).imp fun _ h => ⟨h.1, fun t m => h.2 t (by omega)⟩
    generalize Decimal.of false base = d at *; subst z
    rw [← Int.toNat_of_nonneg y, zpow_natCast]; push_cast at this; exact ⟨by simp [x], this⟩
  have plain (j lt) := (half _ (.head _) j lt).imp_right fun h (e : ℕ) (_ : e < 1) x => (y x).1 _ _ ((K.halves _ (.head _) [] .nil).short "gate" (.head _) _ h.1 _ h.2)
  cases k : (Z.block (i + 1)).router <;> simp only [L, Ints.block, Ten.second, k, List.forall_mem_cons, List.map, List.zipIdx, Option.toList, Ints.Follows, Ten.numbers, Ten.layer, List.not_mem_nil, false_imp_iff, implies_true, and_true,
    Ints.Input.line, Ints.Route.sum, Ints.routed, Ten.neurons, Ints.line_eq, Option.any, Ten.narrowed]
  exacts [⟨⟨fun _ => ⟨exp_of e, full⟩, turn⟩, fun _ => plain⟩, ⟨⟨fun _ => ⟨exp_of e, full⟩, turn⟩, fun _ => plain, fun _ j lt => (half (_, _, _) (.tail _ (by rw [k]; exact .head _)) j lt).imp_right
    fun h e m x => ((y x).2 _ k).2 _ _ ((K.halves (_, _, [KL.Ten.expert]) (.tail _ (by rw [k]; exact .head _)) [e] (.cons (Nat.le_sub_one_of_lt m) .nil)).short "gate" (.head _) _ h.1 _ h.2), fun _ => ⟨_, sigmoid_of (g _ k)⟩⟩]
theorem joined_near {Z : KL.Ten.Settings} {base w} {M : Model} {G} (g : Z.longer = some G) (h : everyOk base Z M) (tests : tenOk Z) (same : Lineup.meant M.body = Lineup.meant (Every.flat Z)) (F : M.body.Format w) (rows) :
    (Numbers.joined (Joined.numbers Z G w M)).Near (Joined.program Z G base M) rows := by
  rw [everyOk, g, Option.any_some] at h
  obtain ⟨⟨o, b, ⟨some, c⟩, room, few⟩, ⟨r, warm⟩, h⟩ := of_decide_eq_true h
  have form {w} (F : M.body.Format w) : (KL.Ten.body Z).Format w := (congrArg (·.2.2.2.2.1 w) same).mp F
  have deep : M.body.probes = Z.layers.size + 1 := (congrArg (·.2.2.1) same).trans rfl
  unfold Joined.program; intro i hi
  replace hi : i < M.body.probes - 1 := by simpa [shape] using hi
  rw [show (shape ..).layers.getD i [] = _ from layer_at hi]; replace hi : i < Z.layers.size := hi.trans_eq (congrArg (· - 1) deep)
  obtain ⟨wh, jw⟩ := h i hi; obtain ⟨⟨⟨ex, fl⟩, jn⟩, s, g'⟩ := of_decide_eq_true (of_decide_eq_true tests i hi); replace jn := jn G g; replace g := g'
  have mx : let A := Joined.mixer G base (Z.block (i + 1)); A.heads = Z.dims.heads * Z.dims.queries ∧ Joined.chunk A = G.chunk ∧ (A.mask.span = .all → ¬(Z.block (i + 1)).rotary) := by unfold Joined.mixer; split <;> simp [Joined.heads, Joined.chunk, *]
  have wide : M.channels = KL.Ten.Dims.width := (congrArg (·.1.top + 1) same).trans KL.Ten.channel_size
  have half (H) (m : H ∈ (Z.block (i + 1)).halves) (k) (lt : k < H.1.groups.size * 128) := And.intro (silu_of (s H m) (g := k / 128) (by omega)) (show k / 128 < H.1.groups.size ∧ k % 128 < 128 by omega)
  have K := KL.Ten.facts o (form F) hi; have y (x : Ints.Stream) := KL.Ten.Block.sums (Z.block_ok o hi) (w (i + 1)) x.V
  have plain (j lt) := (half _ (.head _) j lt).imp_right fun h (e : ℕ) (_ : e < 1) x => (y x).1 _ _ ((K.halves _ (.head _) [] .nil).short "gate" (.head _) _ h.1 _ h.2)
  refine List.forall_mem_cons.2 ⟨List.forall_mem_singleton.2 ⟨⟨mx.2.1 ▸ some, fun _ => ⟨exp_of ex, by rw [mx.1, mx.2.1]; exact full_of c.ge ex fl⟩, fun v _ _ _ _ _ u => ?_⟩, fun u => have jn := jn (of_decide_eq_true u)
    ⟨fun n m => Joined.joined_of (by rw [mx.2.1] at m; rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩; exacts [wh.1, Nat.zero_lt_of_lt some]) jn.1, mx.2.1 ▸ jw (of_decide_eq_true u), fun z => mx.2.1 ▸ jn.2 (mx.2.2 z)⟩, fun f u => ?_⟩, List.forall_mem_singleton.2 ?_⟩
  iterate 2 revert u; unfold Joined.mixer; by_cases z : (Z.block (i + 1)).rotary <;> simp only [z, Bool.false_eq_true, if_true, if_false] <;> rintro ⟨⟩; rotate_left
  · cases k : (Z.block (i + 1)).router <;> simp only [Ints.block, Ten.second, k, List.forall_mem_cons, List.map, List.zipIdx, Option.toList, Joined.Follows, Ints.Follows, Joined.numbers, Ten.numbers, Ten.layer, List.not_mem_nil, false_imp_iff, implies_true, and_true,
      Ints.Input.line, Ints.Route.sum, Ints.routed, Ten.neurons, shape, Ints.rules, wide, Ints.line_eq, Option.any, Ten.narrowed]
    exacts [fun _ => plain, ⟨fun _ => plain, fun _ j lt => (half (_, _, _) (.tail _ (by rw [k]; exact .head _)) j lt).imp_right
      fun h e m x => ((y x).2 _ k).2 _ _ ((K.halves (_, _, [KL.Ten.expert]) (.tail _ (by rw [k]; exact .head _)) [e] (.cons (Nat.le_sub_one_of_lt m) .nil)).short "gate" (.head _) _ h.1 _ h.2), fun _ => ⟨_, sigmoid_of (g _ k)⟩⟩]
  · obtain ⟨x, y, z⟩ := Decimal.of_whole false base b
    have := rotary_of r; rw [c, Nat.mul_div_cancel_left _ (by omega), ← z] at this
    rw [← Int.toNat_of_nonneg y, zpow_natCast]; push_cast at this; exact ⟨by simp [x], this⟩
  · rintro _ ⟨⟩; have := warm_of warm
    refine ⟨nofun, this.1, fun k m => ?_⟩; convert this.2 k (lt_of_le_of_lt (Nat.le_of_lt_succ m) few) <;> first | rfl | norm_num
end KL.Says
