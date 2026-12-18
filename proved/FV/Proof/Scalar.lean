-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- scalar.rs: the laws of the trait, and that both fields keep them. Cf. Rust's library (Copyright The Rust Project Developers; Apache-2.0) for a part. -/
import FV.Gen.Funs
import FV.Proof.Value
import FV.Proof.Columns
open Aeneas Aeneas.Std Result Tie fv
namespace FV.Nests

structure Lawful {T S P C : Type} (I : scalar.Scalar T S P C) (m : C) (R : Base) where
  val : T → R.K
  /-- The total was begun with this element, and holds so many products, which have this sum. -/
  total : S → T → ℕ → R.K → Prop
  factor : P → R.K → Prop
  clone : ∀ t, I.coremarkerCopyInst.cloneInst.clone t = ok t
  of : ∀ n, I.of m n ⦃ r => val r = R.ofWord n.val ⦄ok
  entries : ∀ v, I.entries m v ⦃ s => (fun i => (s.val.map val).getD i 0) = v.abs.tab R ⦄ok
  plus : ∀ a c, I.plus m a c ⦃ r => val r = val a + val c ⦄ok
  times_plus : ∀ a b c, I.times_plus m a b c ⦃ r => val r = val a * val b + val c ⦄ok
  begin : ∀ c, I.begin c ⦃ t => total t c 0 0 ⦄ok
  more : ∀ {t c k s}, total t c k s → k + 1 < 2 ^ 28 → ∀ a b, I.more m t a b ⦃ u => total u c (k + 1) (s + val a * val b) ⦄ok
  finish : ∀ {t c k s}, total t c k s → I.finish m t c ⦃ r => val r = s + val c ⦄ok
  prepare : ∀ a n, I.prepare m a n ⦃ f => factor f (val a) ⦄ok
  scaled : ∀ {f s}, factor f s → ∀ b c, I.scaled m f b c ⦃ r => val r = s * val b + val c ⦄ok

/-- Either the columns hold k products, whose sum has P, or else Q holds. -/
def Either (k : ℕ) (t : columns.Columns) (P : ℕ → Prop) (Q : Prop) : Prop :=
  (kind.narrow = ok true → k < 2 ^ 28 ∧ ∃ x, Columns.Holds k t x ∧ P x) ∧ (kind.narrow = ok false → Q)
theorem Either.cases {k t P Q} (h : Either k t P Q) {α : Type} {f g : Result α} {S : α → Prop}
    (hf : ∀ x, k < 2 ^ 28 → Columns.Holds k t x → P x → kind.narrow ≠ ok false → f ⦃ r => S r ⦄ok) (hg : Q → kind.narrow ≠ ok true → g ⦃ r => S r ⦄ok) :
    (do let b ← kind.narrow; if b then f else g) ⦃ r => S r ⦄ok := by
  ob (o_any _) => b e; cases b
  · exact hg (h.2 e) (by simp [e])
  · obtain ⟨room, x, hx, p⟩ := h.1 e; exact hf x room hx p (by simp [e])

section open Field Limbs
theorem closed_spec {t k x} (h : Holds 32 k t x) (room : k ≤ 2 ^ 31) : scalar.closed t ⦃ r => z r = x ⦄ok := by
  simp only [scalar.closed, lift, bind_tc_ok]
  ob (upper_spec (S := 32#u32) (.inr rfl) h (by omega)) => y (hy : _ % 2 ^ 32 + 2 ^ 32 * _ = _); ob (o_shl _ _) => a ⟨-, (ha : _ = _ <<< 32 % 2 ^ 128)⟩
  ob (o_rem _ _) => b ⟨-, (hb : _ = _ % 4294967296)⟩; ob (o_add _ _) => c hc; step as ⟨d, hd⟩; ob (o_div _ _) => e ⟨-, (he : _ = _ / 4294967296)⟩
  refine ospec_mono (of_192_spec _ _) fun r hr => hr.trans (congrArg _ ?_)
  rw [c128, ha, Nat.shiftLeft_eq] at hc; omega

theorem shifted_spec {x} {s s' : Z} (h : Is 32 x s) {k : U64} (short : k.val ≤ 2 ^ 25) (e : k.val * s = s') : scalar.shifted x k ⦃ r => Is 32 r s' ⦄ok := by
  obtain ⟨x, h, rfl⟩ := h
  unfold scalar.shifted
  ob (more_spec (zero _) h short (by omega)) => t ht; ob (closed_spec ht (by omega)) => y hy
  exact ospec_mono (cut_spec (.inr rfl) _) fun r hr => ⟨_, hr, hy.trans (by simpa using e)⟩
end

open Field in
theorem carried_spec (a b : U128) (carry) : scalar.carried a b carry ⦃ r => r.1.val + 2 ^ 128 * r.2.toNat = a.val + b.val + carry.toNat ⦄ok := by
  have word (a b : U64) (carry) : scalar.carried_word a b carry ⦃ r => r.1.val + 2 ^ 64 * r.2.toNat = a.val + b.val + carry.toNat ⦄ok := by
    unfold scalar.carried_word
    step as ⟨x, c, e⟩; step as ⟨i, hi⟩; step as ⟨y, d, f⟩
    have := lt64 a; have := lt64 b; have := Bool.toNat_le carry
    have : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
    split at e <;> split at f <;> simp only [e.2, f.2, Bool.or_self, Bool.or_true, Bool.true_or, Bool.toNat_true, Bool.toNat_false] <;> scalar_tac
  unfold scalar.carried
  ob low_spec _ => _ h1; ob low_spec _ => _ h2; ob word _ _ _ => ⟨x, c⟩ e; ob high_spec _ => _ h3; ob high_spec _ => _ h4; ob word _ _ _ => ⟨y, d⟩ f
  ob join_spec _ _ => r h; oend; dsimp only at e f ⊢; omega

/-- The sum has P in the columns, or Q in the words. -/
def Sums (k : ℕ) (t : scalar.Wide) (P Q : ℕ → Prop) : Prop := Either k t.piles P (t.top.val ≤ k ∧ Q (t.below.val + 2 ^ 128 * (t.above.val + 2 ^ 128 * t.top.val)))
open Field in
theorem Sums.more {k t P Q P' Q'} (g : Sums k t P Q) (room : k + 1 < 2 ^ 28) (a b : U128) (hP : ∀ x, P x → P' (x + a.val * b.val)) (hQ : ∀ x, Q x → Q' (x + a.val * b.val)) :
    field.F.Insts.FvScalarScalarWideFactorTuple.more () t a b ⦃ u => Sums (k + 1) u P' Q' ⦄ok := by
  refine g.cases (fun x _ hx e no => ospec_bind (Columns.add_product_spec hx (by omega) a b) fun _ h =>
    (ospec_ok _).2 ⟨fun _ => ⟨room, _, h, hP _ e⟩, (absurd · no)⟩) fun ⟨top, sum⟩ no => ?_
  step as ⟨l, h, w⟩; ob carried_spec _ _ _ => ⟨u, c⟩ (f : u.val + _ * c.toNat = _ + 0); ob carried_spec _ _ _ => ⟨m, carry⟩ (e : m.val + _ * carry.toNat = _)
  simp only [lift, bind_tc_ok]; oend
  have small := Bool.toNat_le carry
  refine ⟨(absurd · no), fun _ => ?_⟩; dsimp only
  rw [wa64, UScalar.cast_fromBool_val_eq, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, (congrArg Q' (by clear * - w e f; omega)).mp (hQ _ sum)⟩

open Field in
noncomputable def prime : Lawful field.F.Insts.FvScalarScalarWideFactorTuple () .F where
  val := z
  total t c k s := Sums k t (fun x => (x : Z) = s) fun x => (x : Z) = s + z c
  factor f s := z f.whole = s ∧ (f.weighs → Limbs.Weigh 32 f.weights s)
  clone _ := rfl
  of _ := (ospec_ok _).2 rfl
  entries v := ospec_mono (Value.fs_spec v) fun _ h => by rw [h]; rfl
  plus := add_spec
  times_plus := mul_add_spec
  begin _ := ospec_bind Columns.empty_spec fun _ h => (ospec_ok _).2 ⟨fun _ => ⟨by omega, _, h, Nat.cast_zero⟩, fun _ => by simp [z]⟩
  more g room a b := g.more room a b (fun _ e => by simp [e, z]) fun _ e => by simp [e, z]; exact add_right_comm ..
  finish := by
    have joined {x : U128} {a b : ℕ} (hx : z x = b) : ((a + 2 ^ 128 * x.val : ℕ) : Z) = (a + 2 ^ 128 * b : ℕ) := by
      rw [Nat.cast_add, Nat.cast_mul, show (x.val : Z) = _ from hx, ← Nat.cast_mul, ← Nat.cast_add]
    refine fun {t c k s} g => g.cases (fun x room hx e _ => ?_) fun ⟨_, sum⟩ _ => ?_
    · ob (Columns.number_spec hx room) => ⟨u, v, w⟩ rfl; ob (of_192_spec _ _) => x hx; ob (of_256_spec _ _) => y hy
      exact ospec_mono (add_spec _ _) fun r h => by rw [h, hy, joined hx, e]
    · ob (of_192_spec _ _) => x hx
      exact ospec_mono (of_256_spec _ _) fun r e => by rw [e, joined hx, sum]
  prepare a _ := ospec_bind (o_any _) fun _ _ => by
    split; swap; · exact (ospec_ok _).2 ⟨rfl, nofun⟩
    ob (Limbs.cut_spec (.inr rfl) _) => w h0; replace h0 : Limbs.Is 32 w (z a) := ⟨_, h0, rfl⟩
    ob (shifted_spec h0 (s' := z a * 2 ^ 24) (by simp) (by simp; ring)) => _ h1; ob (shifted_spec h1 (s' := z a * 2 ^ 48) (by simp) (by simp; ring)) => _ h2
    ob (shifted_spec h2 (s' := z a * 2 ^ 73) (by simp) (by simp; ring)) => _ h3; ob (shifted_spec h3 (s' := z a * 2 ^ 98) (by simp) (by simp; ring)) => _ h4
    oend; exact ⟨rfl, fun _ => ⟨h0, h1, h2, h3, h4⟩⟩
  scaled {f s} h b c := by
    show (if _ then _ else if _ then _ else _) ⦃ _ ⦄ok
    split_ifs with none w
    · oend; simp only [Bool.or_eq_true, decide_eq_true_eq] at none; rcases none with e | e <;> simp [← h.1, e]
    · ob (Limbs.cut_spec (.inr rfl) _) => t ht; ob (Limbs.weigh_spec ht le_rfl b (h.2 w)) => u ⟨_, hu, e⟩
      exact ospec_mono (closed_spec hu (by omega)) fun r hr => hr.trans (e.trans (add_comm ..))
    · exact h.1 ▸ mul_add_spec _ b c

open Ext in
noncomputable def binary : Lawful ext.E.Insts.FvScalarScalarTotalFactorTuple () .E where
  val := ext.E.val
  total t _ _ s := t.val = s
  factor := Windows.Is x KL.Ef.Y
  clone _ := rfl
  of := of_spec
  entries v := ospec_mono (Value.es_spec v) fun _ h => by rw [h]; rfl
  plus := add_spec
  times_plus a b c := ospec_bind (mul_spec a b) fun x h => h ▸ add_spec x c
  begin _ := total_zero_spec
  more h _ a b := h ▸ total_plus_spec _ a b
  finish h := ospec_bind (total_value_spec _) fun x g => h ▸ g ▸ add_spec x _
  prepare := factor_spec
  scaled h b c := ospec_bind (scaled_spec h b) fun x g => g ▸ add_spec x c

open Residue in
noncomputable def late {m h} (V : Valid m (2 * h + 1)) : Lawful residue.Q.Insts.FvScalarScalarWideFactorModulus m (.late h) where
  val := res (2 * h + 1)
  total t _ k s := Sums k t (fun x => x * unit (2 * h + 1) ^ 2 = s) fun x => x * unit (2 * h + 1) ^ 2 = s
  factor := Prepared (2 * h + 1)
  clone _ := rfl
  of := of_spec V
  entries v := ospec_mono (Value.rs_spec V v) fun _ e => funext fun i => by
    erw [e]; simp only [Val.tab, List.getD_eq_getElem?_getD, List.getElem?_map]; cases v.abs.rs[i]? <;> simp
  plus := plus_spec V
  times_plus := times_plus_spec V
  begin _ := ospec_bind Columns.empty_spec fun _ g => (ospec_ok _).2 ⟨fun _ => ⟨by omega, _, g, by simp⟩, fun _ => by simp⟩
  more {t _ k s} g room a b := by
    have next (x : ℕ) (e : x * unit (2 * h + 1) ^ 2 = s) : ((x + a.val * b.val : ℕ) : ZMod (2 * h + 1)) * unit (2 * h + 1) ^ 2 = s + res _ a * res _ b := by simp [← e, res]; ring
    refine ospec_bind (o_any _) fun _ _ => ?_
    split_ifs with none; swap; exact g.more room a b next next
    have zero : res (2 * h + 1) a * res (2 * h + 1) b = 0 := by simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at none; rcases none.2 with e | e <;> simp [e]
    oend; rw [zero, add_zero]
    exact ⟨fun n => let ⟨_, x, hx, e⟩ := g.1 n; ⟨room, x, hx.more, e⟩, fun n => ⟨(g.2 n).1.trans k.le_succ, (g.2 n).2⟩⟩
  finish g := g.cases (fun x room hx e _ => ospec_bind (Columns.number_spec hx room) fun ⟨u, v, w⟩ g => ospec_mono (settle_spec V u v w _) fun _ hr => by rw [hr, g, e])
    fun g _ => ospec_mono (settle_spec V _ _ _ _) fun _ e => by rw [e, g.2]
  prepare := prepare_spec V
  scaled := scaled_spec V
end FV.Nests
