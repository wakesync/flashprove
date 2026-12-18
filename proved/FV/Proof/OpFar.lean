-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- op_far.rs computes FV.Op.Far.eval. -/
import FV.Gen.Funs
import FV.Op.Far
import FV.Proof.OpSum
import FV.Proof.Switch
import FV.Proof.FieldSmall
open Aeneas Aeneas.Std Result Tie fv
namespace FV.OpFar
open KL (Gf ell)
open Field (z)
open Third (g l)
open CoinLists (listed_spec Has)
open Halves (word_spec entry_spec entries ofList)
variable {a b : Val} {R : Base}

theorem table {l : List R.K} {n f} (e : l = (List.range n).map f) : ofList R l = .table R n f := (congrArg _ e).trans (Halves.table_eq R n f).symm

section
variable {T S P : Type} {I : scalar.Scalar T S P Unit} (L : Nests.Lawful I () R)

theorem spread_spec {data : Slice U8} (ha : ByteIo.bytes data.val = a.bytes) (first n : Usize) :
    op_far.spread I data first n ⦃ r => Has L.val r.val n.val fun i => ((a.bit (first.val + i) : ℕ) : R.K) ⦄ok := by
  refine for_inv (fun k s => Has L.val s.val k fun i => ((a.bit (first.val + i) : ℕ) : R.K)) rfl ?_
  rintro i s - le h
  unfold op_far.spread_loop.body; for_next hi
  · ob o_add _ _ => p hp; ob FieldSmall.bit_spec _ _ => c hc; simp only [lift, bind_tc_ok]; ob L.of _ => y hy; ob o_push _ _ => r hr; oend
    refine ⟨hi, ‹_›, rfl, hr ▸ h.push ?_⟩
    have : c.val = a.bit (first.val + i.val) := by simp [hc, hp, Field.bitAt, Val.bit, Value.byte_eq ha]
    rw [hy, Field.c128, this, Val.bit]
    rcases Nat.mod_two_eq_zero_or_one (a.byte ((first.val + i.val) / 8) / 2 ^ ((first.val + i.val) % 8)) with e | e <;> simp [e, R.ofWord_zero, R.ofWord_one]
  · oend; rwa [show n.val = i.val by scalar_tac]

theorem within_spec {J} (M : Halves.Means J () R L.val) (read : ∀ v, I.entries () v ⦃ s => s.val.map L.val = entries v.abs R ⦄ok)
    (code : Usize) (x : value.Args) (w : Slice Usize) :
    op_far.within I J code x w ⦃ r => ofList R (r.val.map L.val) = Op.Far.within R code.val x.vals (w.val.map (·.val)) ⦄ok := by
  unfold op_far.within
  ob o_assert _ => _ known
  simp only [Bool.or_eq_true, decide_eq_true_eq] at known
  split_ifs with h1 h9 h2 h3 h0
  · subst h1; exact ospec_mono (OpSum.nests_spec L _ _) fun r e => table (OpSum.nats_eq w.val 0 ▸ e)
  · subst h9; exact ospec_mono (Polys.polys_spec L _ _) fun r e => table e
  · subst h2
    ob Value.get_spec _ _ => a ha; ob read _ => s hs; ob Value.get_spec _ _ => b hb; ob read _ => t ht
    rw [ha] at hs; rw [hb] at ht
    exact Halves.halve_spec M L rfl hs ht _
  · subst h3
    ob Value.get_spec _ _ => a ha; ob read _ => s hs
    rw [ha] at hs
    exact Halves.raise_spec M hs _
  · subst h0
    refine ospec_mono (OpSum.constants_spec L _) fun r e => table (e.trans ?_)
    simp only [OpSum.nats_eq, List.length_map]
  · obtain rfl : code = 4#usize := by tauto
    ob Value.get_spec _ _ => a ha; ob Value.bytes_spec _ => s hs; ob word_spec _ _ => _ e0; ob word_spec _ _ => _ e1
    refine ospec_mono (spread_spec L hs _ _) fun r e => ?_
    rw [ha, ← e0, ← e1] at e; exact table e
end

theorem taken_spec {T : Type} {C} {v : T → R.K} {s : Slice T} {places : Slice Usize} (ha : s.val.map v = entries a R) (hb : places.val.map (·.val) = b.nats)
    (first n size : Usize) : op_far.taken C s places first n size ⦃ r => Has v r.val n.val fun i => a.tab R (b.nat (first.val + i) % size.val) ⦄ok := by
  refine for_inv (fun k r => Has v r.val k fun i => a.tab R (b.nat (first.val + i) % size.val)) rfl ?_
  rintro i r - le h
  unfold op_far.taken_loop.body; for_next hi
  · ob o_add _ _ => j hj; ob word_spec _ _ => p hp; ob o_assert _ => _ lt; ob entry_spec ha _ => y hy; ob o_push _ _ => r hr; oend
    rw [hb, hj] at hp
    exact ⟨hi, ‹_›, rfl, hr ▸ h.push (by rw [hy, Val.nat, hp, Nat.mod_eq_of_lt lt])⟩
  · oend; rwa [show n.val = i.val by scalar_tac]

theorem least (x : field.F) {n half : U128} (hn : n.val = (z x).val) (hh : half.val = field.P.val / (2#u128).val) :
    (z x).valMinAbs = if n ≤ half then (n.val : ℤ) else n.val - field.P.val := by
  rw [ZMod.valMinAbs_def_pos, ← hn, Field.P_val]
  exact if_congr (by rw [UScalar.le_equiv, hh, Field.P_val]; rfl) rfl rfl

theorem parity_spec (x) : op_far.parity x ⦃ r => g r = (z x).valMinAbs ⦄ok := by
  have count (n : ℕ) : Gf.ofNat (n % 2) = n := by
    rw [CharP.cast_eq_mod Gf 2 n]; rcases Nat.mod_two_eq_zero_or_one n with e | e <;> rw [e]
    exacts [Nat.cast_zero.symm, Nat.cast_one.symm]
  unfold op_far.parity
  ob Field.value_spec _ => n hn; ob o_div _ _ => half ⟨-, hh⟩
  rw [least x hn hh]; split
  · ob o_rem _ _ => m ⟨-, hm⟩
    exact ospec_mono (Third.of_spec _) fun r h => by rw [h, hm, Int.cast_natCast]; exact count _
  · ob o_sub _ _ => d ⟨le, hd⟩; ob o_rem _ _ => m ⟨-, hm⟩
    refine ospec_mono (Third.of_spec _) fun r h => ?_
    rw [h, hm, ← CharTwo.neg_eq (Int.cast _)]; refine (count _).trans ?_
    rw [hd, Nat.cast_sub le]; push_cast; ring

theorem signed_spec (x) : op_far.signed x ⦃ r => l r = (z x).valMinAbs ⦄ok := by
  unfold op_far.signed
  ob Field.value_spec _ => n hn; ob o_div _ _ => half ⟨-, hh⟩
  rw [least x hn hh]; split
  · oend; exact (Int.cast_natCast _).symm
  · exact ospec_mono (Third.minus_spec _ _) fun r h => by rw [h, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; rfl

section
variable {s : Slice field.F} (ha : s.val.map z = a.fs) (n : Usize)
include ha

theorem pairs_spec : op_far.pairs s n ⦃ r => Has g r.val n.val fun i => .ofWords (a.f (2 * i)).val (a.f (2 * i + 1)).val ⦄ok := by
  refine listed_spec _ _ fun i _ => ?_
  closure; ob o_mul _ _ => p hp; ob entry_spec (R := .F) ha _ => x hx; ob Field.value_spec _ => u hu; ob Field.low_spec _ => c hc
  ob o_add _ _ => q hq; ob entry_spec (R := .F) ha _ => y hy; ob Field.value_spec _ => v hv; ob Field.low_spec _ => d hd; ob Field.join_spec _ _ => e he
  exact ospec_mono (Third.of_spec _) fun r h => by
    rw [h, he, hc, hd, hu, hv, hx, hy, hq, hp]
    refine Gf.ext_toNat ?_
    simp only [Gf.ofWords, Gf.toNat_ofNat, Val.tab_F, UScalar.ofNatCore_val_eq]; omega

theorem parities_spec : op_far.parities s n ⦃ r => Has g r.val n.val fun i => (a.f i).valMinAbs ⦄ok :=
  listed_spec _ _ fun i _ => by closure; ob entry_spec (R := .F) ha _ => x hx; exact ospec_mono (parity_spec _) fun r h => by rw [h, hx]; rfl
theorem integers_spec : op_far.integers s n ⦃ r => Has l r.val n.val fun i => (a.f i).valMinAbs ⦄ok :=
  listed_spec _ _ fun i _ => by closure; ob entry_spec (R := .F) ha _ => x hx; exact ospec_mono (signed_spec _) fun r h => by rw [h, hx]; rfl

theorem joined_spec : op_far.joined s n ⦃ r => Has l r.val n.val fun i => (a.f (2 * i)).valMinAbs + 2 ^ 64 * (a.f (2 * i + 1)).valMinAbs ⦄ok := by
  refine listed_spec _ _ fun i _ => ?_
  closure; ob o_mul _ _ => p hp; ob o_add _ _ => q hq; ob entry_spec (R := .F) ha _ => y hy; ob signed_spec _ => v hv
  ob entry_spec (R := .F) ha _ => x hx; ob signed_spec _ => u hu
  exact ospec_mono (Third.log_times_plus_spec _ _ _) fun r h => by
    rw [h, hu, hv, hx, hy, hq, hp]; simp only [l, Val.tab_F, UScalar.ofNatCore_val_eq]; push_cast; ring
end

section
variable {s : Slice third.G} (ha : s.val.map g = a.gs) (n : Usize)
include ha

theorem binary_spec : op_far.binary s n ⦃ r => Has (·.val) r.val n.val fun i => Base.ofWord .E (Gf.toNat (a.tab .G i)) ⦄ok := by
  refine listed_spec _ _ fun i _ => ?_
  closure; ob entry_spec (R := .G) ha _ => x hx; ob Third.number_spec _ => u hu
  exact ospec_mono (Ext.of_spec _) fun r h => by rw [h, hu, hx]; rfl

theorem words_spec : op_far.words s n ⦃ r => Has z r.val n.val fun i => ((Gf.toNat (a.tab .G (i / 2)) / 2 ^ (64 * (i % 2)) % 2 ^ 64 : ℕ) : Z) ⦄ok := by
  refine listed_spec _ _ fun i _ => ?_
  closure; ob o_div _ _ => p ⟨-, hp⟩; ob entry_spec (R := .G) ha _ => x hx; ob Third.number_spec _ => u hu; ob o_rem _ _ => k ⟨-, hk⟩
  replace hk : k.val = i.val % 2 := hk
  refine ospec_bind (P := fun c => c.val = u.val / 2 ^ (64 * (i.val % 2)) % 2 ^ 64) ?_ fun c hc => ospec_mono (Field.of_u64_spec _) fun r h => by rw [h, hc, hu, hx, hp]; rfl
  have := Field.lt128 u
  unfold op_far.word; split
  · rw [show i.val % 2 = 0 by scalar_tac]; exact ospec_mono (Field.low_spec _) fun _ _ => by omega
  · rw [show i.val % 2 = 1 by scalar_tac]; exact ospec_mono (Field.high_spec _) fun _ _ => by omega
end

def step (j : ℕ) : Gf := Gf.T ^ (j % 256 * 256 ^ (j / 256))
theorem push_powers_spec {out : alloc.vec.Vec third.G} {k f} (h : Has g out.val k f) (y) (n : Usize) (e : ∀ i < n.val, g y ^ i = f (k + i)) :
    op_far.push_powers out y n ⦃ r => g r.1 = g y ^ n.val ∧ Has g r.2.val (k + n.val) f ⦄ok := by
  unfold op_far.push_powers
  ob Third.factor_spec _ _ => t ht; ob Third.of_spec _ => one (h1 : _ = 1)
  refine for_inv (fun i (s : alloc.vec.Vec _ × _) => g s.2 = g y ^ i ∧ Has g s.1.val (k + i) f) ⟨by simp [h1], h⟩ ?_
  rintro i ⟨s, next⟩ - le ⟨power, inv⟩
  unfold op_far.push_powers_loop.body; for_next hi
  · ob o_push _ _ => r hr; ob Third.scaled_spec ht _ => p hp; oend
    exact ⟨hi, ‹_›, rfl, by rw [pow_succ', ← power]; exact hp, hr ▸ inv.push (power.trans (e _ hi))⟩
  · oend; rw [show n.val = i.val by scalar_tac]; exact ⟨power, inv⟩

theorem steps_spec : op_far.steps ⦃ r => Has g r.val 4096 step ⦄ok := by
  unfold op_far.steps
  ob Third.of_spec _ => t (ht : _ = Gf.T)
  refine for_inv (fun b (s : alloc.vec.Vec _ × _) => g s.2 = Gf.T ^ 256 ^ b ∧ Has g s.1.val (256 * b) step) ⟨by simp [ht], rfl⟩ ?_
  rintro b ⟨s, y⟩ - le ⟨power, inv⟩
  unfold op_far.steps_loop.body; for_next hb
  · ob push_powers_spec inv y _ fun i (lt : i < 256) => by
      rw [power, step, ← pow_mul', show (256 * b.val + i) % 256 = i by omega, show (256 * b.val + i) / 256 = b.val by omega] => ⟨z, r⟩ ⟨hz, hr⟩
    oend; exact ⟨hb, ‹_›, rfl, by rw [pow_succ, pow_mul, ← power]; exact hz, hr⟩
  · oend; rwa [show b.val = 16 by scalar_tac] at inv

theorem exp_spec {s : Slice third.G} (hs : Has g s.val 4096 step) (e : U128) : op_far.exp s e ⦃ r => g r = Gf.T ^ e.val ⦄ok := by
  unfold op_far.exp
  ob o_rem _ _ => d ⟨-, (hd : _ = _ % 256)⟩; simp only [lift, bind_tc_ok]; ob o_sidx _ _ => first h
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] <;> omega)] at h
  refine for_inv (fun k r => g r = Gf.T ^ (e.val % 256 ^ k)) (by simp [hs.get h, step, hd]) ?_
  rintro b r - le inv
  unfold op_far.exp_loop.body; for_next hb
  · ob o_mul _ _ => p hp; ob o_mul _ _ => k hk; ob o_shr _ _ => u ⟨-, hu⟩; ob o_rem _ _ => d ⟨-, hd⟩; simp only [lift, bind_tc_ok]
    ob o_add _ _ => j hj; ob o_sidx _ _ => y hy; ob Third.times_spec Third.lawfulG _ _ => r' (hr : g r' = g r * g y); oend
    replace hd : d.val = e.val / 256 ^ b.val % 256 := by rw [hd, hu, hk, Nat.shiftRight_eq_div_pow, pow_mul]; rfl
    replace hj : j.val = 256 * b.val + d.val := by
      rw [hj, hp, UScalar.cast_val_eq, Nat.mod_eq_of_lt]; rfl
      rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] <;> omega
    refine ⟨hb, ‹_›, rfl, ?_⟩
    rw [hr, inv, hs.get hy, step, ← pow_add, Nat.mod_pow_succ, ← hd, show j.val % 256 = d.val by omega, show j.val / 256 = b.val by omega, mul_comm d.val]
  · oend; rwa [show b.val = 16 by scalar_tac, Nat.mod_eq_of_lt (by have := Field.lt128 e; omega)] at inv

theorem exps_spec {s : Slice third.L} {t : Slice third.G} (ha : s.val.map l = a.ls) (ht : Has g t.val 4096 step) (n : Usize) :
    op_far.exps s t n ⦃ r => Has g r.val n.val fun i => .exp (a.tab .L i) ⦄ok := by
  unfold op_far.exps
  ob Third.of_spec _ => one (h : _ = 1); ob Third.factor_spec _ _ => f hf
  refine for_inv (fun k (r, last, step, y, f) => Has g r.val k (fun i => .exp (a.tab .L i)) ∧ g y = Gf.T ^ last.val ∧ Windows.Is Gf.T (Gf.T ^ 64) f (Gf.T ^ step.val))
    ⟨rfl, by simp [h], by simpa [h] using hf⟩ ?_
  rintro i ⟨r, last, step, y, f⟩ - le ⟨inv, hy, hf⟩
  unfold op_far.exps_loop.body; for_next hi
  swap; · oend; rwa [show n.val = i.val by scalar_tac]
  ob entry_spec (R := .L) ha _ => x hx; ob Third.log_number_spec _ => e he
  refine ospec_bind (P := fun d => Gf.T ^ d.val * Gf.T ^ last.val = Gf.T ^ e.val) ?_ fun d hd => ?_
  · unfold op_far.gap; split
    · exact ospec_mono (o_sub _ _) fun d ⟨p, q⟩ => by rw [← pow_add, q, Nat.sub_add_cancel p]
    · ob o_add _ _ => _ (u : _ = _ + KL.ell)
      exact ospec_mono (o_sub _ _) fun d ⟨p, q⟩ => by rw [← pow_add, q, Nat.sub_add_cancel p, u, pow_add, Gf.T_pow_ell, mul_one]
  refine ospec_bind (P := fun f => Windows.Is Gf.T (Gf.T ^ 64) f (Gf.T ^ d.val)) ?_ fun f hf => ?_
  · split
    · ob exp_spec ht _ => z hz; exact hz ▸ Third.factor_spec _ _
    · oend; rwa [show d.val = step.val by simp_all]
  ob Third.scaled_spec hf _ => z hz; ob o_push _ _ => r hr; oend
  rw [hy, hd] at hz
  exact ⟨hi, ‹_›, rfl, hr ▸ inv.push (by rw [hz, he, hx]; rfl), hz, hf⟩

theorem powers_spec (y) : op_far.powers y ⦃ r => Has g r.val 65 (g y ^ ·) ⦄ok := by
  unfold op_far.powers
  ob push_powers_spec (k := 0) (f := (g y ^ ·)) (by rfl) y _ (by simp) => ⟨_, r⟩ ⟨-, h⟩; oend; exact h

theorem raised_spec {y} {s t : Slice third.G} (hs : Has g s.val 65 (g y ^ ·)) (ht : Has g t.val 65 ((g y ^ 64) ^ ·)) (e : U128) :
    op_far.raised y s t e ⦃ r => g r = g y ^ e.val ⦄ok := by
  unfold op_far.raised; split; swap; exact Third.power_spec Third.lawfulG _ _
  have small : (UScalar.cast .Usize e).val = e.val := by
    have : e.val < 4096 := by scalar_tac
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt]
    rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] <;> omega
  simp only [lift, bind_tc_ok]
  ob o_rem _ _ => i ⟨-, hi⟩; ob o_sidx _ _ => u hu; ob o_div _ _ => j ⟨-, hj⟩; ob o_sidx _ _ => v hv
  refine ospec_mono (Third.times_spec Third.lawfulG _ _) fun r (h : g r = g u * g v) => ?_
  rw [h, hs.get hu, ht.get hv, hi, hj, small, ← pow_mul, ← pow_add]; exact congrArg _ (Nat.mod_add_div ..)

theorem exp_products_spec {s u : Slice third.L} {t : Slice third.G} (ha : s.val.map l = a.ls) (hb : u.val.map l = b.ls) (ht : Has g t.val 4096 step) (rows n period : Usize) :
    op_far.exp_products s u t rows n period ⦃ r =>
      Has g r.val (rows.val * n.val) fun i => .exp (a.tab .L (i / n.val) * b.tab .L (i / n.val % period.val * n.val + i % n.val)) ⦄ok := by
  set f := fun i => Gf.exp (a.tab .L (i / n.val) * b.tab .L (i / n.val % period.val * n.val + i % n.val))
  unfold op_far.exp_products
  ob o_mul _ _ => _ -
  refine for_inv (fun k (r : alloc.vec.Vec third.G) => Has g r.val (k * n.val) f) (by simp [Has]) ?_
  rintro i r - le inv
  unfold op_far.exp_products_loop.body; for_next hi
  swap; · oend; rwa [show rows.val = i.val by scalar_tac]
  rename_i next _
  ob entry_spec (R := .L) ha _ => x hx; ob Third.log_number_spec _ => e he; ob exp_spec ht _ => y hy
  ob powers_spec _ => ones low; ob o_vidx _ _ => z (hz : ones.val[64]? = _); ob powers_spec _ => more high; ob o_rem _ _ => k ⟨-, hk⟩; ob o_mul _ _ => first hf
  rw [low.get hz, ← o_deref] at high; rw [← o_deref] at low
  refine ospec_bind (P := fun r => Has g r.val (i.val * n.val + n.val) f) ?_ fun r h => (ospec_ok _).2 ⟨hi, ‹_›, rfl, Nat.succ_mul .. ▸ h⟩
  refine for_inv (fun k r => Has g r.val (i.val * n.val + k) f) inv ?_
  rintro j r - le inv
  unfold op_far.push_raised_loop.body; for_next hj
  swap; · oend; rwa [show j.val = n.val by scalar_tac] at inv
  ob o_add _ _ => p hp; ob entry_spec (R := .L) hb _ => c hc; ob raised_spec low high _ => v hv; ob o_push _ _ => r hr; oend
  refine ⟨hj, ‹_›, rfl, hr ▸ inv.push ?_⟩
  have lt : j.val < n.val := hj
  have row : (i.val * n.val + j.val) / n.val = i.val := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt lt, zero_add]
  simp only [f, row, Nat.mul_add_mod_of_lt lt]
  rw [← hk, ← hf, ← hp, ← hc, ← hx, hv, hy, he, mul_comm]
  exact (Gf.exp_mul ..).symm

theorem scaled_spec {s : Slice third.L} (ha : s.val.map l = a.ls) (factor) :
    op_far.scaled s factor ⦃ r => ∃ b : Val, r.deref.val.map l = b.ls ∧ ∀ i, b.tab .L i = a.tab .L i * l factor ⦄ok := by
  refine ospec_mono (listed_spec l (fun i => a.tab .L i * l factor) fun i _ => ?_) fun r h => ⟨.table .L _ _, by rw [o_deref]; exact h, fun i => ?_⟩
  · closure; ob entry_spec (R := .L) ha _ => x hx; ob Third.log_times_plus_spec _ _ _ => y hy; ob Third.log_number_spec _ => n hn; oend
    rw [l, hn, ZMod.natCast_zmod_val, hy, hx]; simp [l]
  · by_cases lt : i < s.val.length
    · exact Val.tab_table _ lt
    · simp [Val.tab, Val.table, ← ha, lt, show ∀ x, (Val.logs x).ls = x from fun _ => rfl]

theorem signed_products_spec {s u : Slice third.L} (ha : s.val.map l = a.ls) (hb : u.val.map l = b.ls) (rows n period : Usize) :
    op_far.signed_products s u rows n period ⦃ r =>
      Has g r.val (rows.val * n.val) fun i => .exp (a.tab .L (i / n.val) * b.tab .L (i / n.val % period.val * n.val + i % n.val)) ⦄ok := by
  unfold op_far.signed_products
  ob o_any _ => minus -
  refine ospec_bind (P := fun r => l r * l r = 1) ?_ fun factor unit => ?_
  · unfold op_far.sign; split
    · exact ospec_mono (Third.minus_spec _ _) fun r h => by rw [h]; simp [l]
    · oend; simp [l]
  ob scaled_spec ha _ => _ ⟨a', ha', ea⟩; ob scaled_spec hb _ => _ ⟨b', hb', eb⟩; ob steps_spec => t ht
  refine ospec_mono (exp_products_spec ha' hb' (by rwa [o_deref]) _ _ _) fun r h => ?_
  simpa only [ea, eb, mul_mul_mul_comm _ (l factor), unit, mul_one] using h

theorem wires_spec {s : Slice Usize} (ha : s.val.map (·.val) = a.nats) (n q : Usize) :
    op_far.wires s n q ⦃ r => Has (·.val) r.val n.val fun i => (i % (q.val - 1) + a.nat (i / (q.val - 1))) % q.val ⦄ok := by
  refine listed_spec _ _ fun i _ => ?_
  closure; ob o_sub _ _ => m ⟨-, hm⟩; ob o_rem _ _ => j ⟨-, hj⟩; ob o_div _ _ => k ⟨-, hk⟩; ob word_spec _ _ => x hx; ob o_add _ _ => y hy
  exact ospec_mono (o_rem _ _) fun r h => by rw [h.2, hy, hj, ← hx, hk, hm, ha]; rfl

theorem shifted_spec {s : Slice Usize} (ha : s.val.map (·.val) = a.nats) (n size shift : Usize) :
    op_far.shifted s n size shift ⦃ r => Has (·.val) r.val n.val fun i => shift.val + a.nat i % size.val ⦄ok := by
  refine listed_spec _ _ fun i _ => ?_
  closure; ob word_spec _ _ => x hx; ob o_rem _ _ => j ⟨-, hj⟩
  exact ospec_mono (o_add _ _) fun r h => by rw [h, hj, ← hx, ha]; rfl

theorem between_spec (code : Usize) (x : value.Args) (w : Slice Usize) :
    op_far.between code x w ⦃ v => v.abs = Op.Far.between code.val x.vals (w.val.map (·.val)) ⦄ok := by
  unfold op_far.between
  ob Value.get_spec _ _ => a (ha : _ = x.vals.getD 0 _); ob word_spec _ _ => n (hn : List.getD _ 0 0 = _)
  simp only [Op.Far.between, ← ha, hn]
  split <;> try (rename_i c; rw [c])
  · ob Value.fs_spec _ => s hs; ob pairs_spec hs _ => r h; oend; exact congrArg Val.third h
  · ob Value.gs_spec _ => s hs; ob binary_spec hs _ => r h; oend; exact congrArg Val.binary h
  · ob Value.gs_spec _ => s hs; ob words_spec hs _ => r h; oend; exact congrArg Val.prime h
  · ob Value.fs_spec _ => s hs; ob parities_spec hs _ => r h; oend; exact congrArg Val.third h
  · ob Value.fs_spec _ => s hs; ob integers_spec hs _ => r h; oend; exact congrArg Val.logs h
  · ob Value.fs_spec _ => s hs; ob joined_spec hs _ => r h; oend; exact congrArg Val.logs h
  · ob Value.ls_spec _ => s hs; ob steps_spec => t ht; ob exps_spec hs (by rwa [o_deref]) _ => r h; oend; exact congrArg Val.third h
  · ob Value.nats_spec _ => s hs; ob word_spec _ _ => _ e1; ob wires_spec hs _ _ => r h; oend; rw [← e1] at h; exact congrArg Val.numbers h
  · ob Value.fs_spec _ => s hs; ob Value.get_spec _ _ => b hb; ob Value.nats_spec _ => t ht; ob word_spec _ _ => _ e1; ob word_spec _ _ => _ e2
    ob taken_spec (R := .F) hs ht _ _ _ => r h; oend; rw [hb, ← e1, ← e2] at h; exact congrArg Val.prime h
  · ob Value.gs_spec _ => s hs; ob Value.get_spec _ _ => b hb; ob Value.nats_spec _ => t ht; ob word_spec _ _ => _ e1; ob word_spec _ _ => _ e2
    ob taken_spec (R := .G) hs ht _ _ _ => r h; oend; rw [hb, ← e1, ← e2] at h; exact congrArg Val.third h
  · ob Value.nats_spec _ => s hs; ob word_spec _ _ => _ e1; ob word_spec _ _ => _ e2
    ob shifted_spec hs _ _ _ => r h; oend; rw [← e1, ← e2] at h; exact congrArg Val.numbers h
  · ob Value.es_spec _ => s hs; ob Value.get_spec _ _ => b hb; ob Value.gs_spec _ => t ht
    ob Switch.images_spec hs ht _ => r h; oend; rw [hb] at h; exact congrArg Val.binary h
  · ob Value.es_spec _ => s hs; ob Value.get_spec _ _ => b hb; ob Value.gs_spec _ => t ht; ob Value.get_spec _ _ => c hc; ob Value.es_spec _ => u hu
    ob Switch.composed_spec hs ht hu _ => r h; oend; rw [hb, hc] at h; exact congrArg Val.binary h
  · ob Value.ls_spec _ => s hs; ob Value.get_spec _ _ => b hb; ob Value.ls_spec _ => u hu; ob word_spec _ _ => _ e1; ob word_spec _ _ => _ e2
    ob signed_products_spec hs hu _ _ _ => r h; oend; rw [hb, ← e1, ← e2] at h; exact congrArg Val.third h
  · refine ospec_bind (listed_spec l Nat.cast fun i _ => ?_) fun r h => (ospec_ok _).2 (congrArg Val.logs h)
    closure; oend; rw [l, UScalar.cast_val_eq, Nat.mod_eq_of_lt ((Field.ltSize i).trans (by decide))]
  · simp

@[step] theorem run_spec (code : Usize) (x : value.Args) (w : Slice Usize) :
    op_far.run code x w ⦃ v => v.abs = Op.Far.eval code.val x.vals (w.val.map (·.val)) ⦄ok := by
  unfold op_far.run Op.Far.eval
  simp only [UScalar.lt_equiv, UScalar.ofNatCore_val_eq]
  split_ifs
  · ob within_spec Third.lawfulG Third.meansG Value.gs_spec _ _ _ => r h; oend; exact h
  · ob o_sub _ _ => c ⟨-, hc⟩; ob within_spec Third.lawfulL Third.meansL Value.ls_spec _ _ _ => r h; oend; rw [hc] at h; exact h
  · exact between_spec _ _ _
end FV.OpFar
