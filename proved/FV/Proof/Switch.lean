-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- switch.rs computes FV.Op.Far.image. -/
import FV.Gen.Funs
import FV.Op.Far
import FV.Proof.ThirdScalar
import FV.Proof.CoinLists
open Aeneas Aeneas.Std Result Tie fv
namespace FV.Switch
open KL (Gf)
open Third (g)
open CoinLists (listed_spec Has)
open Halves (entry_spec)
open Op.Far (image)
open Finset (range)
variable {map bytes weights : Slice ext.E} {table : Slice third.G} {a b c : Val}

noncomputable def ofByte (a : Val) (j : ℕ) : KL.E := ∑ k ∈ range 8, if j.testBit k then a.e (8 * (j / 256) + k) else 0

theorem by_bytes_spec (ha : map.val.map (·.val) = a.es) : switch.by_bytes map ⦃ r => Has (·.val) r.deref.val 4096 (ofByte a) ⦄ok := by
  simp only [o_deref]
  refine listed_spec (n := 4096#usize) _ _ fun j _ => ?_
  closure; unfold switch.of_byte
  ob Ext.zero_spec => zero h
  refine for_inv (fun n r => r.val = ∑ k ∈ range n, if j.val.testBit k then a.e (8 * (j.val / 256) + k) else 0) h ?_
  rintro k r - le inv
  unfold switch.of_byte_loop.body; for_next hk
  · ob o_shr _ _ => u ⟨-, hu⟩; ob o_rem _ _ => d ⟨-, hd⟩; ob o_div _ _ => _ ⟨-, h1⟩; ob o_mul _ _ => _ h2; ob o_add _ _ => _ h3; ob entry_spec (R := .E) ha _ => x hx
    refine ospec_bind (P := fun y => y.val = if j.val.testBit k.val then x.val else 0) ?_ fun y hy => ?_
    · have bit : j.val.testBit k.val ↔ d = 1#usize := by
        rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow, ← hu]; scalar_tac
      unfold switch.if_set; simp only [bit]; split; exacts [(ospec_ok _).2 rfl, Ext.zero_spec]
    ob Ext.add_spec _ _ => r' hr; oend
    exact ⟨hk, ‹_›, rfl, by rw [hr, inv, hy, Finset.sum_range_succ, show x.val = _ from hx, h3, h2, h1]; rfl⟩
  · oend; rwa [show k.val = 8 by scalar_tac] at inv

theorem of_word_spec (h : Has (·.val) bytes.val 4096 (ofByte a)) (first : Usize) (w : U64) :
    switch.of_word bytes first w ⦃ r => r.val = ∑ k ∈ range 64, if w.val.testBit k then a.e (8 * first.val + k) else 0 ⦄ok := by
  unfold switch.of_word
  ob Ext.zero_spec => zero hz
  refine for_inv (fun n r => r.val = ∑ k ∈ range (8 * n), if w.val.testBit k then a.e (8 * first.val + k) else 0) hz ?_
  rintro b r - le inv
  unfold switch.of_word_loop.body; for_next hb
  · ob o_add _ _ => c hc; ob o_mul _ _ => p (hp : _ = 256 * _); ob o_mul _ _ => k (hk : _ = 8 * _); ob o_shr _ _ => u ⟨-, hu⟩; simp only [lift, bind_tc_ok]
    ob o_rem _ _ => d ⟨-, (hd : _ = _ % 256)⟩; ob o_add _ _ => j hj; ob o_sidx _ _ => y hy; ob Ext.add_spec _ _ => r' hr; oend
    replace hd : d.val = w.val >>> (8 * b.val) % 2 ^ 8 := by
      rw [hd, UScalar.cast_val_eq, hu, hk]; rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] <;> omega
    refine ⟨hb, ‹_›, rfl, ?_⟩
    rw [hr, inv, show y.val = _ from h.get hy, Nat.mul_succ, Finset.sum_range_add, ofByte, show j.val / 256 = first.val + b.val by omega]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => if_congr (Bool.eq_iff_iff.1 ?_) (congrArg _ (by omega)) rfl)
    have := congrArg (·.testBit i) (show j.val % 2 ^ 8 = w.val >>> (8 * b.val) % 2 ^ 8 by omega)
    simpa only [Nat.testBit_mod_two_pow, Finset.mem_range.1 hi, decide_true, Bool.true_and, Nat.testBit_shiftRight] using this
  · oend; rwa [show b.val = 8 by scalar_tac] at inv

theorem image_spec (h : Has (·.val) bytes.val 4096 (ofByte a)) (x) : switch.image bytes x ⦃ r => r.val = image a (g x) ⦄ok := by
  unfold switch.image
  ob o_assert _ => _ -; ob Third.number_spec _ => e he
  ob Field.low_spec _ => _ hl; ob of_word_spec h _ _ => p hp; ob Field.high_spec _ => _ hh; ob of_word_spec h _ _ => q hq
  refine ospec_mono (Ext.add_spec _ _) fun r hr => ?_
  rw [hr, hp, hq, hl, hh, he, image, Finset.sum_range_add _ 64 64]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i hi => ?_) (Finset.sum_congr rfl fun i _ => ?_)
  · rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.1 hi)]; simp [Gf.bit]
  · rw [Nat.testBit_div_two_pow, add_comm i]; rfl

theorem images_spec (ha : map.val.map (·.val) = a.es) (hb : table.val.map g = b.gs) (n : Usize) :
    switch.images map table n ⦃ r => Has (·.val) r.val n.val fun i => image a (b.tab .G i) ⦄ok := by
  unfold switch.images
  ob by_bytes_spec ha => bytes h
  refine listed_spec _ _ fun i _ => ?_
  closure; ob entry_spec (R := .G) hb _ => x hx
  exact hx ▸ image_spec h _

theorem composed_spec (ha : map.val.map (·.val) = a.es) (hb : table.val.map g = b.gs) (hc : weights.val.map (·.val) = c.es) (n : Usize) :
    switch.composed map table weights n ⦃ r => Has (·.val) r.val 128 fun k => ∑ i ∈ range n.val, c.e i * image a (b.tab .G i * Gf.T ^ k) ⦄ok := by
  unfold switch.composed
  ob by_bytes_spec ha => bytes h
  refine listed_spec (n := 128#usize) _ _ fun k _ => ?_
  closure; ob Third.of_spec _ => t (ht : _ = Gf.T); ob Third.power_spec Third.lawfulG _ _ => x (hx : g x = g t ^ _)
  rw [ht, UScalar.cast_val_eq, Nat.mod_eq_of_lt ((Field.ltSize k).trans (by decide))] at hx
  unfold switch.weighed
  ob Ext.zero_spec => zero hz
  refine for_inv (fun n r => r.val = ∑ i ∈ range n, c.e i * image a (b.tab .G i * Gf.T ^ k.val)) hz ?_
  rintro i r - le inv
  unfold switch.weighed_loop.body; for_next hi
  · ob entry_spec (R := .E) hc _ => w (hw : w.val = _); ob entry_spec (R := .G) hb _ => y hy; ob Third.times_spec Third.lawfulG _ _ => p (hp : g p = g y * g x)
    ob image_spec h _ => u hu; ob Ext.mul_spec _ _ => v hv; ob Ext.add_spec _ _ => r' hr; oend
    exact ⟨hi, ‹_›, rfl, by rw [hr, inv, hv, hu, hp, hy, hx, hw, Finset.sum_range_succ]; rfl⟩
  · oend; rwa [show n.val = i.val by scalar_tac]
end FV.Switch
