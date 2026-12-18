-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- op_late.rs computes FV.Op.Late.eval. -/
import FV.Gen.Funs
import FV.Op.Late
import FV.Proof.OpSum
import FV.Proof.Halves
import FV.Proof.CoinLists
import FV.Proof.FieldSmall
import FV.Proof.FieldDigits
open Aeneas Aeneas.Std Result Tie fv
namespace FV.OpLate
open Field (z)
open Residue (res sum unit Valid Prepared)
open CoinLists (listed_spec)
open Halves (word_spec)
variable {m : residue.Modulus} {n h : ℕ} {table : Slice field.F} {a : Val}

theorem entry_spec (ha : table.val.map z = a.fs) (i : Usize) : table.index_usize i ⦃ y => z y = a.f i.val ⦄ok := Halves.entry_spec (R := .F) ha i

section
variable (V : Valid m n)
include V

theorem radix_spec {α : Type} {k : residue.Factor → Result α} {Q : α → Prop} {rows} (next : ∀ f, Prepared n f (2 ^ 128) → k f ⦃ r => Q r ⦄ok) :
    (do let q ← m.radix; let f ← m.prepare q rows; k f) ⦃ r => Q r ⦄ok := by
  ob Residue.radix_spec V => q hq; ob Residue.prepare_spec V _ _ => f hf; exact next f (hq ▸ hf)

theorem whole_spec {f} (g : Prepared n f (2 ^ 128)) (x) : op_late.whole m f x ⦃ r => res n r = x.val ⦄ok := by
  unfold op_late.whole; ob o_any _ => _ -; split
  · exact ospec_mono (Residue.scaled_spec V g _ _) fun r e => by rw [e, Residue.radix_res V, Residue.res_zero, add_zero]
  · exact Residue.of_spec V _

omit V in
/-- Both uses of the integer of least absolute value. -/
theorem sign_spec {α : Type} (a : field.F) {k k' : U128 → Result α} {Q : ZMod n → α → Prop} (hk : ∀ x, k x ⦃ r => Q x.val r ⦄ok) (hk' : ∀ x, k' x ⦃ r => Q (-x.val) r ⦄ok) :
    (do let x ← a.value; let half ← field.P / 2#u128; if x ≤ half then k x else (do let d ← field.P - x; k' d)) ⦃ r => Q (z a).valMinAbs r ⦄ok := by
  ob Field.value_spec _ => x hx; ob o_div _ _ => half ⟨-, hh⟩
  replace hh : half.val = HashCore.F128.p128 / 2 := by rw [hh, Field.P_val]; rfl
  rw [ZMod.valMinAbs_def_pos, ← hx, ← hh]
  split <;> rename_i c
  · rw [if_pos (by exact c), Int.cast_natCast]; exact hk x
  · ob o_sub _ _ => d ⟨le, hd⟩
    rw [if_neg (by exact c), Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← neg_sub, ← Field.P_val, ← Nat.cast_sub le, ← hd]; exact hk' d

theorem signed_spec {f} (g : Prepared n f (2 ^ 128)) (a : field.F) : op_late.signed m f a ⦃ r => res n r = (z a).valMinAbs ⦄ok :=
  sign_spec (Q := fun x r => res n r = x) a (whole_spec V g) fun x => ospec_bind (whole_spec V g x) fun y hy =>
    ospec_mono (Residue.minus_spec V _ _) fun r hr => by rw [hr, hy, Residue.res_zero, zero_sub]

theorem add_limb_spec (total limb weight) : op_late.add_limb m total limb weight ⦃ r => sum n r = sum n total + (z limb).valMinAbs * unit n * res n weight ⦄ok := by
  unfold op_late.add_limb; split
  · oend; simp [*]
  exact sign_spec (Q := fun x r => sum n r = sum n total + x * unit n * res n weight) limb (Residue.more_spec V _ · _) fun x =>
    ospec_bind (Residue.minus_spec V _ _) fun y hy => ospec_mono (Residue.more_spec V _ _ _) fun r hr => by rw [hr, hy, Residue.res_zero, res]; ring

theorem joined_spec (ha : table.val.map z = a.fs) (first : Usize) {weights : Slice residue.Q} {count}
    (hw : weights.val.map (res n) = (List.range count).map fun j => 2 ^ 128 * 2 ^ (64 * j)) : op_late.joined m table first weights ⦃ r =>
      sum n r = (∑ j ∈ Finset.range count, (a.f (first.val + j)).valMinAbs * 2 ^ (64 * j) : ℤ) ⦄ok := by
  have length : weights.val.length = count := by simpa using congrArg List.length hw
  unfold op_late.joined; ob Residue.begin_spec (n := n) _ => t ht
  refine for_inv (fun k r => sum n r = (∑ j ∈ Finset.range k, (a.f (first.val + j)).valMinAbs * 2 ^ (64 * j) : ℤ)) (by simp [ht]) ?_
  rintro k s - le inv
  unfold op_late.joined_loop.body; for_next hk
  · ob o_add _ _ => p hp; ob entry_spec ha _ => y hy; ob o_sidx _ _ => w e; ob add_limb_spec V _ _ _ => r hr; oend
    refine ⟨hk, ‹_›, rfl, ?_⟩
    rw [hr, inv, hy, hp, CoinLists.Has.get hw e, Finset.sum_range_succ, mul_assoc, ← mul_assoc (unit n), mul_comm (unit n), V.cancel]; push_cast; ring
  · oend; rwa [show count = k.val by scalar_tac]

theorem limbs_spec (ha : table.val.map z = a.fs) (rows stride count : Usize) : op_late.limbs m table rows stride count ⦃ r => r.val.map (res n) =
    (List.range rows.val).map fun i => ((∑ j ∈ Finset.range count.val, (a.f (stride.val * i + j)).valMinAbs * 2 ^ (64 * j) : ℤ) : ZMod n) ⦄ok := by
  unfold op_late.limbs
  split <;> rename_i c
  · refine radix_spec V fun f g => listed_spec _ _ fun i _ => ?_
    closure; ob o_mul _ _ => p hp; ob entry_spec ha _ => y hy
    exact ospec_mono (signed_spec V g _) fun r hr => by simp [c, hr, hy, hp]
  · ob Residue.radix_spec V => q hq; ob Residue.of_spec V _ => b hb
    replace hb : res n b = 2 ^ 64 := by rw [hb]; simp; norm_num
    let G (j) : ZMod n := 2 ^ 128 * 2 ^ (64 * j)
    refine ospec_bind (P := (CoinLists.Has (res n) ·.val count.val G)) (for_inv (fun k s => CoinLists.Has (res n) s.1.val k G ∧ res n s.2 = G k) ⟨rfl, by simp [G, hq]⟩ ?_)
      fun weights hw => listed_spec _ _ fun i _ => ?_
    · rintro i ⟨s, x⟩ - le ⟨h, e⟩
      unfold op_late.weights_loop.body; for_next hi
      · ob o_push _ _ => r hr; ob Residue.times_spec V _ _ => y hy; oend
        exact ⟨hi, ‹_›, rfl, hr ▸ h.push e, hy.trans (by rw [e, hb]; simp only [G, mul_add_one, pow_add, mul_assoc])⟩
      · oend; rwa [show count.val = i.val by scalar_tac]
    · closure; ob o_mul _ _ => p hp
      ob joined_spec V ha _ (by rw [o_deref]; exact hw) => t ht
      exact ospec_mono (Residue.finish_spec V _) fun r e => by rw [e, ht, hp]

theorem word_res (x) : op_late.word m x ⦃ r => res n r = x.val * unit n ⦄ok := by
  unfold op_late.word; ob o_any _ => _ -; split
  · exact ospec_mono (Residue.plus_spec V _ _) fun r e => by rw [e, Residue.res_zero, add_zero, res]
  · ob Residue.of_spec V _ => y hy; ob Residue.value_spec V _ => r e; oend
    have : NeZero n := ⟨by have := V.odd; omega⟩
    rw [res, e, ZMod.natCast_zmod_val, hy]

theorem signed_word_spec (a : field.F) : op_late.signed_word m a ⦃ r => res n r = (z a).valMinAbs * unit n ⦄ok :=
  sign_spec (Q := fun x r => res n r = x * unit n) a (word_res V) fun x => ospec_bind (word_res V x) fun y hy =>
    ospec_mono (Residue.minus_spec V _ _) fun r hr => by rw [hr, hy, Residue.res_zero, zero_sub, neg_mul]

theorem number_spec (a grown) : op_late.number m a grown ⦃ r => r.val = ((if grown then 2 ^ 128 else 1) * res n a).val ⦄ok := by
  unfold op_late.number; ob o_assert _ => _ lt; split
  · oend; rw [Residue.radix_res V, ZMod.val_natCast_of_lt (by rw [← V.q]; simp_all)]
  · rw [one_mul]; exact Residue.value_spec V a

theorem spread_spec {data : Slice U8} (ha : ByteIo.bytes data.val = a.bytes) (first count : Usize) : op_late.spread m data first count ⦃ r =>
    r.val.map (res n) = (List.range count.val).map fun i => ((a.bit (first.val + i) : ℕ) : ZMod n) ⦄ok := by
  unfold op_late.spread
  ob Residue.of_spec V _ => one e
  refine listed_spec _ _ fun i _ => ?_
  closure; ob o_add _ _ => p hp; step as ⟨b, hb⟩; ob o_mul _ _ => r hr; oend
  rw [res, hr, Nat.cast_mul, mul_right_comm, ← res, e]
  simp [hb, hp, Field.bitAt, Val.bit, Value.byte_eq ha]
end

variable (V : Valid m (2 * h + 1))

include V in
theorem reduced_spec {f x v} (g : Prepared (2 * h + 1) f (2 ^ 128)) (exact : FieldDigits.Exact x v) : op_late.reduced m f x ⦃ r => res (2 * h + 1) r = v * Residue.unit (2 * h + 1) ⦄ok := by
  unfold op_late.reduced
  ob exact.number => ⟨low, top⟩ e; ob Residue.value_spec V _ => k hk
  simp only [lift, bind_tc_ok]; ob o_add _ _ => a ha
  refine ospec_mono (Residue.product_spec V g _) fun r hr => ?_
  rw [hr, Residue.radix_res V, ha, Nat.cast_add, hk, ZMod.natCast_zmod_val, res, ← e, show (UScalar.cast .U128 top).val = top.val by simp]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  linear_combination (-(top.val : ZMod (2 * h + 1))) * V.cancel

include V in
theorem picks_spec {data : Slice U8} {tables : Slice residue.Q} {b : Val} (ha : ByteIo.bytes data.val = a.bytes)
    (hb : tables.val.map (res (2 * h + 1)) = b.rs.map Nat.cast) (w : Slice Usize) : op_late.picks m data tables w ⦃ r =>
    let w k := (w.val.map (·.val)).getD k 0
    r.val.map (res (2 * h + 1)) = (List.range (w 2)).map fun i =>
      ∑ k ∈ Finset.range (w 3), b.tab (.late h) (w 5 + w 4 * k + a.byte (w 0 + w 1 * i + k) % w 4) ⦄ok := by
  have entry (i) : b.tab (.late h) i = (Field.nats tables.val i : ℕ) * Residue.unit (2 * h + 1) := by
    have := congrArg (·[i]?) hb
    simp only [List.getElem?_map] at this
    simp only [Val.tab, Field.nats, List.getD_eq_getElem?_getD]
    revert this; cases tables.val[i]? <;> cases b.rs[i]? <;> simp [res, eq_comm]
  have copied : op_late.words tables ⦃ r => r.val = tables.val ⦄ok := by
    refine ospec_mono (listed_spec id (tables.val.getD · 0#u128) fun i _ => ?_) fun r e => (List.map_id _).symm.trans (Eq.trans e ?_)
    · closure; ob o_sidx _ _ => y hy; oend; simp [hy]
    · exact List.ext_getElem (by simp) fun i _ hi => by simp [hi]
  unfold op_late.picks
  ob word_spec _ _ => _ e0; ob word_spec _ _ => _ e1; ob word_spec _ _ => _ e2; ob word_spec _ _ => _ e3; ob word_spec _ _ => _ e4; ob word_spec _ _ => _ e5
  ob copied => words same
  ob FieldDigits.pick_totals_spec _ _ _ _ _ _ => totals exact
  erw [e0, e1, e2, e3, e4, e5]
  refine radix_spec V fun f g => listed_spec _ _ fun i _ => ?_
  closure; ob o_sidx _ _ => t ht
  refine ospec_mono (reduced_spec V g (exact _ _ (o_deref totals ▸ ht))) fun r e => ?_
  simp only [e, Nat.cast_sum, Finset.sum_mul, entry, o_deref, same, field_digits.Rows.byte, Value.byte_eq ha]

include V in
theorem residues_spec (code : Usize) (x : value.Args) (w : Slice Usize) : op_late.residues m code x w ⦃ r =>
    Halves.ofList (.late h) (r.val.map (res _)) = Op.Late.under h code.val x.vals (w.val.map (·.val)) ⦄ok := by
  have table {l : List residue.Q} {n g} (e : l.map (res (2 * h + 1)) = (List.range n).map g) : Halves.ofList (.late h) (l.map (res _)) = .table (.late h) n g :=
    (congrArg _ e).trans (Halves.table_eq (.late h) n g).symm
  have same : unit (2 * h + 1) = Op.Late.unit h := by rw [unit, Residue.half, show (2 * h + 1) / 2 = h by omega]; rfl
  unfold op_late.residues
  ob o_assert _ => _ known
  simp only [Bool.or_eq_true, decide_eq_true_eq] at known
  split_ifs with h1 h9 h2 h5 h3 h0 h4 h10 h11 h12
  · subst h1
    exact ospec_mono (OpSum.nests_spec (Nests.late V) _ _) fun r e => table (OpSum.nats_eq w.val 0 ▸ e)
  · subst h9
    exact ospec_mono (Polys.polys_spec (Nests.late V) _ _) fun r e => table e
  · subst h2
    ob Value.get_spec _ _ => a ha; ob Value.rs_spec V _ => s hs; ob Value.get_spec _ _ => b hb; ob Value.rs_spec V _ => t ht
    rw [ha] at hs; rw [hb] at ht
    exact Halves.halve_spec (Halves.late V) (Nests.late V) rfl hs ht _
  · subst h5
    ob Value.get_spec _ _ => a ha; ob Value.fs_spec _ => s hs; ob word_spec _ _ => _ e0; ob word_spec _ _ => _ e1; ob word_spec _ _ => _ e2
    refine ospec_mono (limbs_spec V hs _ _ _) fun r e => ?_
    rw [ha, ← e0, ← e1, ← e2] at e; exact table e
  · subst h3
    ob Value.get_spec _ _ => a ha; ob Value.rs_spec V _ => s hs
    rw [ha] at hs
    exact Halves.raise_spec (Halves.late V) hs _
  · subst h0
    refine ospec_mono (OpSum.constants_spec (Nests.late V) _) fun r e => table (e.trans ?_)
    simp only [OpSum.nats_eq, List.length_map]
  · subst h4
    ob Value.get_spec _ _ => a ha; ob Value.bytes_spec _ => s hs; ob word_spec _ _ => _ e0; ob word_spec _ _ => _ e1
    refine ospec_mono (spread_spec V hs _ _) fun r e => ?_
    rw [ha, ← e0, ← e1] at e; exact table e
  · subst h10
    ob Value.get_spec _ _ => a ha; ob Value.bytes_spec _ => s hs; ob Value.get_spec _ _ => b hb; ob Value.rs_spec V _ => t ht
    rw [ha] at hs; rw [hb] at ht
    exact ospec_mono (picks_spec V hs ht _) fun r e => table e
  · subst h11
    ob Value.get_spec _ _ => a ha; ob Value.fs_spec _ => s hs; ob word_spec _ _ => _ e0
    refine ospec_mono (listed_spec (res _) (fun i => ((a.abs.f i).valMinAbs : ZMod (2 * h + 1)) * Op.Late.unit h) fun i _ => ?_) fun r e => by rw [ha, ← e0] at e; exact table e
    closure; ob entry_spec hs _ => y hy; exact hy ▸ same ▸ signed_word_spec V y
  · subst h12
    refine ospec_mono (listed_spec (n := 2#usize) (res _) (fun i => if i = 0 then Op.Late.unit h else 2 ^ 128) fun i _ => ?_) fun r e => table e
    closure; split
    · oend; simp [res, *]
    · rw [if_neg (by scalar_tac)]; exact Residue.radix_spec V
  · obtain rfl : code = 7#usize := by simpa [*] using known
    refine ospec_mono (listed_spec (n := 1#usize) (res (2 * h + 1)) (fun _ => (h + 1 : ℕ)) fun _ _ => ?_) fun r e => table e
    closure; ob o_div _ _ => _ ⟨-, e1⟩; ob o_add _ _ => k e2
    exact (show k.val = h + 1 by have := V.q; scalar_tac) ▸ Residue.of_spec V k

@[step] theorem run_spec (code : Usize) (x : value.Args) (w : Slice Usize) :
    op_late.run code x w ⦃ v => v.abs = Op.Late.eval code.val x.vals (w.val.map (·.val)) ⦄ok := by
  unfold op_late.run
  split <;> rename_i h8
  · subst h8
    ob Value.get_spec _ _ => a ha; ob Value.fs_spec _ => s hs; ob entry_spec hs _ => y hy; ob Field.value_spec _ => _ e0
    ob o_rem _ _ => _ ⟨-, e1⟩; ob o_div _ _ => k ⟨-, e2⟩; ob o_mul _ _ => _ e3; ob o_add _ _ => q e4; ob Residue.new_spec _ => m V; oend
    rw [e4, e3] at V
    rw [Value.abs_late V, e2, e1, e0, hy, ha]; rfl
  ob Value.get_spec _ _ => a ha; ob Value.modulus_spec _ => m V
  ob o_srange' _ _ => which ⟨-, -, e⟩
  have rest : (⟨x.registers, x.shared, which⟩ : value.Args).vals = x.vals.tail := by simp [value.Args.vals, e, List.take_of_length_le]
  rw [Op.Late.eval, ← rest, ← show a.abs = x.vals.getD 0 .none from ha]
  swap; · exact fun e => h8 (UScalar.eq_of_val_eq e)
  split <;> rename_i h6
  · subst h6
    ob Value.get_spec _ _ => b hb; ob Value.rs_spec V _ => s hs; ob word_spec _ _ => n e0; ob word_spec _ _ => g e1
    refine ospec_bind (listed_spec z (fun i => (ZMod.val ((if g.val = 1 then 2 ^ 128 else 1) * b.abs.tab (.late a.abs.half) i) : Z)) fun i _ => ?_) fun r hr => ?_
    · closure; ob Halves.entry_spec (R := .late _) hs _ => y hy; ob number_spec V _ _ => u hu; oend
      simp only [z, hu, hy, decide_eq_true_eq, UScalar.eq_equiv, UScalar.ofNatCore_val_eq]
    · oend; rw [hb, ← e0, ← e1] at hr; exact congrArg Val.prime hr
  · ob residues_spec V _ _ _ => r hr; oend; exact (Value.abs_late V r).trans hr
end FV.OpLate
