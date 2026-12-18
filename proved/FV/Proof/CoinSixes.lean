-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- coin_sixes.rs lists KL.digitAt. -/
import FV.Gen.Funs
import FV.Proof.CoinLists
import FV.Proof.TreeKit
import KL.ShortDeal
open Aeneas Aeneas.Std Result Tie fv FV.CoinLists
namespace FV.CoinSixes
variable {out : alloc.vec.Vec U8} {m : ℕ} {g β : ℕ → ℕ}

theorem append_spec {N : Usize} {C : Type} {f : C} {I : core.ops.function.Fn C Usize U8} (h : Has (·.val) out.val m g)
    (hf : ∀ i : Usize, i.val < N.val → I.call f i ⦃ r => r.val = g (m + i.val) ⦄ok) : coin_sixes.append N I out f ⦃ r => Has (·.val) r.val (m + N.val) g ⦄ok := by
  unfold coin_sixes.append; simp only [lift, bind_tc_ok]
  refine ospec_bind (P := fun s => Has (·.val) (out.val ++ s.val.take N.val) (m + N.val) g) ?_ fun s hs => ?_
  · refine for_inv (fun k s => Has (·.val) (out.val ++ s.val.take k) (m + k) g) (by simpa using h) ?_
    rintro i s - le h
    unfold coin_sixes.append_loop.body; for_next hi
    · ob hf i hi => y hy; ob o_aupdate _ _ _ => r ⟨lt, hr⟩; oend
      refine ⟨hi, ‹_›, rfl, ?_⟩
      rw [hr, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by scalar_tac), ← List.append_assoc]
      exact h.push hy
    · oend; rwa [show i.val = N.val by scalar_tac] at h
  · refine ospec_mono (TreeKit.o_extend _ _) fun r e => ?_
    rwa [e, Array.val_to_slice, ← List.take_of_length_le (l := s.val) (i := N.val) (by scalar_tac)]

/-- The list's entries are the bytes β from o on. -/
def From (l : List U8) (β : ℕ → ℕ) (o : ℕ) : Prop := ∀ {i : ℕ} {x : U8}, l[i]? = some x → x.val = β (o + i)

theorem take_spec {l : Slice U8} (h : From l.val β 0) (o : Usize) : byte_io.take 96#usize l o ⦃ r => From r.val β o.val ⦄ok :=
  ospec_mono (ByteIo.take_spec _ _ _) fun r e i x hx => by
    rw [e.2, List.getElem?_take, List.getElem?_drop] at hx
    split at hx; simpa using h hx; cases hx

theorem lows_spec {a : Std.Array U8 96#usize} {o} (h : Has (·.val) out.val m g) (ha : From a.val β o) (e : ∀ i < 96, g (m + i) = β (o + i) % 64) :
    coin_sixes.lows out a ⦃ r => Has (·.val) r.val (m + 96) g ⦄ok := by
  refine append_spec h fun i hi => ?_
  closure; ob o_aidx _ _ => x hx
  rw [e _ hi, ← ha hx]; exact ospec_mono (o_rem _ _) fun _ h => h.2

theorem highs_spec {a : Std.Array U8 96#usize} {o} (h : Has (·.val) out.val m g) (ha : From a.val β o)
    (e : ∀ i < 32, g (m + i) = β (o + i) / 64 + 4 * (β (o + (i + 32)) / 64) + 16 * (β (o + (i + 64)) / 64)) :
    coin_sixes.highs out a ⦃ r => Has (·.val) r.val (m + 32) g ⦄ok := by
  refine append_spec h fun i hi => ?_
  closure; rw [e _ hi]
  ob o_aidx _ _ => x hx; step; ob o_add _ _ => j (hj : _ = _ + 32); ob o_aidx _ _ => y hy; step; step; step; ob o_add _ _ => k (hk : _ = _ + 64); ob o_aidx _ _ => z hz
  step*
  rw [← hj, ← hk, ← ha hx, ← ha hy, ← ha hz]; scalar_tac

theorem digit_eq (β) (k : ℕ) {j} (h : j < 128) : KL.digitAt true β (128 * k + j) = if j < 96 then β (96 * k + j) % 64
    else β (96 * k + j - 96) / 64 + 4 * (β (96 * k + j - 64) / 64) + 16 * (β (96 * k + j - 32) / 64) := by
  simp only [KL.digitAt, if_true, show (128 * k + j) / 128 = k by omega, show (128 * k + j) % 128 = j by omega]

theorem sixes_spec {l : Slice U8} (hl : From l.val β 0) (blocks : Usize) :
    coin_sixes.sixes l blocks ⦃ r => Has (·.val) r.val (128 * blocks.val) (KL.digitAt true β) ⦄ok := by
  unfold coin_sixes.sixes
  ob o_mul _ _ => n -
  refine for_inv (fun k s => Has (·.val) s.val (128 * k) (KL.digitAt true β)) rfl ?_
  rintro k s - le h
  unfold coin_sixes.sixes_loop.body; for_next hk
  · ob o_mul _ _ => o (ho : _ = 96 * _); ob take_spec hl _ => a ha
    ob lows_spec h ha (fun i hi => by rw [digit_eq _ _ (by omega), if_pos hi, ho]) => s h
    refine ospec_bind (highs_spec h ha fun i hi => ?_) fun s h => ?_
    · rw [add_assoc, digit_eq _ _ (by omega), if_neg (by omega), show 96 * k.val + (96 + i) - 96 = o.val + i by omega,
        show 96 * k.val + (96 + i) - 64 = o.val + (i + 32) by omega, show 96 * k.val + (96 + i) - 32 = o.val + (i + 64) by omega]
    oend; exact ⟨hk, ‹_›, rfl, h⟩
  · oend; rwa [show blocks.val = k.val by scalar_tac]
end FV.CoinSixes
