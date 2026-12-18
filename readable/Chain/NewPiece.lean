-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover's pieces. -/
import Chain.Grows
import Chain.SwitchMath
import Prover.Pieces
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Chain
open KL hiding State Ghost Mind Hid
open Finset Direct
variable [Setting] [Unclassed] {id A : ℕ} {name : String} {a : Spot'} {g : Aside} {r : Hid → Direct.F}
local notation "c" => Setting.parameters.cards
theorem pair_piece {θ : Tabs Direct.F} {v card p} (e : θ id = pieceBits (pairsTable id name A) v) (hc : card < c) (hp : p < 32 * A) :
    (Table.asHashed.V (pairsTable id name A)).pair θ card p = v card p := by
  rw [hashed_piece, Hashed.pair, Hashed.weighed, sum_unitG, (v card p).eq_bits]
  refine sum_congr rfl fun b m => ?_
  have : Table.rows.V (pairsTable id name A) = 128 := congrArg Hashed.planeRows (hashed_piece ..)
  rw [mem_range] at m; have lt : p / 32 < A := by omega
  simp only [Hashed.pairBit, Hashed.pairs, Hashed.slices, e, pieceBits, Slab.shape, Table.V.slab, this]
  simp [pairsTable, hp, clip, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, Nat.mod_one, bitInG, show card ≤ c - 1 by omega, show p / 32 ≤ A - 1 by omega,
    show 4 * (p % 32) + b / 32 ≤ 127 by omega, show b % 32 ≤ 31 by omega, show 32 * (p / 32) + (4 * (p % 32) + b / 32) / 4 = p by omega,
    show 32 * (b / 32 % 4) + b % 32 = b by omega]
theorem piece_table (L : Ledger) (t v h) : (L.think (·.piece t v)).tables h t.id = pieceBits t (v h) :=
  congrFun ((congrFun Mind.get_set _).trans (Function.update_self ..)) h
/-- **A new piece** has the elements v. -/
theorem _root_.Readable.Direct.Spot'.Stands.piece {s v} (st : a.Stands g r) (w : Gains a.s s 0) (new : a.s.count ≤ id ∧ id < s.count)
    (rows : a.w.1.Open (· < a.s.count)) (settled : a.L.Settled v) : let t := pairsTable id name A; let b := a.below a.o s (a.L.think (·.piece t v))
    a.Till g b g r ∧ b.Right t ∧ ∀ h, ∀ card < c, ∀ p < 32 * A, (Table.asHashed.V t).pair (b.θ h) card p = v h card p := by
  intro t b
  have e : (a.L.mind.piece t v).get "table" = Function.update (a.L.mind.get "table") id fun h => pieceBits t (v h) := Mind.get_set ..
  have is h : b.θ h id = pieceBits t (v h) := piece_table ..
  refine ⟨st.newTables w (fun _ m => Mind.get_set_ne (by simp_all)) (fun i m => e ▸ Function.update_of_ne (by omega) ..) (fun h h' u => funext fun i => ?_) rows,
    ⟨⟨rfl, (absurd rfl ·), four_pos, zero_le, nofun⟩, new.2, fun h _ => ⟨by rw [show t.id = id from rfl, is]; exact clip_clip .., fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => ?_, ?_⟩⟩⟩,
    fun h _ u _ => pair_piece (is h) u⟩
  · simp only [Mind.tabs, e, Function.update_apply]; split; exacts [congrArg _ (settled h h' u), congrFun (st.1.tables h h' u) i]
  · simp only [Slab.entry, show t.slab.id = id from rfl, is, pieceBits, clip, Direct.Bit]; split_ifs <;> simp
  · exact ⟨fun _ u v => absurd (u.trans_eq (congrArg Hashed.planeRows (hashed_piece ..))) v.not_gt, fun _ _ => nofun, fun _ _ => nofun⟩
end Readable.Chain
