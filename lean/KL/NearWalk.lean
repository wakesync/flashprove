-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NearWalk.lean: tests that curves lie near the real functions (kld near): the spec's public tables in one integer architecture, else the schemes' fixed curves. No key asks them. -/
import KL.NearTen
import KL.Walk
import KL.CardsSaysMenu
namespace KL.Ends.Lineup
open KL.Says
def near : Lineup → Bool
  | ten S | every ⟨S, _⟩ .. => tenOk S | menu P D => @Says.Menu.nearOk D P | hybrid .. => floatsOk () && Blend.curvesOk () | _ => floatsOk ()
theorem bare_ok (S : Ten.Settings) : tenOk S.bare = tenOk S := by
  have k (i) : layerOk S.bare i = layerOk S i := by
    unfold layerOk fullOk; rw [S.bare_block]; generalize S.block (i + 1) = L
    obtain ⟨_, _, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _ | _, _, _⟩, _, _, _, _, _, _, _, _, _ | _, _, _⟩ := L <;>
      simp only [Ten.Block.bare, Ten.Block.halves, Option.map, Option.toList, List.map, List.forall_mem_cons, Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq, List.not_mem_nil, false_imp_iff, implies_true] <;> rfl
  simp only [tenOk, k, S.bare_size]
theorem near_bare (U : Lineup) : U.bare.core.near = U.near ∧ U.core.near = U.near := by cases U <;> first | exact ⟨bare_ok _, rfl⟩ | exact ⟨rfl, rfl⟩
end KL.Ends.Lineup
namespace KL.Dsl.Spec
/-- **kld near**, on a spec with its files put in. -/
def near (spec : Spec) : Except String Unit := do Walk.need (← spec.walk).near "curves" "a table misses its bar"
theorem near_key {spec : Spec} {T L fixes} (h : spec.near = .ok ()) (k : spec.derives T L fixes = .ok ()) : L.lineup.near := by
  obtain ⟨U, a, h⟩ := Walk.bind_ok h; obtain ⟨_, b, e, -⟩ := derives_ok k; cases a.symm.trans b
  rw [← L.lineup.near_bare.1, e, U.near_bare.2]; exact Walk.need_ok h
end KL.Dsl.Spec
namespace KL.Says
open KL.Klv KL.Bridge KL.Ends
theorem near_reads {T L whole} (h : suits T L whole) (tests : L.lineup.near) : List.Forall₂ (fun P read => ∀ w, P.branch.Format w → ∀ n ≤ room P.ends, (read w).2.Near (read w).1 n) (pair T L) (programs T L whole) := by
  obtain ⟨-, -, h⟩ := of_decide_eq_true h
  generalize stated T L _ = S at *
  unfold programs pair pairAt Setup.members at *
  generalize unshared T L = B, (L.laid.length == 3) = three, baseOf _ = base, L.lineup = U at *
  have long {Z : Ten.Settings} {M : Model} {short w n} (h : everyOk base Z M) (tests : tenOk Z) (same : Lineup.meant M.body = Lineup.meant (Every.flat Z)) (F : M.body.Format w) : (chunked base Z M short w).2.Near (chunked base Z M short w).1 n := by
    obtain ⟨G, g, -⟩ := (Option.any_eq_true ..).mp h; simp only [chunked, g, Option.elim]; exact joined_near g h tests same F n
  cases U
  case exact => exact .cons (fun _ _ _ _ => Floats.follows tests) .nil
  case hybrid => exact .cons (fun _ _ _ _ => ⟨Floats.follows (Bool.and_eq_true_iff.1 tests).1, Blend.follows (Bool.and_eq_true_iff.1 tests).2⟩) .nil
  case far => exact .cons (fun _ _ _ _ => ⟨Floats.follows tests, Remote.decays, Remote.scaled, fun _ k _ m => Bf16.heat_is k m⟩) .nil
  case every Z P n => exact .cons (fun _ F _ _ => long (of_decide_eq_true h).2.2 tests rfl F.1) .nil
  case ten Z =>
    by_cases z : Z.longer.isSome; · exact .cons (fun _ F _ _ => long (of_decide_eq_true ((if_pos z).symm.trans h)).2.2 tests rfl F.1) .nil
    replace h := (if_neg z).symm.trans h; replace z := Option.not_isSome_iff_eq_none.1 z
    simp only [Lineup.members, Lineup.models, Lineup.pick, readers, chunked, z, Option.elim, Every.flat_none z] at h ⊢
    obtain ⟨-, ok, ⟨b, -⟩, c, r⟩ := of_decide_eq_true h
    refine .cons (fun w F n le i hi => ?_) .nil
    have hj := hi; simp only [Ten.program, shape, List.length_map, List.length_range] at hj; replace hi : i < Z.layers.size := hj
    obtain ⟨⟨x, -⟩, s, g⟩ := of_decide_eq_true (of_decide_eq_true tests i hi)
    rw [show (Ten.program ..).layers.getD i [] = _ from layer_at hj]
    have := ten_follows (M := (Model.ofTen Z).at B T.terms.toManner) b ((Nat.mul_le_mul_left 64 (le.trans (upTo_le _ (max 1024 (32 * B.longest))))).trans c) r ok F.1 hi x s g
    rw [← KL.Ten.channel_size] at this; exact this
  all_goals cases h
end KL.Says
