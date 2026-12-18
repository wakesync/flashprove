-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeKlvOnto.lean: all tensors in a branch's format are the weights of some secret. -/
import KL.BridgeKlvBlank
namespace KL.Bridge
open _root_.KL.Even Spec Ends Klv

variable (T : Papers) (L : Setup)
def setsOf : List Among := (L.lineup.late (unshared T L) T.terms.toManner).elim [] (·.2.sets)
def pairOnto : List String := ((pair T L).mapIdx fun d S => let laid := L.laid.getD d []; let shape := T.pair.shape; let D := S.branch.onceData
  need ((withinAxes laid S.branch.once (setsOf T L) ∧ L.tidy.isEmpty) ∧ (D.map (·.1)).Nodup ∧ ∀ q ∈ D, q.1.kind = .data ∧ allIn q.2.1 fun l => |q.2.2 l| ≤ 2 ^ 126) (fun _ => "the format's reach") ++
  ontoBy T.part.door T.pair.modulus shape laid L.word d ((L.empty d).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩])).flatten
/-- The format is what the one-time rules and the sets say. -/
def Formed : Prop := ∀ S ∈ pair T L, let b := S.branch
    (∀ w, b.once.Passes b.onceData w → (∀ q ∈ setsOf T L, q.Holds w) → b.Format w) ∧
      ∀ w, b.Format w → (∀ q ∈ setsOf T L, q.Holds w) ∧ (b.once.Passes b.onceData w ∨ Fills (·.kind = .cell) fun W => Spec.Based b.onceData W → W.weights = w → b.once.Hold W)
theorem flat_format (c : flatSizes T L = []) (h : let B := unshared T L; L.lineup.served ∧ L.lineup.roomy B ∧ ∀ q ∈ honestyAt T L B, q.1.fits q.2.toHonest q.2.most) : Formed T L := by
  obtain ⟨⟨n, z, ok⟩, -, forced⟩ := flat_facts T L c
  obtain ⟨s, room, fits⟩ := h
  intro S m
  rw [pair, ← honesty_fst] at m
  rcases List.mem_append.1 m with m | m <;> obtain ⟨q, y, rfl⟩ := List.mem_map.1 m <;> replace m := y
  · obtain ⟨_, H⟩ := q
    obtain ⟨S, k, rfl⟩ := honesty_mem T L m; obtain ⟨r, t⟩ := honesty_total T L s _ m; obtain ⟨x, w, o⟩ := z.2.1 _ (model_mem T L k)
    have no : L.lineup.late (unshared T L) T.terms.toManner = none := by by_contra n; obtain ⟨_, n⟩ := Option.ne_none_iff_exists'.1 n; simp [Setup.models, (Lineup.late_members n).2] at k
    have tot := flat_total T L c s room k m
    have h := (Lineup.agrees S k).total o (fits _ m) (forced S k).1 tot.1 ⟨r.worked, tot.2⟩ (flat_limited T L z.1 ok S k)
    exact ⟨fun _ ⟨W, B, e, H⟩ _ => e ▸ (forced S k).2.1.format W B H, fun w f => ⟨by simp [setsOf, no], .inr (h.once w ⟨r.valid w f.1, f⟩)⟩⟩
  replace m := Option.mem_toList.1 m
  rw [setsOf, m]
  rcases Lineup.late_cases m with ⟨W, j, rfl⟩ | ⟨X, j, rfl⟩ | ⟨X, j, rfl⟩ <;> exact ⟨fun _ a b => ⟨b, a⟩, fun _ f => ⟨f.1, .inl f.2⟩⟩
theorem pair_format {P once batch} (c : pairFaults T L once batch = []) (c' : pairBack T L P once batch = []) : Formed T L :=
  flat_format T L (pair_parts T L c).1 (of_decide_eq_true (need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c').1).1).1))
theorem fills_pass {D : Spec.Data} {R : Rules} {w : Tensors} (one : (D.map (·.1)).Nodup) (kinds : ∀ q ∈ D, q.1.kind = .data ∧ allIn q.2.1 fun l => |q.2.2 l| ≤ 2 ^ 126) (small : ∀ i k l, 2 * |w i k l| < prime) :
    Fills (·.kind = .cell) (fun W => Spec.Based D W → W.weights = w → R.Hold W) → R.Passes D w := fun ⟨V, sm, h⟩ => by
  obtain ⟨W, B, e⟩ := based_in (W := fun n => if n.kind = .cell then V n else if n.kind = .weight then w n.layer n.key else 0) (fun n l => by split_ifs; exacts [sm .., small .., by simp [Spec.prime]]) one kinds
  exact ⟨W, B, funext₂ fun i k => e ⟨.weight, i, k⟩ nofun, h W (fun n k => (e n (k ▸ nofun)).trans (if_pos k)) B (funext₂ fun i k => e ⟨.weight, i, k⟩ nofun)⟩
/-- **The layout is onto.** -/
theorem pair_onto (c : Formed T L) (o : pairOnto T L = []) (y : (T.guarded (pairMeaning T L)).Secrets) {d S} (m : S ∈ (pair T L)[d]?) {w : Tensors}
    (small : ∀ i k l, 2 * |w i k l| < prime) (f : S.branch.Format w) : ∃ x : (T.guarded (pairMeaning T L)).Secrets, L.branch x.1.1 = d ∧ x.2 = y.2 ∧ Agree (L.laid.getD d []) (L.at .weight x.1.1 x.1.1) w := by
  have pr : ((HashCore.F128.p128 : ℕ) : ℤ) = prime := by decide +kernel
  obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.1 m
  obtain ⟨c₁, c₂⟩ := List.append_eq_nil_iff.1 (List.flatten_eq_nil_iff.1 o _ (List.mem_mapIdx.2 ⟨d, hd, rfl⟩))
  obtain ⟨⟨r, bare⟩, one, kinds⟩ := of_decide_eq_true (need_nil.1 c₁)
  obtain ⟨back, forth⟩ := c _ (List.getElem_mem hd); obtain ⟨sets, p⟩ := forth w f
  replace p := p.elim id (fills_pass one kinds small)
  obtain ⟨x, a, same, word⟩ := ontoBy_ok (p := HashCore.F128.p128) pr c₂ w small
  have three : (pair T L).length ≤ 3 := Lineup.length_members.2
  have e : L.branch x = d := by rw [Layout.branch, (word _ ok_zero).1, ZMod.val_cast_of_lt (by have := Big.low (p := HashCore.F128.p128); omega)]
  have v := agree_passes r same (fun i k l => least_small pr _) (fun q m => (kinds q m).1) sets p
  subst e
  refine ⟨(⟨x, a, ⟨⟨_, by rw [List.getElem?_map, List.getElem?_eq_getElem hd]; rfl, back _ v.1 v.2⟩, List.isEmpty_iff.1 bare ▸ nofun⟩, fun e he => (word e he).1, fun q hq j hj r hr => ?_⟩, y.2), rfl, rfl, same⟩
  simpa using (word _ ((ok_zero.update (v := ⟨q.1, 0⟩) hj).update (v := ⟨q.2.2, 1⟩) hr)).2 _ (List.mem_map_of_mem hq)
end KL.Bridge
