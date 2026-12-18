-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest filling has firm settings. -/
import Dyadic.Site
import KL.Bf16FillEnds
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16
variable {X : Bf16.Whole} {W : Spec.World} {s : Site} {i : ℕ}
def Firmly (W : Spec.World) (hashed : Bool) (s : Site) : Prop :=
  ∀ z, (s.rules z).Hold W → ∀ e, Ok e → s.entry.Firm hashed (s.bits W e) (z.val W e)
theorem firmly_hashed (h : s.tight.Hold W) (m : s.entry ∈ entries := by listed) (w : s.first + s.entry.width ≤ s.width := by
  rfl) :
    Firmly W true s := fun z r e o => by
  have l := Site.loose (entries_ok _ m).1 w (r e o); have t := (h e o).exact.sized
  refine ⟨?_, fun c => ?_, nofun⟩
  · have := t _ (.head _); simp only [Dy.val_mul, Dy.val_ofNat, l.2.1] at this; convert this using 2; ring; simp
  · rw [← l.2.2.1 (by simp [Site.outs, c])]; exact_mod_cast t (s.value, 2 ^ 128) (by simp [Site.tight, c])
theorem firmly {f n} (h : s.tights.Hold W) (g : (s.strict f n).Hold W) (m : s.entry ∈ entries := by listed)
    (w : s.first + s.entry.width ≤ s.width ∧ f + s.entry.second.width ≤ n := by
      simp only [queries, keys, values, scores, middles, gateSite, neuronSite, Bf16.Whole.margins, site, Site.second,
        Bool.false_eq_true,
        if_true, if_false]; decide) : Firmly W false s :=
  fun z r e o => (firmly_hashed (h.of_all (.head _)) m w.1 z r e o).imp_right (.imp_right fun _ _ => Site.strict_at m w.1 w.2
      (r e o) (g e o))
def layerSites [Reach] (Z : Bf16.Frame) (B : Batch) (i : ℕ) : List (Bool × Site) := [(false, queries Z B i), (false, keys Z B i),
  (false, values Z B i), (false, scores Z B i), (true, mixes Z B i), (false, middles Z B i), (true, gaps Z B i),
  (false, gateSite Z B i false), (false, neuronSite Z B i false), (false, gateSite Z B i true), (false, neuronSite Z B i true),
  (true, outputs Z B i)]
variable (h : X.more.Hold W)
include h
theorem firm_layer (lt : i < X.Z.layers) (e : X.Z.hidden i = 0) : ∀ q ∈ @layerSites X.B.reach X.Z X.B i, Firmly W q.1 q.2 := by
  have := fun y => (((h.of_all (.head _)).of_all (.head _)).of_all (.tail _ (List.mem_map_of_mem
      (List.mem_range.2 lt)))).of_all (R := y)
  simp only [attentionMore, secondMore, if_pos e, expertMore, attentionPlates, expertPlates, single, double, List.map,
      List.cons_append,
    List.nil_append, List.flatMap_cons, List.forall_mem_cons, layerSites] at this ⊢
  obtain ⟨q, k, s, m, o, a, b, c, d, f, u, v, g, x, y, z, r, t, -⟩ := this
  exact ⟨firmly a q, firmly b (k.of_all (.head _)), firmly c (k.of_all (.tail _ (.head _))), firmly d s,
      firmly_hashed (o.of_all (.head _)),
    firmly f m, firmly_hashed (g.of_all (.head _)), firmly y (u.of_all (.head _)), firmly z (u.of_all (.tail _ (.head _))),
    firmly r (v.of_all (.head _)), firmly t (v.of_all (.tail _ (.head _))), firmly_hashed (x.of_all (.head _)), nofun⟩
theorem firm_margins {j} (lt : j < X.ends.turns) : Firmly W false (X.margins j) :=
  have m := h.of_all (.tail _ (.tail _ (List.mem_map_of_mem (List.mem_range.2 lt))))
  firmly (m.of_all (.tail _ (.head _))) (m.of_all (.head _))
end Readable.Direct.Dy
