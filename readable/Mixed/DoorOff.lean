-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The further kinds' rules read no own array. -/
import Floats.DoorInside
import KL.MixLine
namespace Readable.Roll.Blend
open KL KL.Spec KL.Ends KL.Bf16 KL.Bf16.Mix
variable {T : Ends.Terms} {Z : Frame} {B : Spec.Batch} {i : ℕ} {x : Dy}
section
variable {t : Spliced} (a : t.a.kind ≠ .own) (b : t.b.kind ≠ .own)
include a b
theorem near_on {f : Lin} : Near T [] (f.on t) := by off
theorem never {r : Never} : Near T [] (r.on t) := by unfold Never.on; off near_on
theorem near_laid {l} : Offs T (Scan.laid t l) := .mk' (.mk' (.map fun _ => never a b) (by off) .nil) .nil .nil
end
variable {K : Scan} {E : Experts} (h : Off T x)
theorem near_walkRules : All (Near T []) (K.walkRules B i) := by
  (off near_on); all_goals exact never (by off) (by off)
theorem near_windows : Off T (K.windows B i) := by off near_on
theorem near_normed' : Offs T (K.normed' B i) := by have := @Float.words T; off
include h
theorem near_marginSum : Off T (K.marginSum Z B i x) := by off near_on
theorem near_convEx {k on} : Off T (Scan.convEx Z B i x k on) := by off
theorem worded : All (Offs T) (K.worded Z B i x) := by off Float.near_rules Float.near_form near_on near_laid near_walkRules near_marginSum
theorem entered : All (Offs T) (K.entered Z B i x) := by off Float.near_rules Float.near_form near_on near_laid near_convEx
theorem ruled : All (Offs T) (K.ruled Z B i x) := by
  refine (worded h).append ((entered h).append ?_); off Float.near_rules Float.near_form near_on near_windows near_normed'
omit h in
theorem kept : All (Offs T) (K.kept Z B i x) := by
  off Float.near_strict Float.near_hashed Float.near_tights Float.near_form near_on near_convEx
theorem experts : All (Offs T) (E.rules Z B i x) := by
  have := @Float.words T; unfold Experts.rules; off Float.near_rules Float.near_form
omit h
theorem more : All (Offs T) (E.more B i) := by
  simp only [Experts.more, Experts.hashed, List.flatMap_cons, List.flatMap_nil, List.map]
  off Float.near_strict Float.near_hashed Float.near_tights
open Roll.Float
variable {S : Sizes} {r : Reach}
include h in
theorem heads : All (Offs T) (@headRules Z B i x r) ∧ All (Offs T) (@headMore Z B i x r) := by
  have := @words T
  simp only [headRules, headMore, headPlates, attentionRules, attentionPlates, List.take, List.map_append, List.map]
  constructor <;> off Float.near_rules near_normRules near_form near_strict near_hashed near_tights
theorem gated : All (Offs T) (gatedRules Z B i) ∧ All (Offs T) (gatedMore Z B i) := by
  have := @words T
  simp only [gatedRules, gatedMore, expertRules, expertMore, expertPlates, List.map, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.eraseIdx]
  constructor <;> off Float.near_rules near_normRules near_form near_strict near_hashed near_tights
theorem layer : Offs T (@Plan.layerRules (S.plan Z) B i r) ∧ Offs T (@Plan.layerMore (S.plan Z) B i r) := by
  have x : Off T (streamEx Z B i) := near_streamEx; have y : Off T (middles Z B i).value := by off
  have a := @heads T Z B i _ x r; have b := @gated T Z B i
  simp only [Plan.layerRules, Plan.layerMore, Plan.middleSum, Plan.addedSum, furtherEx, Sizes.plan, Scan.part, Experts.part, List.map, List.foldr]
  refine ⟨.all (.cons ?_ (.cons (.all a.1) (.cons (.all (.cons (.all (ruled x)) .nil)) (.cons ?_ (.cons (.all b.1)
    (.cons (.all (.cons (.all (experts y)) .nil)) (.cons ?_ .nil))))))), .all (.cons (.all a.2) (.cons (.all (.cons (.all kept) .nil))
    (.cons ?_ (.cons ?_ (.cons (.all b.2) (.cons (.all (.cons (.all more) .nil)) ?_))))))⟩ <;>
  off Float.near_rules near_strict near_hashed near_tights
theorem promised : All (Near T []) ((S.homes Z).flatMap (·.promised B)) := by
  have all : ∀ H ∈ S.homes Z, ∀ t ∈ H.tenants B, t.1.table.table.kind = .cell ∧ ∀ a b, (t.1.second a b).table.table.kind = .cell := by
    simp only [Sizes.homes, Sizes.single, Sizes.double, List.forall_mem_flatMap, List.forall_mem_cons, List.forall_mem_append]
    repeat' first | rfl | exact List.forall_mem_nil _ | constructor | intro _
  refine ⟨List.forall_mem_flatMap.2 fun H m => List.forall_mem_map.2 (List.forall_mem_map.2 fun c u => ?_)⟩
  have : c.table.kind ≠ .own := by
    obtain ⟨y, w, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 u); obtain ⟨t, v, u⟩ := List.mem_flatMap.1 w
    rcases List.mem_cons.1 u with rfl | u; · simp [all H m t v]
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 u; simp [all H m t v]
  off
variable {Y : Mix.Whole} (e : Y.core = S.core Y.Z)
include e
theorem near_atRow : Off T (Y.atRow i) := by
  rw [Mix.Whole.atRow, e]; show Off T (Dy.sums _ (_ * probedEx Y.Z Y.B i)); off near_streamEx
theorem exact : Offs T Y.exact := by
  have := @words T; have := @near_atRow T (Y := Y) (e := e); have := fun i => (@layer T Y.Z Y.B i S Y.B.reach).1
  have : Offs T (Y.core.rules Y.B) := by
    rw [e]; show Offs T (.all (_ :: _ :: List.map (@Plan.layerRules (S.plan Y.Z) Y.B · Y.B.reach) _)); (off near_streamEx near_normRules)
  off Float.near_rules near_levels
theorem whole_more : Offs T Y.more := by
  have := fun i => (@layer T Y.Z Y.B i S Y.B.reach).2
  have a : Offs T ((S.plan Y.Z).core.more Y.B) := by
    show Offs T (.all ({ exact := { sized := [(streamEx Y.Z Y.B 0, _)] } } :: List.map (@Plan.layerMore (S.plan Y.Z) Y.B · Y.B.reach) _))
    (off near_streamEx)
  have : Offs T (Y.core.more Y.B) := by
    simp only [e, Sizes.core, Core.pinned, Sizes.bare, Core.housed]
    have b := @promised T Y.Z Y.B S; generalize List.flatMap _ _ = l at b ⊢; generalize Core.more .. = m at a ⊢
    exact .all (.cons a (.cons (.mk' (.mk' b .nil .nil) .nil .nil) .nil))
  refine .all (.cons this (.cons ?_ (.map fun _ => ?_))) <;> clear * - <;> off near_strict near_tights
end Readable.Roll.Blend
