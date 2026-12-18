-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The exact rules with all kinds read no stored tensor. -/
import Dyadic.Unread
import KL.MixLine
namespace Readable.Roll.Blended
open KL KL.Spec KL.Ends KL.Bf16 KL.Bf16.Mix
variable {Z : Frame} {B : Spec.Batch} {i : ℕ} {x : Dy}
section
variable {t : Spliced} (a : Let plain t.a) (b : Let plain t.b)
include a b
theorem lets_on {f : Lin} : Lets plain (f.on t) := by lets
theorem never {r : Never} : Lets plain (r.on t) := by unfold Never.on; lets lets_on
theorem lets_laid {l} : Longly plain (Scan.laid t l) := .mk' (.mk' (.map fun _ => never a b) (by lets)) .nil .nil .nil .nil
end
variable {K : Scan} {E : Experts} (h : Long plain x)
theorem lets_walkRules : All (Lets plain) (K.walkRules B i) := by
  (lets lets_on); all_goals exact never (by lets) (by lets)
theorem lets_windows : Long plain (K.windows B i) := by lets lets_on
theorem lets_normed' : Longly plain (K.normed' B i) := by lets
include h
theorem lets_marginSum : Long plain (K.marginSum Z B i x) := by lets lets_on
theorem worded : All (Longly plain) (K.worded Z B i x) := by lets Float.lets_rules Float.lets_form lets_on lets_laid lets_walkRules lets_marginSum
theorem entered : All (Longly plain) (K.entered Z B i x) := by lets Float.lets_rules Float.lets_form lets_on lets_laid
theorem ruled : All (Longly plain) (K.ruled Z B i x) := by
  refine (worded h).append ((entered h).append ?_); lets Float.lets_rules Float.lets_form lets_on lets_windows lets_normed'
omit h in
theorem kept : All (Longly plain) (K.kept Z B i x) := by
  lets Float.lets_strict Float.lets_hashed Float.lets_tights Float.lets_form lets_on
theorem experts : All (Longly plain) (E.rules Z B i x) := by
  unfold Experts.rules; lets Float.lets_rules Float.lets_form
omit h
theorem more : All (Longly plain) (E.more B i) := by
  simp only [Experts.more, Experts.hashed, List.flatMap_cons, List.flatMap_nil, List.map]
  lets Float.lets_strict Float.lets_hashed Float.lets_tights
open Roll.Float
variable {S : Sizes} {r : Reach}
include h in
theorem heads : All (Longly plain) (@headRules Z B i x r) ∧ All (Longly plain) (@headMore Z B i x r) := by
  simp only [headRules, headMore, headPlates, attentionRules, attentionPlates, List.take, List.map_append, List.map]
  constructor <;> lets Float.lets_rules lets_normRules lets_form lets_strict lets_hashed lets_tights
theorem gated : All (Longly plain) (gatedRules Z B i) ∧ All (Longly plain) (gatedMore Z B i) := by
  simp only [gatedRules, gatedMore, expertRules, expertMore, expertPlates, List.map, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.eraseIdx]
  constructor <;> lets Float.lets_rules lets_normRules lets_form lets_strict lets_hashed lets_tights
theorem layer : Longly plain (@Plan.layerRules (S.plan Z) B i r) ∧ Longly plain (@Plan.layerMore (S.plan Z) B i r) := by
  have x : Long plain (streamEx Z B i) := lets_streamEx; have y : Long plain (middles Z B i).value := by lets
  have a := @heads Z B i _ x r; have b := @gated Z B i
  simp only [Plan.layerRules, Plan.layerMore, Plan.middleSum, Plan.addedSum, furtherEx, Sizes.plan, Scan.part, Experts.part, List.map, List.foldr]
  have c : Longly plain (spelledOut i ((S.plan Z).shapes i)) := by
    simp only [Plan.shapes, Sizes.plan, Plan.parts, Scan.part, Experts.part, List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil]
    (lets)
  refine ⟨.all (.cons c (.cons (.all a.1) (.cons (.all (.cons (.all (ruled x)) .nil)) (.cons ?_ (.cons (.all b.1)
    (.cons (.all (.cons (.all (experts y)) .nil)) (.cons ?_ .nil))))))), .all (.cons (.all a.2) (.cons (.all (.cons (.all kept) .nil))
    (.cons ?_ (.cons ?_ (.cons (.all b.2) (.cons (.all (.cons (.all more) .nil)) ?_))))))⟩ <;>
  lets Float.lets_rules lets_strict lets_hashed lets_tights
theorem promised : All (Lets plain) ((S.homes Z).flatMap (·.promised B)) := by
  have all : ∀ H ∈ S.homes Z, ∀ t ∈ H.tenants B, Let plain t.1.table.table ∧ ∀ a b, Let plain (t.1.second a b).table.table := by
    simp only [Sizes.homes, Sizes.single, Sizes.double, List.forall_mem_flatMap, List.forall_mem_cons, List.forall_mem_append]
    repeat' first | exact ⟨rfl⟩ | exact List.forall_mem_nil _ | constructor | intro _
  refine ⟨List.forall_mem_flatMap.2 fun H m => List.forall_mem_map.2 (List.forall_mem_map.2 fun c u => ?_)⟩
  have : Let plain c.table := by
    obtain ⟨y, w, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 u); obtain ⟨t, v, u⟩ := List.mem_flatMap.1 w
    rcases List.mem_cons.1 u with rfl | u; · exact (all H m t v).1
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 u; exact (all H m t v).2 q.1 q.2
  lets
variable {Y : Mix.Whole} (e : Y.core = S.core Y.Z)
include e
theorem lets_atRow : Long plain (Y.atRow i) := by
  rw [Mix.Whole.atRow, e]; show Long plain (Dy.sums _ (_ * probedEx Y.Z Y.B i)); lets lets_streamEx
theorem exact : Longly plain Y.exact := by
  have := @lets_atRow (Y := Y) (e := e); have := fun i => (@layer Y.Z Y.B i S Y.B.reach).1
  have : Longly plain (Y.core.rules Y.B) := by
    rw [e]; show Longly plain (.all (_ :: _ :: List.map (@Plan.layerRules (S.plan Y.Z) Y.B · Y.B.reach) _)); (lets lets_streamEx lets_normRules)
  lets Float.lets_rules lets_levels
theorem whole_more : Longly plain Y.more := by
  have := fun i => (@layer Y.Z Y.B i S Y.B.reach).2
  have a : Longly plain ((S.plan Y.Z).core.more Y.B) := by
    show Longly plain (.all ({ exact := { sized := [(streamEx Y.Z Y.B 0, _)] } } :: List.map (@Plan.layerMore (S.plan Y.Z) Y.B · Y.B.reach) _))
    (lets lets_streamEx)
  have : Longly plain (Y.core.more Y.B) := by
    simp only [e, Sizes.core, Core.pinned, Sizes.bare, Core.housed]
    have b := @promised Y.Z Y.B S; generalize List.flatMap _ _ = l at b ⊢; generalize Core.more .. = m at a ⊢
    exact .all (.cons a (.cons (.mk' (.mk' b .nil) .nil .nil .nil .nil) .nil))
  refine .all (.cons this (.cons ?_ (.map fun _ => ?_))) <;> clear * - <;> lets lets_strict lets_tights
end Readable.Roll.Blended
