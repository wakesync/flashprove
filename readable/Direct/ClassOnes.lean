-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A number on the live entries of axes. -/
import Direct.ClassBlock
namespace Readable.Menu.Said
open Direct Direct.Once
variable [Setting] {c : Scene}
theorem ones_seen {a : Tensor.V} {B : Axes} {f vs us xs zs} (h : Sees c a xs zs f) (e : xs = []) (_ : varsOn c.toGating B = vs) (_ : vs.map (·.name, 0) = us) (z : c.Sizes B us)
    (t : (spelt c.toGating (vs.map (·.name)) [] B [] us ∧ (bare B).Nodup ∧ ∀ v ∈ B, 1 < v.size : Bool)) :
    Sees c (B.foldl (fun x v => x * ⟨(ones v).axes, [{ factors := [(ones.V v "ones", (ones v).axes)] }]⟩) a) us us f := by
  subst e; obtain ⟨s, n, big⟩ := of_decide_eq_true t; obtain ⟨-, -, -, p, l⟩ := of_decide_eq_true s; have u := (spelt_sized s z).1
  have : ∀ a : Tensor.V, a.Fair → let x := B.foldl (fun (x : Tensor.V) v => x * (ones.V v "ones" : Tensor.V)) a
      (∀ θ, Val x θ fun η => ind (Alive B η) * a.val θ η) ∧ (∀ v, v ∈ x.axes ↔ v ∈ a.axes ∨ v ∈ bare B) ∧ ∀ v m, x.Bears v m → a.Bears v m ∨ Bounds' B v m := by
    clear * - u big; induction B with
    | nil => exact fun a G => ⟨fun _ => (Val.self G).congr (by simp [Alive]), by simp [bare], fun _ _ => .inl⟩
    | cons w B ih =>
      intro a G
      have o := showsOn_ones (name := "ones") ⟨u.1.sub (B := [w]) (by simp), by simpa using u.2 w (.head _)⟩ (one_pos.trans (big w (.head _))) (by simp) (.inr (big w (.head _)))
      have v θ := (Val.self G).mul' (o.2 θ) (.inr (.inl rfl))
      obtain ⟨x, y, z⟩ := ih (fun v m => big v (.tail _ m)) ⟨u.1.sub (by simp), fun v m => u.2 v (.tail _ m)⟩ _ (v 0).1
      refine ⟨fun θ => (x θ).congr fun η r => ?_, fun v => by rw [List.foldl_cons, y, mem_mul, o.1.1.1.1]; simp [bare, or_assoc], fun v m k => (z v m k).elim
        (fun k => (bears_mul G (o.2 0).1 k).imp_right fun k => (o.1.1.bears.1 k).imp fun _ => .imp_left (by simp +contextual)) fun k => .inr (k.imp fun _ => .imp_left (.tail _))⟩
      rw [(v θ).2 η r, show Alive (w :: B) η ↔ _ from alive_append (A := [w]), ind_and]; ring
  obtain ⟨x, y, w⟩ := this a h.fair
  exact .living _ us part_sub (x 0).1 (((List.perm_ext_iff_of_nodup (x 0).1.axes.1 n).2 fun v => by simp [y, h.axes]).trans p)
    (fun v m k => (w v m k).resolve_left fun k => by simpa using h.bears v m k) z l fun θ W o η e m => (h.val θ W o η e m).1 nofun ▸ (x θ).2 η m.range
end Readable.Menu.Said
