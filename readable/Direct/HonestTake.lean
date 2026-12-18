-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Masks are taken from a pool. -/
import Direct.HonestMasks
import Direct.HonestCommit
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL Finset
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger} {shape : List ℕ}
local notation "c" => cardCount
theorem inBox_of_in : ∀ {l shape : List ℕ}, 0 ∉ shape → In l (tops shape) → InBox l shape
  | _, [], _, .nil => .nil
  | _, n :: _, a, .cons b d => .cons (by have : 0 ≠ n := List.ne_of_not_mem_cons a; dsimp only at b; omega) (inBox_of_in (List.not_mem_of_not_mem_cons a) d)
/-- Only pools and new sheets differ. -/
def Pooled (o o' : Oracles.V) : Prop := Quiet o o' ∧ o'.promised = o.promised ∧ o'.valued = o.valued ∧ o'.stack = o.stack ∧
  ∀ i < o.sheets.size, o'.sheets[i]? = o.sheets[i]?
/-- What masks returns. -/
def Masked (shape : List ℕ) (o : Oracles.V) (s : State) (L : Ledger) (x : SecretV) (o' : Oracles.V) (s' : State) (L' : Ledger) : Prop :=
  Pooled o o' ∧ Gentle o s L o' s' L' ∧ x.Picks ∧ x.shape = shape ∧ 0 ∉ shape ∧ ∃ first, let cells l := maskCell false x.key (first + digits.V (l.zip shape))
    Taken o' s' L' x cells ∧ (∀ l, o.Unused s (cells l) ∧ ¬L.barred (cells l)) ∧ ∃ p ∈ o'.pools, p.masks.key = x.key ∧ p.used = first + shape.prod ∧
      ∀ y l, x.entry y l = y [first + digits.V (l.zip shape)]
theorem serves_take {p : Pool.V} {f : Oracles.V → Oracles.V} {pool spare old} (some : 0 ∉ shape) (fits : p.used + shape.prod ≤ p.masks.shape.prod) (e : f o = { o with pool, spare })
    (was : o.pools.Perm (p :: old)) (now : (f o).pools.Perm ({ p with used := p.used + shape.prod } :: old)) : Serves A (do
      StateT.lift (V.fixed p.masks); StateT.modifyGet fun s => (PUnit.unit, f s); pure (Secret.part.V p.masks p.used shape)) o s L 0 0 (Masked shape o s L) :=
  serves_of fun h => by
    let _ := A.judge; obtain ⟨D, μ, u⟩ := h.shape
    hp_sure wp_fixed u.state.1; rintro _ s' ⟨g, fixed⟩; hp_step; rw [e] at now ⊢
    have m := was.symm.subset (.head _); have apart := (was.map _).nodup_iff.1 h.pools.1
    obtain ⟨⟨y, a, q, b, d⟩, short, small, all, own, free⟩ := h.pools.2 p m
    obtain ⟨-, -, entry, even, -, n, -, one, -⟩ := (u.sheets.1 y (Array.mem_of_getElem? a)).dealt q b; rw [d] at entry even one
    have w := went_gains h g; obtain ⟨inv, back, -⟩ := overAll_digits shape
    have sub r (j : r ∈ Oracles.V.pools { o with pool, spare }) : ∃ q ∈ o.pools, r.masks = q.masks ∧ r.sheet = q.sheet ∧ q.used ≤ r.used :=
      (List.mem_cons.1 (now.subset j)).elim (· ▸ ⟨p, m, rfl, rfl, Nat.le_add_right ..⟩) fun j => ⟨r, was.symm.subset (.tail _ j), rfl, rfl, le_rfl⟩
    have sh : (Secret.part.V p.masks p.used shape).shape = shape := by simp [Secret.part.V, Secret.view.V, one]
    have lt {l} (j : In l (tops (Secret.part.V p.masks p.used shape).shape)) := digitsV_lt (inBox_of_in some (sh ▸ j))
    refine ⟨w.trans (went_pools w.sure ((now.map _).nodup_iff.2 apart) fun r j => .inl (sub r j)), ⟨.refl, rfl, rfl, rfl, fun _ _ => rfl⟩,
      ⟨fun z j => (sure_gains h g).2.2.2 z (j.imp_right fun ⟨k, i, e, j⟩ => ⟨k, i, e, j.imp_right (.imp_left fun ⟨r, j, a, b⟩ => let ⟨q, j, d, _, e⟩ := sub r j; ⟨q, j, d ▸ a, e.trans b⟩)⟩),
        g.pending ▸ fun _ => id, rfl⟩, (picks_id entry).part .., sh, some, p.used, ⟨⟨⟨fun l j l' j' e => ?_, fun l j => ⟨(free _ (Nat.le_add_right ..)).1, ?_, _, _, rfl⟩⟩, fun t l j => ?_⟩,
      all, even, fixed, fun l j => ⟨?_, _, rfl⟩, fun z j e => ?_⟩, fun l => ⟨⟨_, _, rfl, .inr (.inl ⟨p, m, rfl, Nat.le_add_right ..⟩)⟩, (free _ (Nat.le_add_right ..)).1⟩,
      _, now.symm.subset (.head _), rfl, rfl, by simp [Secret.part.V, Secret.view.V, one, entry]⟩
    · rw [← back l (inBox_of_in some (sh ▸ j)), Nat.add_left_cancel (maskCell_inj e).2.2, back l' (inBox_of_in some (sh ▸ j'))]
    · have := lt j; exact ⟨show 2 * p.masks.key + 2 < _ by omega, show _ + _ < _ by omega⟩
    · have := lt j; refine .trans ?_ (own _ (by omega) t); simp [Mind.of, SecretV.at, Secret.part.V, Secret.view.V, one, entry, Mind.meanings]
    · rintro ⟨_, _, e, z⟩; obtain ⟨-, rfl, rfl⟩ := maskCell_inj e
      obtain z | ⟨r, z, k, le⟩ | z := z; · exact fixed.1.not_ge z
      swap; · exact (free _ (Nat.le_add_right ..)).2 z
      obtain rfl | z := List.mem_cons.1 (now.subset z); · have := lt j; dsimp only at le; omega
      exact (List.nodup_cons.1 apart).1 (List.mem_map.2 ⟨r, z, k.symm⟩)
    · obtain ⟨i, j⟩ := Array.getElem?_of_mem j
      have k : z.all.key ∈ y.dealt.map (·.2.key) := List.mem_map.2 ⟨q, b, d ▸ e.symm⟩
      cases key_apart u a j (.tail _ k) (.head _); cases a.symm.trans j; exact (List.nodup_cons.1 (keys_nodup u a)).1 k
theorem settled_fresh {k} (h : o.Sure s L) (new : 2 * s.count ≤ k) : settled k o = o := by
  obtain ⟨D, μ, h⟩ := h.shape
  have none {α} {l : List α} {f : α → ℕ} (a : ∀ x ∈ l, f x < 2 * s.count) : l.partition (f · = k) = ([], l) := by
    simp only [List.partition_eq_filter_filter, Prod.mk.injEq, List.filter_eq_nil_iff, List.filter_eq_self]
    exact ⟨fun x m => by have := a x m; simp; omega, fun x m => by have := a x m; simp; omega⟩
  rw [settled, none h.named.1, List.map_congr_left (g := id) fun z m => by rw [settledStack, none (h.named.2 z (by simpa using m))]; simp]; simp
/-- If need be, a sheet of masks is committed first. -/
theorem hp_pooled {β b n Q} [Decidable b] {rest : StateT Oracles.V V β} (h : o.Sure s L)
    (last : ∀ o' s' L', Went o s L o' s' L' 0 0 → Pooled o o' → Gentle o s L o' s' L' → hp A rest (o', s') L' Q) : hp A (if b then
      newSheet.V "masks" 1 0 >>= fun x => Sheet.addPool.V x n >>= fun _ => Sheet.commit.V x >>= fun _ => rest else rest) (o, s) L Q := by
  let _ := A.judge
  refine hp_ite (fun _ => hp_bind (serves_newSheet.use h ?_)) fun _ => last o s L (.refl h) ⟨.refl, rfl, rfl, rfl, fun _ _ => rfl⟩ .refl
  rintro x _ s₁ _ w₁ ⟨rfl, g₁, number, y, rfl, -, -, -, -, -, new, dealt⟩; hp_step
  refine serves_addPool'.use w₁.sure ?_; rintro _ _ s₂ _ w₂ ⟨g₂, f, z, new', all, rfl⟩
  refine hp_bind (serves_commit.use w₂.sure fun _ _ _ _ w₃ k => ?_)
  have at' : ((o.sheets.push y).modify x.number f)[x.number]! = f y := by simp [number, Array.getElem_modify]
  have := settled_fresh h new; have st := k.settled; rw [key, at', (all y).1] at st
  refine last _ _ _ (w₁.trans (w₂.trans w₃)) ⟨k.quiet, st.1.trans (congrArg (·.promised) this), st.2.1.trans (congrArg (·.valued) this), st.2.2.trans (congrArg (·.stack) this),
    fun i m => (k.sheets i (number ▸ m.ne)).trans (by simp [number, Array.getElem?_modify, Array.getElem?_push, m.ne, m.ne'])⟩
    ⟨light_trans (g₁.trans g₂).light k.light, fun j m => k.pending j ((g₁.trans g₂).pending m) ?_, k.operand.trans (g₁.trans g₂).operand⟩
  obtain ⟨D, μ, u⟩ := h.shape; have := (u.pending j m).2; have := w₁.after.count
  rw [at', SheetState.V.keys, ← Function.comp_def SecretV.key, ← List.map_map, (all y).2, (all y).1, dealt]; simp; omega
theorem serves_masks : Serves A (masks.V shape) o s L 0 0 (Masked shape o s L) := serves_of fun h => by
  let _ := A.judge; unfold masks.V; hp_step; rename_i some; replace some := of_decide_eq_true some
  refine hp_elim (fun _ => hp_elim (fun _ => ?_) fun x m => ?_) fun _ _ => ?_
  rotate_left
  · obtain ⟨m, fits⟩ := Option.filter_eq_some_iff.1 m
    exact (serves_take (old := o.pool.toList) some (of_decide_eq_true fits) rfl (by rw [Oracles.V.pools, m]; exact List.perm_append_comm)
      List.perm_append_comm).use h fun _ _ _ _ => .intro
  all_goals
    hp_step
    refine hp_pooled h ?_
    intro o' s' L' w same g; hp_step
    refine hp_elim (fun _ => hp_lift (hp_wp wp_fail)) fun x m => ?_
    obtain ⟨m, fits⟩ := Option.filter_eq_some_iff.1 m
    refine (serves_take (old := o'.spare.toList) some (of_decide_eq_true fits) rfl (by rw [Oracles.V.pools, m]; exact .rfl) .rfl).use w.sure ?_
    rintro x _ _ _ w' ⟨⟨a1, a2, a3, a4, a5⟩, g', b1, b2, b3, first, b4, b5, b6⟩
    refine ⟨w.trans w', ⟨same.1.trans a1, a2.trans same.2.1, a3.trans same.2.2.1, a4.trans same.2.2.2.1, fun i m => .trans (a5 i ?_) (same.2.2.2.2 i m)⟩,
      g.trans g', b1, b2, b3, first, b4, fun l => have n := mt (w.after.le.barred _) (b5 l).2; ⟨(g.light _ (.inr (b5 l).1)).resolve_left n, n⟩, b6⟩
    exact (Array.getElem?_eq_some_iff.1 ((same.2.2.2.2 i m).trans (Array.getElem?_eq_getElem m))).1
end Readable.Direct
