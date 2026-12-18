-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The prover has second entries and numbers of blocks. -/
import Prover.Floats
import Dyadic.Squares
import Dyadic.Leads
import Direct.HonestRunStage
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct.Dy
open List Bfloat Function
variable [Setting] [Bfloat] {θ θ' : Tabs F} {η : Place} {y : Ruled.V}
theorem Bfloat.Site.V.Good.congr {x : Site.V} (G : x.Good) (t : Tame θ) (t' : Tame θ') (e : ∀ i ∈ x.id :: x.reads, θ' i = θ i)
    (r : InRange η) :
    (x.Gridded θ η → x.Gridded θ' η) ∧ (x.At θ true η → x.At θ' true η) := by
  have same a (m : a ∈ x.sums) (g : a.Good) : a.val θ' η = a.val θ η := g.val_reads fun i u => e i (.tail _ (mem_flatMap.2 ⟨a, m,
      u⟩))
  have S : x.S.rat θ' η = x.S.rat θ η := congrArg _ (same _ (.head _) G.S.1)
  have b : x.bits θ' η = x.bits θ η := by unfold Site.V.bits; rw [at_congr (fun _ _ => rfl) (e _ mem_cons_self)]
  refine ⟨fun g => by rwa [Site.V.Gridded, S], fun ⟨u, v, w⟩ => ⟨psi_congr G t t' e r ▸ u, fun a m => ?_, S ▸ b ▸ w⟩⟩
  rw [same a (.tail _ (Option.mem_toList.2 m)) (G.mask a m), ← v a m]
  exact G.masked.1.val_reads fun i u => G.masked.2.1 i u ▸ e _ mem_cons_self
/-- A table without further rules is filled, and keeps its entry constraints. -/
def Ruled.V.Full (y : Ruled.V) (θ : Tabs F) : Prop := (∃ P, θ y.id = y.toGrid.fill P) ∧ ∀ η, InRange η → y.At θ true η
theorem Ruled.V.Full.congr (h : y.Full θ) (n : y.rules = []) (e : θ' y.id = θ y.id) : y.Full θ' := ⟨e ▸ h.1, fun η r =>
  have k := at_congr (η := η) (fun _ _ => rfl) e; ⟨k ▸ (h.2 η r).1, k ▸ (h.2 η r).2, by simp [n]⟩⟩
theorem Ruled.V.Full.neat (h : y.Full θ) (G : y.Good) (card : y.toGrid.card.size = cardCount) (t : Tame θ) :
    y.toGrid.table.Neat (tabsP θ) ∧ ∀ l, Bit (θ y.id l) := by
  obtain ⟨⟨P, e⟩, u⟩ := h
  let g : Readable.Grid.V := { y.toGrid.toP with table.coded := [], table.aside := false }
  have G' : g.Good := { G.grid with plain := ⟨G.grid.plain.1, G.grid.plain.2, rfl, rfl⟩ }
  have zero l (n : ¬∃ η, InRange η ∧ ∃ k < y.toGrid.table.width, l = y.toGrid.spot η k) : θ y.id l = 0 :=
    e ▸ dif_neg fun ⟨_, η, r, k, a, b, _⟩ => n ⟨η, r, k, a, b⟩
  have bit l : Bit (θ y.id l) := by_contra fun n => n (.inl (zero l fun ⟨_, _, _, _, b⟩ => n (t _ _ (b ▸ rfl))))
  have f : tabsP θ g.table.id = g.fill fun η k c => c = tabsP θ y.id (g.spot η k) := funext fun l => by
    unfold Readable.Grid.V.fill; split
    · obtain ⟨_, _, _, _, a, b⟩ := ‹∃ _, _›.choose_spec; exact (b.trans (a ▸ rfl)).symm
    · rename_i n; exact (congrArg _ (zero l fun ⟨η, r, k, a, b⟩ => n ⟨_, η, r, k, a, b, rfl⟩)).trans (map_zero _)
  exact ⟨⟨fill_clipped G'.fair card f, fun j1 a j2 b i x c lt => (kept_iff G'.fair).2 ⟨Direct.fill_padded G'.fair f, fun η r =>
    ⟨fun _ _ => (bit _).toP, fun q m => (map_ruleAt ..).symm.trans ((u η r).2 q m)⟩⟩ j1 a j2 b i x c (card ▸ lt), (bit · |>.toP)⟩, bit⟩
variable {first lo n n' : ℕ} {all : List Site.V} {s : Sites.V} {r : Relation.V}
/-- Behind n, θ' has the second entries of the copies. -/
structure Seconded (n : ℕ) (s : Sites.V) (r : Relation.V) (θ θ' : Tabs F) : Prop where
  (tame : Tame θ') (old : ∀ i < n, θ' i = θ i) (full : ∀ z ∈ r.tables, z.Full θ')
  sites : ∀ x ∈ s.all, x.id ∈ ids r.tables → ∀ η, InRange η → x.Gridded θ' η ∧ x.At θ' true η
  exact : ∀ a ∈ s.copies.flatMap (·.exact), ∀ η, InRange η → a.val θ' η = 0
theorem Seconded.more (h : Seconded n s r θ θ') (B : Between all s r n') {far σ c z more s' r'}
    (C : Copied first all y far σ c z more)
    (le : first ≤ n ∧ n ≤ n' ∧ n' ≤ z.id) (low : ∀ x ∈ all, ∀ i ∈ x.id :: x.reads, i < n) (own : y.id < n ∧ c.id < n)
    (e : s'.all = more ++ s.all ∧ s'.copies = s.copies ++ [c] ∧ r'.tables = r.tables ++ [z]) (t : Tame θ) (g : Grids first all θ)
    (is : ∀ η, Led c.toGrid far σ η → ∀ k < y.toGrid.table.width, c.toGrid.at θ η k = y.toGrid.at θ η k)
    (met : ∀ x ∈ all, ∀ η, InRange η → x.At θ true η) : ∃ θ'', Seconded n s' r' θ θ'' := by
  obtain ⟨P, t', k⟩ := C.honest θ' h.tame (fun u a b => g u a fun i lt => (b i lt).trans (h.old i (by omega)))
    (fun η l j lt => by rw [at_congr (fun _ _ => rfl) (h.old _ own.2), at_congr (fun _ _ => rfl) (h.old _ own.1), is η l j lt])
    fun x m _ η r => ((B.sites x (B.all m)).1.congr t h.tame (fun i u => h.old i (low x m i u)) r).2 (met x m η r)
  have off i (lt : i < n') := update_of_ne (show i ≠ z.id by omega) (z.toGrid.fill P) θ'
  refine ⟨_, t', fun i lt => (off i (by omega)).trans (h.old i lt), e.2.2 ▸ forall_mem_append.2 ⟨fun u m =>
    (h.full u m).congr (B.tables u m).2.2.2.2.1 (off _ (B.numbered.2 u m)), forall_mem_singleton.2 ⟨⟨P, update_self ..⟩,
        (k · · |>.1)⟩⟩,
    e.1 ▸ forall_mem_append.2 ⟨fun x m _ η r => (k η r).2.1 x m, fun x m u η r => ?_⟩, fun a m η r => ?_⟩
  · obtain ⟨G, -, lt⟩ := B.sites x m; have c := G.congr h.tame t' (fun i u => off i (lt i u)) r
    rw [e.2.2, ids, map_append, mem_append] at u
    exact (h.sites x m (u.resolve_right fun u => by have := lt _ (.head _); simp at u; omega) η r).imp c.1 c.2
  · rw [e.2.1, flatMap_append, mem_append] at m
    refine m.elim (fun m => ?_) fun m => (k η r).2.2 a (by simpa using m)
    obtain ⟨d, u, v⟩ := mem_flatMap.1 m
    exact ((B.copies d u a v).1.val_reads fun i j => off i ((B.copies d u a v).2 i j)).trans (h.exact a m η r)
/-- **The further tables of a stage exist.** -/
theorem Seconded.extends {named x z numbers m} {τ : Tabs Direct.F} (h : Seconded n s r (up named τ) θ') (B : Between all s r m)
    (C : Completed x s r m n' z numbers)
    (card : Model.card.size = cardCount) (le : first ≤ n ∧ n ≤ m) (new : ∀ t ∈ r.tables, n ≤ t.id) (low : ∀ w ∈ weightsOf named,
        w.1 < n)
    (sites : ∀ u ∈ x.sites, u ∈ all ∧ ∀ i ∈ u.id :: u.reads, i < n) (exact : ∀ a ∈ x.exact, a.Good ∧ ∀ i ∈ Tensor.reads.V a,
        i < n)
    (reads : ∀ a ∈ z.exact, ∀ i ∈ Tensor.reads.V a, i < n ∨ i ∈ ids (r.tables ++ numbers)) (g : Grids first all (up named τ))
        (met : x.Met (up named τ) true)
    {more : List Ruled.V} (p : more.Perm (r.tables ++ numbers)) : ∃ T, Extends (more.map (·.toGrid.table)) z.exact named τ T := by
  obtain ⟨Θ, t, same, fill, zero⟩ := C.honest θ' h.tame (forall_mem_append.2 ⟨fun a u η r =>
    ((exact a u).1.val_reads fun i v => h.old i ((exact a u).2 i v)).trans (met.exact a u η r), h.exact⟩)
        (forall_mem_append.2 ⟨fun u v => by
      obtain ⟨y, a, b⟩ := mem_flatMap.1 v; exact h.sites u (mem_on.1 b).1 ((mem_on.1 b).2 ▸ mem_map_of_mem a), fun u v η r =>
    ⟨g _ h.tame (fun i lt => h.old i (by omega)) u (sites u v).1 η r, ((B.sites u (B.all (sites u v).1)).1.congr tame_up h.tame
      (fun i j => h.old i ((sites u v).2 i j)) r).2 (met.sites u v η r)⟩⟩)
  have off i (lt : i < m) : Θ i = θ' i := same i fun u =>
      by obtain ⟨y, a, rfl⟩ := mem_map.1 u; exact lt.not_ge (C.tables y a).2.2.1
  have full y (u : y ∈ more) : n ≤ y.id ∧ y.toGrid.table.Neat (tabsP Θ) ∧ ∀ l, Bit (Θ y.id l) := by
    obtain u | u := mem_append.1 (p.subset u)
    · obtain ⟨G, -, -, c, e, -⟩ := B.tables y u
      exact ⟨new y u, ((h.full y u).congr e (off _ (B.numbered.2 y u))).neat G (c ▸ card) t⟩
    · obtain ⟨⟨G, -, -, c, e, -⟩, none, k, -⟩ := C.tables y u
      exact ⟨le.2.trans k, Ruled.V.Full.neat ⟨fill y u, fun η _ => ⟨fun _ _ =>
          by rw [at_spot G.grid]; exact t _ _ rfl, by simp [none], by simp [e]⟩⟩ G (c ▸ card) t⟩
  let T i := if i ∈ ids more then tabsP Θ i else τ i
  refine ⟨T, fun _ _ i _ u => if_neg (by rwa [map_map] at u), forall_mem_map.2 fun y u => ?_, fun a u η r =>
    ((C.good a u).val_reads fun i v => ?_).trans (zero a u η r)⟩
  · have : T y.toGrid.table.id = tabsP Θ y.toGrid.table.id := if_pos (mem_map_of_mem u)
    simpa only [Table.V.Neat, Table.V.Clean, Table.V.Columns, entry_congr (t := y.toGrid.table.slab) this, this] using
        (full y u).2.1
  by_cases k : i ∈ ids more
  · obtain ⟨y, b, rfl⟩ := mem_map.1 k
    exact (up_congr (if_pos k)).trans (up_down (fun w j => ((low w j).trans_le (full y b).1).ne) (full y b).2.2)
  · have lt := (reads a u i v).resolve_right fun j => k ((p.map _).symm.subset j)
    exact (up_congr (if_neg k)).trans ((off i (by omega)).trans (h.old i lt)).symm
end Readable.Direct.Dy
