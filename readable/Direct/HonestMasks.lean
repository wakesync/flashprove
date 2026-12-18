-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Shared arrays and pools of masks, for the honest prover. -/
import Direct.HonestRoom
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL Finset
variable [Setting] {A : Aim} {o : Oracles.V} {s : State} {L : Ledger} {sheet : Sheet} {n : ℕ}
local notation "c" => cardCount
theorem serves_shared {masks : Bool} (settled : ¬masks → ∀ i < n, L.Settled (L.mind.next · [i])) :
    Serves A (Sheet.addShared.V sheet n masks) o s L 0 0 fun x o' s' L' => (∃ f, o' = { o with sheets := o.sheets.modify sheet.number f } ∧
      ∀ y, (f y).all = y.all ∧ (f y).dealt.map (·.2) = y.dealt.map (·.2) ++ [x]) ∧ sheet.number < o.sheets.size ∧ Gentle o s L o' s' L' ∧
      x.entry = id ∧ Even x.key ∧ x.shape = [n] ∧ (2 * s.count ≤ x.key ∧ x.key < 2 ^ 41 ∧ n < 2 ^ 40) ∧ x.key ∈ s'.pending ∧ (∀ l, L'.mind.written x.key l) ∧
      ∀ i < n, ∀ h, L'.mind.secret x.key h [i] = if masks then h.tape (maskCell false x.key i) else L.mind.next h [i] := serves_of fun h => by
  let _ := A.judge; unfold Sheet.addShared.V; hp_step; rename_i small; refine Exact.hp exact_share h ?_
  rintro ⟨_, x⟩ _ s' ⟨entry, even, shape, new, named, pending, dvd, y, m, first, ⟨le, short⟩, rfl, no, rfl⟩ step; hp_step
  obtain ⟨D, μ, f⟩ := h.shape; have u := (f.sheets.1 y (Array.mem_of_getElem? m)).all; have a := (h.sheets _ y m).2
  obtain ⟨k, rfl⟩ := dvd; dsimp only at *; rw [Nat.mul_div_cancel_left _ f.state.2.1] at *
  set z := area y.all first [k]
  have e : z.shape = [c, k] := by simp [z, Secret.part.V, Secret.view.V, u.2.1]
  obtain ⟨ι, at', reads⟩ := (area_part (first := first) (shape := [k]) u.1 u.2.1).reads
  let v : Hid → Values := if masks then fun h l => Mind.random false x.key 0 h l[0]! else L.mind.next
  let m₁ := L.mind.fill z fun h l => v h [k * l[0]! + l[1]!]
  rw [show L.think (Mind.share z x masks) = (L.think fun _ => m₁).think (·.write (fun h l => if InBox l x.shape then v h l else 0) x.key ⊤) by
    simp only [Ledger.think, Mind.share, e]; rfl]
  have ne : x.key ≠ y.all.key := by omega
  have blank l : ¬m₁.written x.key l := fun w => (Mind.written_write.1 w).elim (fun w => (h.written _ l w).2.not_ge new) (ne ·.1)
  have g := (grown_write (grown_refl h)).trans (grown_write (v := fun h l => if InBox l x.shape then v h l else 0) (key := x.key) (places := ⊤)
    (L := L.think fun _ => m₁) { grown_write (grown_refl h) with le := le_rfl, wrote _ _ w := ⟨w, fun _ => rfl⟩, old _ _ := rfl })
  have own l h : (m₁.write (fun h l => if InBox l x.shape then v h l else 0) x.key ⊤).secret x.key h l = if InBox l x.shape then v h l else 0 :=
    (Mind.secret_write h).trans (if_pos ⟨rfl, trivial, blank l⟩)
  have all l : Mind.written _ x.key l := (Mind.written_write (m := m₁) (v := fun h l => if InBox l x.shape then v h l else 0) (places := ⊤)).2 (.inr ⟨rfl, trivial⟩)
  have back k (a : k < 2 * s.count) (b : s'.Fixed k) : s.Fixed k := ⟨a, fun u => b.2 (pending ▸ .tail _ u)⟩
  have free i (b : InBox i z.shape) := blank_past h m no le (ι i).1 _ (at' i b).1.2.1 (at' i b).1.2.2.1
  have wr l : Mind.written (m₁.write (fun h l => if InBox l x.shape then v h l else 0) x.key ⊤) y.all.key l ↔ L.mind.written y.all.key l ∨ ∃ i, z.reads i l := by
    exact Mind.written_write.trans ((or_iff_left (ne.symm ·.1)).trans (Mind.written_write.trans (or_congr_right (and_iff_right rfl))))
  obtain ⟨b1, b2, b3, b4⟩ := sure_modify (s' := s') (f := fun y => { y with size := first + [k].prod, dealt := y.dealt ++ [(z, x)] })
    (o' := { o with sheets := o.sheets.modify _ _ }) h g m rfl ⟨fun _ => id, h.pools.1, rfl, rfl, fun _ _ => rfl⟩ ⟨fun _ => id, fun z u => ⟨z, u, rfl⟩⟩
    (fun _ => .inl) (fun t D μ p => by
      obtain ⟨f, r⟩ := h.fine _ _ _ (g.allows p); have m' := Array.mem_of_getElem? m; have r := ready_on f r back
      refine ⟨(step _ f).2.1, ready_modify r m (r.answered.1 y m' :) (List.forall_mem_append.2 ⟨r.dealt y m', List.forall_mem_singleton.2 ?_⟩), (step _ f).1⟩
      funext l; rw [p.secret _ l (all l), show z.shape[1]! = k by rw [e]; rfl]; refine (own l t).trans (if_ctx_congr (shape ▸ .rfl) ?_ fun _ => rfl)
      rintro (_ | @⟨i, _, _, _, lt, _ | _⟩)
      have pos : 0 < k := Nat.pos_of_mul_pos_left (i.zero_le.trans_lt lt)
      have b : InBox [i / k, i % k] z.shape := e ▸ .cons (Nat.div_lt_of_lt_mul (mul_comm c k ▸ lt)) (.cons (Nat.mod_lt _ pos) .nil)
      have w : ∃ j, z.reads j _ := ⟨_, (reads _ _).2 ⟨b, rfl⟩⟩
      refine .symm (((at' _ b).1.2.2.2 _).trans ((pow_one _).trans ((p.secret _ _ ((wr _).2 (.inr w))).trans ((Mind.secret_write t).trans ((if_neg (ne.symm ·.1)).trans
        ((Mind.secret_write t).trans ((if_pos ⟨rfl, w, free _ b⟩).trans ?_)))))))
      rw [(at' _ b).2]; simp [Nat.div_add_mod]) rfl
    (fun j a b => have b : j ≠ x.key := by rintro rfl; exact b.elim new.not_gt (· (by simp [SheetState.V.keys]))
      ⟨funext₂ fun t l => (Mind.secret_write t).trans ((if_neg (b ·.1)).trans ((Mind.secret_write t).trans (if_neg (a ·.1)))),
        funext fun l => propext (Mind.written_write.trans ((or_iff_left (b ·.1)).trans (Mind.written_write.trans (or_iff_left (a ·.1)))))⟩)
    ⟨(h.sheets _ y m).1, ⟨a.key, fun t t' same cells => funext fun l => by
        replace same := g.le.same _ _ same
        refine (Mind.secret_write t).trans (.trans ?_ (Mind.secret_write t').symm); rw [if_neg (ne.symm ·.1), if_neg (ne.symm ·.1)]
        refine (Mind.secret_write t).trans (.trans ?_ (Mind.secret_write t').symm); split <;> rename_i b
        · obtain ⟨-, ⟨j, w⟩, -⟩ := b; obtain ⟨b, rfl⟩ := (reads _ _).1 w; rw [(at' _ b).2]; rw [e] at b
          obtain _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩ := b
          cases masks; exacts [settled nofun _ (by simp; nlinarith) t t' same, cells _ _ _ (by simp [SheetState.V.keys])]
        · exact congrFun (a.settled t t' same fun b k i w => cells b k i (List.cons_subset_cons _ (List.map_subset _ (List.subset_append_left ..)) w)) l,
      fun _ => ⟨(a.pending no).1, fun l w => ((wr l).1 w).elim (fun w => by
        obtain _ | ⟨b1, _ | ⟨b2, b3⟩⟩ := (a.pending no).2 l w; exact .cons b1 (.cons (by dsimp only; omega) b3)) fun ⟨j, w⟩ =>
        let ⟨b, e⟩ := (reads _ _).1 w; e ▸ .cons (at' j b).1.1 (.cons (at' j b).1.2.2.1 .nil)⟩, fun w => absurd (back _ u.2.2.2 w) no⟩, rfl, by dsimp only; omega⟩
    (fun _ _ _ => List.subset_append_left ..) (fun k a _ => back k a)
    (fun _ w => (Mind.get_write (by rintro rfl; simp at w) (by rintro rfl; simp at w)).trans (Mind.get_write (by rintro rfl; simp at w) (by rintro rfl; simp at w))) rfl
  refine ⟨⟨b1, b2, b4 rfl fun _ card i lt w => ((wr _).1 w).resolve_right fun ⟨j, w⟩ => ?_, fun _ _ _ p _ r => ((step _ (h.fine _ _ _ (g.allows p)).1).2.2 r).2⟩,
    ⟨_, rfl, fun _ => ⟨rfl, by simp⟩⟩, (Array.getElem?_eq_some_iff.1 m).1, ⟨b3, pending ▸ List.subset_cons_self ..,
      (Mind.get_write (by decide) (by decide)).trans (Mind.get_write (by decide) (by decide))⟩, entry, even, shape, ⟨new, short, of_decide_eq_true small⟩,
    pending ▸ .head _, all, fun i lt t => (own _ t).trans ((if_pos (shape ▸ .cons lt .nil)).trans ?_)⟩
  · obtain ⟨b, e⟩ := (reads _ _).1 w; have := (at' j b).1.2.1; cases e; omega
  · cases masks <;> simp [v, Mind.random]
/-- It takes the register next. -/
theorem serves_addShared (settled : ∀ i < n, L.Settled (L.mind.next · [i])) : Serves A (Sheet.addShared.V sheet n false) o s L 0 0 fun x o' s' L' =>
    o' = { o with sheets := o'.sheets } ∧ Gentle o s L o' s' L' ∧ x.entry = id ∧ Even x.key ∧ x.shape = [n] ∧ L'.Has x L.mind.next :=
  serves_of fun h => (serves_shared fun _ => settled).use h fun x _ _ _ w ⟨⟨_, e, _⟩, _, a, entry, b, shape, _, _, all, own⟩ => ⟨w, e ▸ rfl, a, entry, b, shape, by
    rintro t _ _ p _ (m : InBox _ _); rw [shape] at m; obtain _ | ⟨lt, _ | _⟩ := m
    rw [SecretV.at, entry, id, pow_one, p.secret _ _ (all _), own _ lt]; rfl⟩
/-- Other pools. -/
theorem went_pools {pool spare} (h : o.Sure s L) : let o' := { o with pool, spare }
    (o'.pools.map (·.masks.key)).Nodup → (∀ p ∈ o'.pools, (∃ q ∈ o.pools, p.masks = q.masks ∧ p.sheet = q.sheet ∧ q.used ≤ p.used) ∨
      (∃ y ∈ o.sheets[p.sheet.number]?, p.masks ∈ y.dealt.map (·.2)) ∧ p.masks.key < 2 ^ 41 ∧ p.masks.shape.prod < 2 ^ 64 ∧ (∀ l, L.mind.written p.masks.key l) ∧
      (∀ i < p.masks.shape.prod, ∀ h, L.mind.secret p.masks.key h [i] = h.tape (maskCell false p.masks.key i)) ∧ p.masks.key ∈ s.pending) →
    Went o s L o' s L 0 0 := fun apart each => by
  have k (p : Pool.V) m : (∃ y ∈ o.sheets[p.sheet.number]?, ∃ q ∈ y.dealt, q.2 = p.masks) ∧ p.masks.key < 2 ^ 41 ∧ p.masks.shape.prod < 2 ^ 64 ∧
      (∀ l, L.mind.written p.masks.key l) ∧ (∀ i < p.masks.shape.prod, ∀ h, L.mind.secret p.masks.key h [i] = h.tape (maskCell false p.masks.key i)) ∧
      ∀ i, p.used ≤ i → ¬L.barred (maskCell false p.masks.key i) ∧ ¬o.Lasts p.masks.key i := (each p m).elim
    (fun ⟨q, u, a, b, d⟩ => by rw [a, b]; exact (h.pools.2 q u).imp_right (.imp_right (.imp_right (.imp_right (.imp_right fun w i e => w i (d.trans e))))))
    fun ⟨⟨y, a, b⟩, d, e, f, g, j⟩ => ⟨⟨y, a, List.mem_map.1 b⟩, d, e, f, g, fun i (_ : p.used ≤ i) =>
      ⟨fun w => (h.barred false _ i w).2.2 j, fun ⟨k, u, w, _⟩ => (h.lasting k u).2.1.2 (w ▸ j)⟩⟩
  refine ⟨{ h with fine _ _ _ p := (h.fine _ _ _ p).imp (fun f => { f with pools q m := ?_ }) ({ · with }), pools := ⟨apart, k⟩ },
    { (after_refl (o := o) (s := s) (L := L)).1 with allows _ _ _ p := ⟨p, later_of .refl⟩ }, (after_refl (o := o)).2.1, fun _ _ _ _ _ _ => (and_congr .rfl owes_of).2⟩
  obtain ⟨y, a, r, b, e⟩ := (k q m).1; obtain ⟨-, -, d, g, -, _, -, j, -⟩ := (f.sheets.1 y (Array.mem_of_getElem? a)).dealt r b
  exact e ▸ ⟨picks_id d, g, by rw [j]; rfl⟩
theorem pool_named (h : o.Sure s L) {p} (m : p ∈ o.pools) : p.masks.key < 2 * s.count := let ⟨_, _, _, a, _⟩ := h.pools.2 p m; (h.written _ [] (a _)).2
/-- A new pool, or spare. -/
theorem serves_pool {put : Pool.V → Oracles.V → Option Pool.V × Option Pool.V} (old : Option Pool.V) (sub : old.toList ⊆ o.pools)
    (perm : ∀ p sheets, ((put p { o with sheets }).1.toList ++ (put p { o with sheets }).2.toList).Perm (p :: old.toList)) :
    Serves A (Sheet.addShared.V sheet n true >>= fun x => StateT.modifyGet fun z => (PUnit.unit, { z with pool := (put ⟨sheet, x, 0⟩ z).1, spare := (put ⟨sheet, x, 0⟩ z).2 }))
      o s L 0 0 fun _ o' s' L' => Gentle o s L o' s' L' ∧ ∃ f x, 2 * s.count ≤ x.key ∧ (∀ y, (f y).all = y.all ∧ (f y).dealt.map (·.2) = y.dealt.map (·.2) ++ [x]) ∧
        let z := { o with sheets := o.sheets.modify sheet.number f }; o' = { z with pool := (put ⟨sheet, x, 0⟩ z).1, spare := (put ⟨sheet, x, 0⟩ z).2 } :=
  serves_of fun h => by
    let _ := A.judge; refine hp_bind ((serves_shared (absurd rfl)).use h ?_)
    rintro x _ s' L' w ⟨⟨f, rfl, dealt⟩, lt, g, -, -, shape, ⟨new, short, small⟩, pending, all, own⟩; hp_step
    refine ⟨w.trans (went_pools w.sure (((perm ..).map _).nodup_iff.2 ?_) fun p m => (List.mem_cons.1 ((perm ..).subset m)).symm.imp (⟨p, sub ·, rfl, rfl, le_rfl⟩) ?_),
      ⟨fun z m => m.elim (g.light z <| .inl ·) fun ⟨k, i, e, m⟩ => m.elim (g.light z <| .inr ⟨k, i, e, .inl ·⟩) fun m => .inr ⟨k, i, e, m.elim (fun ⟨p, m, a⟩ =>
        (List.mem_cons.1 ((perm ..).subset m)).imp (fun b => by subst b; exact a.1 ▸ new) (.inl ⟨p, sub ·, a⟩)) (.inr <| .inr ·)⟩, g.2, g.3⟩, f, x, new, dealt, rfl⟩
    · cases old; · simp
      have := pool_named h (sub (.head _)); simp; omega
    · rintro rfl
      exact ⟨⟨_, at_modify (Array.getElem?_eq_getElem lt), by simp [dealt]⟩, short, by simp [shape]; omega, all,
        by simpa [shape] using own, pending⟩
theorem serves_addPool' : Serves A (Sheet.addPool.V sheet n) o s L 0 0 fun _ o' s' L' => Gentle o s L o' s' L' ∧ ∃ f x, 2 * s.count ≤ x.key ∧
    (∀ y, (f y).all = y.all ∧ (f y).dealt.map (·.2) = y.dealt.map (·.2) ++ [x]) ∧ o' = { o with sheets := o.sheets.modify sheet.number f, pool := some ⟨sheet, x, 0⟩ } :=
  serves_pool (put := fun p z => (p, z.spare)) o.spare (List.subset_append_right ..) fun _ _ => .rfl
theorem serves_addPool : Serves A (Sheet.addPool.V sheet n) o s L 0 0 fun _ o' s' L' => o' = { o with sheets := o'.sheets, pool := o'.pool } ∧ Gentle o s L o' s' L' :=
  serves_of fun h => serves_addPool'.use h fun _ _ _ _ w ⟨g, _, _, _, _, e⟩ => ⟨w, e ▸ rfl, g⟩
theorem serves_addSpare : Serves A (Sheet.addSpare.V sheet n) o s L 0 0 fun _ o' s' L' => o' = { o with sheets := o'.sheets, spare := o'.spare } ∧ Gentle o s L o' s' L' :=
  serves_of fun h => (serves_pool (put := fun p z => (z.pool, p)) o.pool (List.subset_append_left ..) fun _ _ => List.perm_append_comm).use h
    fun _ _ _ _ w ⟨g, _, _, _, _, e⟩ => ⟨w, e ▸ rfl, g⟩
end Readable.Direct
