-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Masks that last over stages, for the honest prover. -/
import Chain.Lasting
import Direct.HonestBatchChecks
import Direct.HonestTake
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
namespace Readable.Chain
open KL hiding State volume
open Direct hiding key
open Model hiding key
open List
variable [Setting] [Unclassed] [M : Far] {A : Aim} {Q : Seating.V} {own : String → Own} {o : Oracles.V} {s : State} {L : Ledger} {x : Output.V} {n : ℕ}
abbrev cellsFrom (y : SecretV) (first : ℕ) (l : List ℕ) : Cell := maskCell false y.key (first + digits.V (l.zip y.shape))
variable (Q x n) in
/-- The output's masks lie from first on, as noted. -/
structure Noted (y : SecretV) (first : ℕ) : Prop where
  (shape : y.shape = sizes (Output.told.V Q x)) (some : 0 ∉ y.shape) (noted : NotedOutput Q x n y.key first)
  entry : ∀ z l, y.entry z l = z [first + digits.V (l.zip y.shape)]
theorem serves_sealed : Serves A (Output.seal.V Q x n) o s L 0 0 fun y o' s' L' => ∃ first, Noted Q x n y first ∧
    Taken o' s' L' y (cellsFrom y first) ∧ ∀ p ∈ o'.pools, p.masks.key = y.key → p.used = first + y.shape.prod := serves_of fun h => by
  let _ := A.judge; unfold Output.seal.V
  refine hp_bind (serves_masks.use h fun y o' s' L' went ⟨_, _, _, shape, pos, first, taken, _, p, m, key, used, entry⟩ => ?_)
  obtain ⟨_, _, f⟩ := went.sure.shape
  hp_sure wp_fixed f.state.1; rintro _ s'' ⟨gains, -⟩; hp_step
  have one q (u : q ∈ o'.pools) (e : q.masks.key = y.key) : q = p := inj_on_of_nodup_map went.sure.pools.1 u m (e.trans key.symm)
  have e : (o'.pool.toList ++ o'.spare.toList).find? (·.masks.key = y.key) = p := by
    cases u : (o'.pool.toList ++ o'.spare.toList).find? (·.masks.key = y.key); · simpa [key] using find?_eq_none.1 u p m
    rw [one _ (mem_of_find?_eq_some u) (of_decide_eq_true (find?_some u :))]
  obtain ⟨-, after, -, light⟩ := sure_gains went.sure gains
  refine hp_mono (hp_forM (fun l q M => q = (o', s'') ∧ M = L' ∧ ∀ i ∈ l, Setting.future [n, x.first + i, 0] =
    [y.key, first + volume Q.apart * i, volume Q.apart * x.slots.size, x.groups.length]) ⟨rfl, rfl, nofun⟩ ?_) ?_
  · rintro _ _ _ _ _ - ⟨rfl, rfl, k⟩
    exact hp_lift (hp_foretell fun u => ⟨rfl, rfl, forall_mem_append.2 ⟨k, by simpa [e, used, volume, sizes] using u⟩⟩)
  rintro _ _ _ ⟨rfl, rfl, k⟩; rw [← shape] at pos taken entry
  exact hp_pure ⟨went.trans (went_gains went.sure gains), first, ⟨shape, pos, fun i lt => k i (mem_range.2 lt), entry⟩,
    taken.light after light, fun q u e => by rw [one q u e, used, shape]⟩
/-- Other ranges last. -/
theorem went_lasting {l} (h : o.Sure s L) (pools : ∀ p ∈ o.pools, ∀ i, p.used ≤ i → ∀ k ∈ l, ¬k.has p.masks.key i)
    (each : ∀ k ∈ l, (∃ y ∈ o.sheets[k.sheet]?, ∃ q ∈ y.dealt, q.2.key = k.key) ∧ s.Fixed k.key ∧ (∀ l, L.mind.written k.key l) ∧
      ∀ i, k.has k.key i → ((maskCell false k.key i).ok ∧ ∀ j ∈ l, j.has k.key i → j = k) ∧
        (∀ h, L.mind.secret k.key h [i] = h.tape (maskCell false k.key i)) ∧ ¬L.barred (maskCell false k.key i)) :
    Went o s L { o with lasting := l } s L 0 0 :=
  ⟨{ h with fine _ _ _ p := (h.fine _ _ _ p).imp ({ · with }) ({ · with }), lasting := each
            pools := ⟨h.pools.1, fun p m => let ⟨a, b, c, d, e, f⟩ := h.pools.2 p m
              ⟨a, b, c, d, e, fun i u => ⟨(f i u).1, fun ⟨k, v, w⟩ => pools p m i u k v w⟩⟩⟩ },
    { (after_refl (o := o) (s := s) (L := L)).1 with allows _ _ _ p := ⟨p, later_of .refl⟩ }, (after_refl (o := o)).2.1,
    fun _ _ _ _ _ _ => (and_congr .rfl owes_of).2⟩
theorem exists_digits {ns : List ℕ} {i} (h : i < ns.prod) : ∃ l, InBox l ns ∧ digits.V (l.zip ns) = i := by
  induction ns generalizing i with
  | nil => exact ⟨[], .nil, by simp at h; exact h.symm⟩
  | cons n ns ih =>
    have pos : 0 < ns.prod := Nat.pos_of_mul_pos_left (i.zero_le.trans_lt h)
    obtain ⟨l, a, b⟩ := ih (Nat.mod_lt i pos)
    exact ⟨_, .cons (Nat.div_lt_of_lt_mul (by rwa [mul_comm])) a, by rw [digitsV_cons _ _ a, b]; exact Nat.div_add_mod ..⟩
variable (Q own) in
def Lasts (i : ℕ) (q : SecretV × Lasting) : Prop := (q.2.key = q.1.key ∧ q.2.size = q.1.shape.prod) ∧
  Noted Q ⟨"number", i, if i < turns then few else slot, [], []⟩ (own "number").number q.1 q.2.first
theorem serves_lasting : Serves A (lastingMasks.V Q own) o s L 0 0 fun l _ _ _ => l.length = turns + 1 ∧ ∀ i, ∀ q ∈ l[i]?, Lasts Q own i q :=
  serves_of fun h => by
  let _ := A.judge; rw [lastingMasks.V, mapIdxM_eq]
  refine hp_mono (hp_mapM_each (fun p L' => Went o s L p.1 p.2 L' 0 0) (Lasts Q own ·.2) (.refl h) ?_) ?_; swap
  · rintro l _ _ ⟨a, b⟩; refine ⟨b, by simpa using a.length_eq.symm, fun i q m => ?_⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 m; simpa using a.get (i := i) (a.length_eq ▸ lt) lt
  rintro ⟨v, i⟩ m ⟨o₁, s₁⟩ L₁ w
  obtain rfl : v = if i < turns then few else slot := by
    have := mem_zipIdx_iff_getElem?.1 m; rw [getElem?_append] at this; split <;> simp_all [getElem?_singleton]
  refine hp_bind (serves_sealed.use w.sure fun y o₂ s₂ L₂ w' ⟨first, sealed, t, used⟩ => ?_); hp_step
  refine hp_elim (fun _ => hp_lift (hp_wp wp_fail)) fun p m => hp_modifyGet ?_
  have key : p.masks.key = y.key := of_decide_eq_true (find?_some m :); replace m := mem_of_find?_eq_some m
  rw [used p m key, Nat.add_sub_cancel]
  have cell i (u : Lasting.has ⟨p.sheet.number, y.key, first, y.shape.prod⟩ y.key i) : ∃ l, In l (tops y.shape) ∧ first + digits.V (l.zip y.shape) = i :=
    let ⟨l, a, b⟩ := exists_digits (show i - first < _ from Nat.sub_lt_left_of_lt_add u.2.1 u.2.2); ⟨l, a.in, b ▸ Nat.add_sub_cancel' u.2.1⟩
  have new i u : ¬o₂.Unused s₂ (maskCell false y.key i) := let ⟨l, a, b⟩ := cell i u; b ▸ (t.cells l a).1
  refine ⟨⟨⟨rfl, rfl⟩, sealed⟩, (w.trans w').trans (went_lasting w'.sure (fun q a i b => forall_mem_cons.2
    ⟨fun u => new i ⟨rfl, u.2⟩ ⟨_, i, rfl, .inr (.inl ⟨q, a, u.1.symm, b⟩)⟩, fun k c d => ((w'.sure.pools.2 q a).2.2.2.2.2 i b).2 ⟨k, c, d⟩⟩)
    (forall_mem_cons.2 ⟨⟨let ⟨z, a, q, b, c⟩ := (w'.sure.pools.2 p m).1; ⟨z, a, q, b, c ▸ key⟩, t.fixed, t.written, fun i u => ?_⟩, fun k a => ?_⟩))⟩
  · obtain ⟨l, a, rfl⟩ := cell i u
    exact ⟨⟨(t.masks.1.2 l a).2.1, forall_mem_cons.2 ⟨fun _ => rfl, fun j b c => (new _ u ⟨_, _, rfl, .inr (.inr ⟨j, b, c⟩)⟩).elim⟩⟩,
      fun h => by simpa [Mind.of, SecretV.at, sealed.entry, Mind.meanings] using t.masks.2 h l a, (t.masks.1.2 l a).1⟩
  · obtain ⟨b, c, d, e⟩ := w'.sure.lasting k a
    exact ⟨b, c, d, fun i u => (e i u).imp_left (.imp_right fun z => forall_mem_cons.2
      ⟨fun v => (new i ⟨rfl, v.2⟩ ⟨_, _, rfl, .inr (.inr ⟨k, a, v.1.symm, u.2⟩)⟩).elim, z⟩)⟩
theorem serves_useMasks {i q} (k : Lasts Q own i q) : Serves A (useMasks.V q) o s L 0 0 fun y o' s' L' =>
    y = q.1 ∧ Taken o' s' L' y (cellsFrom y q.2.first) := serves_of fun h => by
  let _ := A.judge; obtain ⟨y, j⟩ := q; obtain ⟨⟨key, size⟩, k⟩ := k; dsimp only at key size k
  unfold useMasks.V; hp_step; rename_i m; replace m := of_decide_eq_true m
  obtain ⟨⟨z, a, q, b, c⟩, fixed, written, each⟩ := h.lasting j m; obtain ⟨D, μ, f⟩ := h.shape; obtain ⟨_, back, -⟩ := overAll_digits y.shape
  have none key i : ¬Lasting.has { j with size := 0 } key i := fun u => u.2.2.not_ge u.2.1
  have has l (u : In l (tops y.shape)) : j.has j.key (j.first + digits.V (l.zip y.shape)) :=
    ⟨rfl, Nat.le_add_right .., Nat.add_lt_add_left (size ▸ digitsV_lt (inBox_of_in k.some u)) _⟩
  refine ⟨went_lasting h (fun p u i v => forall_mem_cons.2 ⟨none _ _, fun k c d => ((h.pools.2 p u).2.2.2.2.2 i v).2 ⟨k, mem_of_mem_filter c, d⟩⟩)
    (forall_mem_cons.2 ⟨⟨⟨z, a, q, b, c⟩, fixed, written, fun i u => (none _ i u).elim⟩, fun k u => let ⟨a, b, c, d⟩ := h.lasting k (mem_of_mem_filter u)
      ⟨a, b, c, fun i v => (d i v).imp_left (.imp_right fun z => forall_mem_cons.2 ⟨fun w => (none _ _ w).elim, fun j w => z j (mem_of_mem_filter w)⟩)⟩⟩), rfl, ?_⟩
  rw [key] at *
  refine ⟨⟨⟨fun l u l' u' e => ?_, fun l u => ⟨(each _ (has l u)).2.2, (each _ (has l u)).1.1, _, _, rfl⟩⟩, fun t l u => ?_⟩, written,
    (h.written _ [] (written _)).1, fixed, fun l u => ⟨?_, _, rfl⟩, fun w u e => ?_⟩
  · rw [← back l (inBox_of_in k.some u), Nat.add_left_cancel (maskCell_inj e).2.2, back l' (inBox_of_in k.some u')]
  · simpa [Mind.of, SecretV.at, k.entry, Mind.meanings] using (each _ (has l u)).2.1 t
  · rintro ⟨_, _, e, w⟩; obtain ⟨-, rfl, rfl⟩ := maskCell_inj e
    obtain w | ⟨p, w, d, le⟩ | ⟨p, w, d⟩ := w; exacts [fixed.1.not_ge w, ((h.pools.2 p w).2.2.2.2.2 _ le).2 ⟨j, m, d ▸ has l u⟩,
      (mem_cons.1 w).elim (fun e => none _ _ (e ▸ d)) fun w => by simp [(each _ (has l u)).1.2 p (mem_of_mem_filter w) d] at w]
  · obtain ⟨i, u⟩ := Array.getElem?_of_mem u
    have d : w.all.key ∈ z.dealt.map (·.2.key) := mem_map.2 ⟨q, b, c.trans e.symm⟩
    cases key_apart f a u (.tail _ d) (.head _); cases a.symm.trans u; exact (nodup_cons.1 (keys_nodup f a)).1 d
theorem serves_dropMasks : Serves A dropMasks.V o s L 0 0 fun _ _ _ _ => True :=
  serves_of fun h => letI := A.judge; hp_modifyGet ⟨went_lasting h nofun nofun, trivial⟩
end Readable.Chain
