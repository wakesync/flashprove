-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- If the check says yes, the job is done. -/
import KL.ConformEqual
import KL.ConformMatch
namespace Readable.Conform
open KL Std Function FlashProve FlashProve.Compiler HashCore.F128
variable {s s' : Sides} {ρ ρ' : Coins Z} {H : Hints} {W W' : Walk} {J : Job}

def Walk.Keeps (W : Walk) (s s' : Sides) : Prop := ∀ x ∈ W.kept, s'.all x = s.all x
theorem Walk.Keeps.of (h : ∀ b i, joint b i ∈ W.kept → s' b i = s b i) : W.Keeps s s' := fun x m => h _ _ <| by
  have : joint (x % 2 = 1) (x / 2) = x := by by_cases c : x % 2 = 1 <;> simp [joint, c] <;> omega
  rwa [this]
theorem Walk.Keeps.free {l r} (h : W.free l r) (a : ∀ i ∉ l, s' false i = s false i) (b : ∀ i ∉ r, s' true i = s true i) :
    W.Keeps s s' :=
  .of fun | false, i, m => a i fun k => (of_decide_eq_true h).1 i k m | true, i, m => b i fun k => (of_decide_eq_true h).2 i k m
theorem Entry.val_congr {e : Entry} {now} (c : e.closed now) (h : ∀ y ∈ e.reads, s'.all y = s.all y) (k : Ext now ρ ρ') :
    e.val s ρ = e.val s' ρ' := by
  cases e
  · exact bodyVal_congr (of_decide_eq_true c).1 (fun i m => by simpa using (h _ (List.mem_map_of_mem m)).symm) k
  · exact Ghost.congr _ fun i m => by simpa using (h _ (List.mem_map_of_mem m)).symm
theorem Walk.Holds.move (m : W.Holds s ρ) (h : W.Keeps s s') (k : Ext W.now ρ ρ') : W.Holds s' ρ' where
  entries e a := have ⟨x, y, z⟩ := m.entries e a
    ⟨(h _ (z _ (.head _))).trans (x.trans (Entry.val_congr y (fun i b => h _ (z _ (.tail _ b))) k)), y, z⟩
  links q a := have ⟨x, y, z⟩ := m.links q a
    ⟨by have u := h _ y; have v := h _ z; rw [all_joint, all_joint] at u v; rw [u, v, x], y, z⟩
theorem Walk.Holds.keep (m : W.Holds s ρ) (l) : (W.keep l).Holds s ρ where
  entries e a := have ⟨x, y, z⟩ := m.entries e a; ⟨x, y, fun i b => by simp [Walk.keep, z i b]⟩
  links q a := have ⟨x, y, z⟩ := m.links q a; ⟨x, by simp [Walk.keep, y], by simp [Walk.keep, z]⟩
theorem Walk.Holds.link (m : W.Holds s ρ) {l} (h : ∀ q ∈ l, s false q.1 = s true q.2) : (W.link l).Holds s ρ where
  entries e a := have ⟨x, y, z⟩ := m.entries e a; ⟨x, y, fun i b => by simp [Walk.link, z i b]⟩
  links q a := by
    simp only [Walk.link, HashSet.mem_insertMany_list, List.contains_iff_mem, List.mem_flatMap] at a ⊢
    rcases a with a | a
    · exact ⟨(m.links q a).1, .inl (m.links q a).2.1, .inl (m.links q a).2.2⟩
    · exact ⟨h q a, .inr ⟨q, a, by simp⟩, .inr ⟨q, a, by simp⟩⟩
theorem Walk.Holds.later (m : W.Holds s ρ) {now} (h : W.now ≤ now) : { W with now }.Holds s ρ where
  entries e a := have ⟨x, y, z⟩ := m.entries e a; ⟨x, by
    unfold Entry.closed at y ⊢; split at y; any_goals exact y
    have y := of_decide_eq_true y
    exact decide_eq_true ⟨⟨fun k b => (y.1.1 k b).imp_left (·.trans_le h), y.1.2⟩, y.2⟩, z⟩
  links := m.links

theorem check_zero {σ : Leaves Z} {c : Claim} : c.check σ ρ ↔ ∀ e, Ok e → sumT σ e c.terms ρ = 0 := by
  obtain ⟨now, h⟩ : ∃ now, ∀ k ∈ names c.terms, k.1 < now :=
    ⟨_, fun k m => Nat.lt_succ_of_le (le_foldr_max (List.mem_map_of_mem (f := Prod.fst) m))⟩
  exact (Claim.check_iff (c := ⟨[], c.terms⟩) rfl h).trans (Claim.holds_closed fun k m => .inl (h k m))
theorem equivalent_ok {S own l r} (h : H.equivalent S (H.claims [] false l) (H.claims own true r)) (m : S.Holds s.all ρ)
    (k : ∀ x, s.all (H.of x) = s.all x) (o : ∀ q ∈ own, s false q.1 = s true q.2) :
    l.all (·.check (s false) ρ) = r.all (·.check (s true) ρ) := by
  have left : (s.all ∘ fun i => (([] : List (ℕ × ℕ)).find? (·.2 = i)).elim (H.of (joint false i)) (joint false ·.1)) = s false :=
    funext fun i => by simp [k]
  have right : (s.all ∘ fun i => (own.find? (·.2 = i)).elim (H.of (joint true i)) (joint false ·.1)) = s true :=
    funext fun i => by
    cases c : own.find? (·.2 = i) <;> simp only [comp, c, Option.elim, k, all_joint]
    rw [o _ (List.mem_of_find?_eq_some c), ← of_decide_eq_true (List.find?_some (p := fun q : ℕ × ℕ => q.2 = i) c)]
  simp only [Hints.equivalent, Hints.claims, List.all_map, List.any_map, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, comp] at h
  rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, check_zero]
  constructor <;> intro z c a e ok
  · obtain ⟨_, -, d, b, f⟩ := h.2 c a
    rw [← right, ← sumT_reid]; exact follows_ok f m (fun e ok => by rw [sumT_reid, left]; exact z d b e ok) e ok
  · obtain ⟨_, -, d, b, f⟩ := h.1 c a
    rw [← left, ← sumT_reid]; exact follows_ok f m (fun e ok => by rw [sumT_reid, right]; exact z d b e ok) e ok
theorem settled_ok (h : H.settled J W) (m : W.Holds s ρ) : (∀ x, s.all (H.of x) = s.all x) ∧ J.Ends (s false, ρ) (s true, ρ) := by
  simp only [Hints.settled, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a, b⟩, c, d⟩, f, g⟩, free⟩ := h
  have both {s : Sides} (m : W.Holds s ρ) : let rules := (W.left ++ W.right).map (·.rule H.of)
      (∀ x, s.all (H.of x) = s.all x) ∧ Scope.Holds ⟨rules, rules.size, .prime⟩ s.all ρ :=
    have k := of_ok m rfl (fun i lt => of_decide_eq_true (everywhere_ok a i lt)) fun q u => by
      obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem u
      have := everywhere_ok b i (by simpa using lt); rwa [getElem!_pos _ i (by simpa using lt), List.getElem_toArray] at this
    ⟨k, scope_holds (fun i _ r u => by
      obtain ⟨e, v, rfl⟩ := Array.mem_map.1 (Array.mem_of_getElem? u)
      exact rule_met (m.entries e v).1 (m.entries e v).2.1 fun y _ => k y) .prime⟩
  obtain ⟨k, scope⟩ := both m
  refine ⟨k, rfl, fun q u => ?_, equivalent_ok f scope k nofun, fun x u => check_zero.2 fun e ok => ?_, fun σ τ u v o => ?_⟩
  · show s false _ = s true _
    rw [← all_joint s false, ← all_joint s true, ← k, of_decide_eq_true (List.all_eq_true.1 d q u), k]
  · obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem u
    have c := everywhere_ok c i (by simpa using lt)
    rw [List.getElem?_toArray, List.getElem?_eq_getElem lt, Option.all_some] at c
    generalize J.facts[i].terms = ts at c ⊢
    rcases ts with _ | ⟨t, rest⟩; rfl
    have : sumT s.all e (t.reid (joint false) :: rest.map (.reid (H.of <| joint false ·))) ρ = 0 := by
      simp only [Hints.states, Bool.or_eq_true, Option.any_eq_true, decide_eq_true_eq] at c
      obtain ⟨i, -, r, x, ⟨y, z⟩, c⟩ | c := c; swap; exact vanishes_ok c scope e ok
      rw [c, sumT_equal, val_leaf, scope.2 i y r x z.1 z.2 e ok, sub_self]
    simpa [comp_def, k] using this
  · obtain ⟨k, scope⟩ := both (s := (bif · then τ else σ)) (m.move (.free free u v) (.refl _ _))
    exact (equivalent_ok g scope k o :)

variable {G : Ground p128}
/-- One array of one side is set. -/
def Sides.set (s : Sides) (b : Bool) (i : ℕ) (x : List ℕ → Z) : Sides := update s b (update (s b) i x)
theorem note_ok {b o e rest} (d : defining b o = some (e, rest)) (h : W.note H b e = some W') (m : W.Holds s ρ) : ∃ s' : Sides,
    (o.verifier G (·, ·) (s b) ρ = rest.verifier G (·, ·) (s' b) ρ ∧ s' (!b) = s (!b)) ∧ W'.Holds s' ρ ∧ W.Keeps s s' ∧
    W'.oracles = W.oracles ∧ ∀ x ∈ W.kept, x ∈ W'.kept := by
  obtain ⟨id, i, v⟩ : ∃ id, e.id = joint b id ∧
      o.verifier G (·, ·) (s b) ρ = rest.verifier G (·, ·) (update (s b) id (e.val s ρ)) ρ := by
    unfold defining at d; split at d <;> cases d <;> exact ⟨_, rfl, rfl⟩
  have old (x) (n : x ≠ e.id) : (s.set b id (e.val s ρ)).all x = s.all x :=
    Walk.Keeps.of (W := .keep { oracles := [] } [x]) (fun c j u => by
    obtain rfl : x = joint c j := by simpa [Walk.keep] using u
    by_cases f : c = b; swap; · rw [Sides.set, update_of_ne f]
    subst f; rw [Sides.set, update_self, update_of_ne fun g => n (by rw [i, g])]) x (by simp [Walk.keep])
  simp only [Walk.note, Option.ite_none_left_eq_some] at h
  have keeps : W.Keeps s (s.set b id (e.val s ρ)) := fun x u => old x fun f => h.1 (f ▸ u)
  have m' := m.move keeps (.refl _ _)
  refine ⟨s.set b id (e.val s ρ), ⟨by rwa [Sides.set, update_self], update_of_ne (by simp) ..⟩, ?_⟩
  replace h := h.2; split at h; · cases h; exact ⟨m', keeps, rfl, fun _ u => u⟩
  obtain ⟨⟨a, c⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  have m' := m'.keep (e.id :: e.reads)
  have new : (s.set b id (e.val s ρ)).all e.id = e.val (s.set b id (e.val s ρ)) ρ := by
    rw [← Entry.val_congr c (fun y u => old y fun f => a (f ▸ u)) (.refl _ _), i, all_joint, Sides.set, update_self, update_self]
  refine ⟨⟨fun x u => ?_, by cases b <;> exact m'.links⟩, keeps, by cases b <;> rfl,
    fun x u => by cases b <;> simp [Walk.push, Walk.keep, u]⟩
  obtain u' | rfl : x ∈ W.left ++ W.right ∨ x = e := by cases b <;> simp [Walk.push, Walk.keep] at u ⊢ <;> tauto
  · cases b <;> exact m'.entries x u'
  · cases b <;> exact ⟨new, c, fun y u => by simpa [Walk.push, Walk.keep] using .inr (List.mem_cons.1 u)⟩
theorem walk_ok {last} (h : H.settled J last) : ∀ n l r W (s : Sides) ρ, walk H n l r W = some last → W.Holds s ρ →
    Alike J.Ends W.oracles (l.verifier G (·, ·) (s false) ρ) (r.verifier G (·, ·) (s true) ρ) ∧
      ∃ s' ρ', last.Holds s' ρ' ∧ W.Keeps s s'
  | 0, _, _, _, _, _, e, _ => by cases e
  | n + 1, l, r, W, s, ρ, e, m => by
    have ih := walk_ok h n
    have chain {W W' : Walk} {s s' : Sides} (k : W.Keeps s s') (sub : ∀ x ∈ W.kept, x ∈ W'.kept) :
        (∃ t ρ', last.Holds t ρ' ∧ W'.Keeps s' t) → ∃ t ρ', last.Holds t ρ' ∧ W.Keeps s t :=
      fun ⟨t, ρ', a, b⟩ => ⟨t, ρ', a, fun x u => (b x (sub x u)).trans (k x u)⟩
    have put {W : Walk} {l r i j} (e : walk H n l r (W.link [(i, j)]) = some last) (m : W.Holds s ρ) (f : W.free [i] [j]) (x) :
        Alike J.Ends W.oracles (l.verifier G (·, ·) (update (s false) i x) ρ) (r.verifier G (·, ·) (update (s true) j x) ρ) ∧
          ∃ t ρ', last.Holds t ρ' ∧ W.Keeps s t :=
      have k : W.Keeps s (bif · then update (s true) j x else update (s false) i x) :=
        .free f (fun _ u => update_of_ne (by simpa using u) ..) fun _ u => update_of_ne (by simpa using u) ..
      (ih _ _ _ _ _ e ((m.move k (.refl _ _)).link (by simp))).imp_right (chain k fun x u => by simp [Walk.link, u])
    unfold walk at e; split at e
    · rename_i q d; obtain ⟨W', a, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨s', ⟨u, v⟩, m', k, o, sub⟩ := note_ok (G := G) d a m
      have := ih _ _ _ _ _ e m'; rw [o, ← u, show s' true = s true from v] at this; exact this.imp_right (chain k sub)
    split at e
    · rename_i q d; obtain ⟨W', a, e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨s', ⟨u, v⟩, m', k, o, sub⟩ := note_ok (G := G) d a m
      have := ih _ _ _ _ _ e m'; rw [o, ← u, show s' false = s false from v] at this; exact this.imp_right (chain k sub)
    split at e <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at e <;> simp only [Ops.verifier]
    · subst e; exact ⟨.accept (settled_ok h m).2, s, ρ, m, fun _ _ => rfl⟩
    · obtain ⟨⟨⟨rfl, u⟩, f⟩, e⟩ := e; rw [← u]; exact ⟨.message fun _ => (put e m f _).1, (put e m f 0).2⟩
    · obtain ⟨⟨rfl, rfl, u⟩, e⟩ := e; rw [← u]; exact (ih _ _ _ s ρ e ⟨m.1, m.2⟩).imp_left .oracle
    · obtain ⟨⟨⟨rfl, rfl, rfl, u⟩, f, v, o⟩, e⟩ := e
      have put := put e (m.keep _) f
      obtain ⟨t, ρ', a, k⟩ := (put 0).2
      have same := ((settled_ok h a).1 _).symm.trans (v ▸ (settled_ok h a).1 _)
      rw [k _ (by simp [Walk.keep]), k _ (by simp [Walk.keep]), all_joint, all_joint] at same
      rw [← u, ← same]
      exact ⟨.query o fun _ => (put _).1, t, ρ', a, fun x b => k x (by simp [Walk.keep, b])⟩
    · obtain ⟨⟨⟨rfl, rfl, le⟩, f⟩, e⟩ := e
      rename_i made _ made' _ _ _
      have k (raw) : W.Keeps s (bif · then make G raw made' (s true) else make G raw made (s false)) :=
        .free f (fun _ => make_old) fun _ => make_old
      have go (raw x) := ih _ _ _ _ _ e
        ((((m.later le).move (k raw) (ρ' := drawAt ρ _ x) (Ext.refl _ _).draw).later (Nat.le_succ _)).link
        fun q u => by
          obtain ⟨a, b⟩ := of_decide_eq_true (List.mem_filter.1 u).2
          obtain ⟨y, c⟩ := Option.isSome_iff_exists.1 a
          simp only [cond, make, ← b, c, Option.elim])
      exact ⟨.toss fun _ => (go _ _).1, chain (k 0) (fun x u => by simp [Walk.link, u]) (go 0 0).2⟩
/-- **If the check says yes, both programs make the same moves and end alike.** -/
theorem check_ok (h : check J H) : J.Done := fun G σ τ given => by
  obtain ⟨last, e, h⟩ := (Option.any_eq_true ..).1 h
  exact (walk_ok h _ _ _ _ (bif · then τ else σ) 0 e
    (Walk.Holds.link ⟨by simp, by simp⟩ fun q u => given _ _ (List.mem_filter.1 u).2)).1
theorem prove_ok {J : Job} : ∀ {n banned twins}, prove J n banned twins → J.Done
  | 0, _, _, h => by rw [prove] at h; cases h
  | n + 1, _, _, h => by
    rw [prove] at h; replace h := (Bool.and_eq_true_iff.1 h).2
    dsimp only at h; split at h; exacts [check_ok h, prove_ok (Bool.and_eq_true_iff.1 h).2]
end Readable.Conform
