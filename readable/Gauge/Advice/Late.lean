-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Late claims, claims over G, and terms on advice. -/
import Gauge.Advice.Steps
import Protocol.Chain.Third
namespace Readable.Advised
open KL Chain
variable [Setting] {ω : World} {α β : Type} [Sem α β] {x : P α} {v : V β} {a : Arr} {b : ArrV} {name : String} {s : Transcript} {e : State}
instance : Sem (Exactly α) β := ⟨fun ω a => den ω a.get, Sem.mono⟩
@[denA] theorem den_exactly {a : α} {b} : den ω a b → den ω (Exactly.mk a) b := id
@[denA] theorem den_exactGet {a : Exactly α} {b} : den ω a b → den ω a.get b := id
instance : Sem (InG α) β := ⟨fun ω a => den ω a.get, Sem.mono⟩
@[denA] theorem den_inGGet {a : InG α} {b} : den ω a b → den ω a.get b := id
instance : Plain Unseen := {}
@[denA] theorem den_unseen {α} {a : α} : den ω (unseen name a) {} := rfl
@[denA] theorem den_notLate (h : den ω x v) : den ω (notLate x) v := den_reads fun _ l _ _ _ => by split; exacts [Sem.mono l h, fun _ _ _ _ _ _ _ _ _ _ u => (ok_throw.1 u).elim]
@[reducible] def anyNumber : Sem ℕ Unit := ⟨fun _ _ _ => True, fun _ => id⟩
def V.scriptKey : V Unit := get >>= fun e => if e.late.isNone then V.fresh >>= fun _ => pure () else pure ()
theorem den_scriptKey : @Acts _ _ _ anyNumber ω scriptKey V.scriptKey := fun ω _ s e _ _ m u _ _ w => by
  replace u : (ite e.late.isNone _ _ : V Unit) e = _ := u; replace w : (s.late.elim _ _ : P ℕ) s = _ := w
  rw [← m.early] at u; cases c : s.late <;> rw [c] at u w <;> cases u
  exacts [(den_fresh ω le_rfl _ _ _ _ m rfl _ _ w).imp fun _ => .imp_right (.imp_left fun _ => trivial), by cases w; exact ⟨ω, le_rfl, trivial, m⟩]
omit [Setting] in
theorem among_two {n} (h : n = 0 ∨ n = 2) : Among n 2 := by obtain rfl | rfl := h <;> rfl
@[denA] theorem den_digitsOf {w c u} (h : den ω a b) : den ω (digitsOf a w c u) (V.test (b.grade = 0 ∨ b.grade = 2) (V.new ⟨b.shape ++ [c], 0, false⟩)) :=
  den_test fun k => counts fun ω le s _ m r => ⟨h.1 ▸ den_held (m.next r), m.say (.ghost _ (.digits ..)) (m.plain.2.2.2 ▸ held_integers (kept (body_among h (among_two k) rfl)))⟩
@[denA] theorem den_exp (h : den ω a b) : den ω (exp name a) (V.test (b.grade = 0 ∨ b.grade = 2) (V.new ⟨b.shape, 0, false⟩)) := den_test fun k => counts fun ω le s _ m r =>
  have := m.remember (name := name) (a := a) (field := 3) (step := fun id vs ts => .ghost id (sumIn 3 vs ts)) r nofun fun _ => held_sumIn (q := 3) (vs := a.body.1) (kept (body_among h (among_two k) rfl)) rfl
  ⟨h.1 ▸ den_held this.1, this.2.1⟩
def State.back (t s : State) (work : ℕ) : State := { t with late := none, known := s.known, pushed := s.pushed, terms := s.terms, reached := s.reached, work }
theorem Means.back {ω' t z} (m : Means ω s e) (k : Means ω' t z) (l : ω ≤ ω') (work) :
    Means ω' { t with late := none, modulus := none, known := s.known, terms := s.terms, reached := s.reached, work } (z.back e work) :=
  { k with
    parameters := congrArg ({ · with work }) k.parameters, same := by simp [State.back, m.same, k.same], known := m.known.mono l, terms := m.terms.mono l
    late := .none, modulus := ⟨rfl, nofun⟩, clean := { k.clean with } }
def V.modulo (q : LeafV) (v : V β) : V β := V.test (q.grade = 0) <|
  modifyGet (fun s => (s, { s with late := some (false, []), known := 0, pushed := 0, terms := {}, work := s.work + 2 })) >>= fun s => v >>= fun b =>
    modifyGet fun t => (b, t.back s (t.work - 2))
@[denA] theorem den_modulo {q y} (h : den ω q y) (g : den ω x v) : den ω (modulo q x) (V.modulo y v) := den_test fun c => den_skip fun four => acts fun ω l s e _ _ _ _ m u w => by
  obtain ⟨_, _, ⟨⟩, w⟩ := ok_bind.1 w; obtain ⟨_, t, y, r⟩ := ok_bind.1 w; ranA [ok_get] at r; obtain ⟨-, -, rfl, rfl⟩ := r
  simp only [bind, EStateM.bind, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at u; split at u <;> cases u; rename_i z
  obtain ⟨ω', l', d, k⟩ := g ω l _ _ _ _ (by exact { m with
    parameters := congrArg (fun p => { p with work := p.work + 2 }) m.parameters, known := claimed_none, terms := .nil, late := .some ⟨rfl, held_of h c, .nil⟩
    modulus := ⟨rfl, by rintro _ ⟨⟩; exact ⟨held_of h c, by have := (of_decide_eq_true four).1; omega⟩⟩, clean := { m.clean with } }) z _ _ y
  exact ⟨ω', l', d, (show t.work = _ from congrArg (·.work) k.parameters) ▸ m.back k l' _⟩
@[denA] theorem den_since {n} : den ω (since n) (pure 0) := den_reads fun ω _ s e m => den_pure (by
  have := m.late; generalize s.late = a, e.late = b at *; obtain @⟨a, _, -, -, h⟩ | _ := this; swap; · exact den_exNat
  rw [Option.bind_some]; rcases u : a.older[n]? with _ | o; · exact den_exNat
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 u; exact den_leaf (h.get lt (h.length_eq ▸ lt)).1 _ le_rfl _ _ .nil)
def V.gatherAges : V Unit := modify fun s => s.late.elim s fun x =>
  { s with terms := ⟨(s.terms.keys ++ x.2.flatMap (·.keys)).eraseDups.map fun k => (k, s.terms.getD k 0 ||| largest (x.2.map (·.getD k 0)))⟩, late := some (x.1, x.2.map fun _ => {}) }
theorem World.Weighs.keys {s e} (h : ω.Weighs s e) : s.keys = e.keys := List.forall₂_eq_eq_eq ▸ List.rel_map (by exact fun _ _ => And.left) h
@[denA] theorem den_gatherAges : den ω gatherAges V.gatherAges := acts fun ω _ s e _ _ _ _ m u w => by
  cases u; cases w; refine ⟨ω, le_rfl, rfl, ?_⟩
  have := m.late; have q := m.modulus; dsimp only; generalize s.late = a, e.late = b at this q ⊢; obtain @⟨⟨_, a, _⟩, ⟨_, b⟩, y, z, h⟩ | _ := this; swap; · exact m
  refine { m with modulus := q, late := .some ⟨y, z, List.rel_map (fun _ _ => .imp_right fun _ => .nil) h⟩, terms := ?_ }
  have : a.flatMap (·.2.keys) = b.flatMap (·.keys) := List.forall₂_eq_eq_eq ▸ List.rel_flatMap h fun _ _ u => List.forall₂_eq_eq_eq ▸ u.2.keys
  simp only [Option.elim, World.Weighs, m.terms.keys, this, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same, true_and]
  intro k _ w c; obtain c | c := List.mem_append.1 (Array.toList_appendList ▸ Array.mem_toList_iff.2 c)
  · exact fun _ l _ d => Graded.mono ((m.terms.lookup k).2 w (Array.mem_toList_iff.1 c) _ l _ d) le_rfl .left
  obtain ⟨p, o, r⟩ := List.mem_flatMap.1 c; obtain ⟨v, u, rfl⟩ := List.mem_map.1 r; obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem o
  have := h.get lt (h.length_eq ▸ lt)
  exact fun _ l _ d => Graded.mono (den_mul (den_leaf this.1 _ l _ _ .nil) ((this.2.lookup k).2 v (Array.mem_toList_iff.1 u) _ l _ d)) le_rfl
    (.trans (by simpa [times] using among_largest (List.mem_map_of_mem (f := (Assoc.getD · k 0)) (List.getElem_mem (l := b) _))) .right)
@[denA] theorem den_takeKnown : den ω takeKnown (V.absorb >>= fun b => modify ({ · with known := 0, pushed := 0 }) >>= fun _ => pure b) :=
  den_seqLeft (g := fun _ => _) den_absorb fun _ _ _ _ _ => acts fun ω _ _ _ _ _ _ _ m u w => by
    cases u; cases w; exact ⟨ω, le_rfl, rfl, { m with known := claimed_none, clean := { m.clean with } }⟩
structure ParkedV where (known pushed : ℕ) (terms : TermsV)
instance : Sem Parked ParkedV := ⟨fun ω a b => ω.Claimed b.known b.pushed a.known ∧ ω.Weighs a.terms b.terms, fun l => .imp (·.mono l) (·.mono l)⟩
@[denA] theorem den_parked : den ω (Parked.mk #[] {}) ⟨0, 0, {}⟩ := ⟨claimed_none, .nil⟩

/-! ## Advice -/
@[denA] theorem den_newAdvised {shape d} : den ω (newAdvised shape d) (get >>= fun e => V.new () >>= fun _ => now (2 ^ (e.roots + 2)) fun n =>
    modifyGet fun s => (⟨shape, n, true⟩, { s with roots := e.roots + 1 })) := acts fun ω _ s e _ _ _ _ m u w => by
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, now_eq] at u; split at u <;> cases u; obtain ⟨r, -, rfl⟩ := new_ok ‹_›
  have : adviseOr s.lazy d s.toWritten = advise none s.toWritten := congrFun (if_pos ⟨by simp [Parameters.lazy, m.plain], m.sizes.2.2.1.trans_lt r⟩) _
  ranA [newAdvised, parameters, this] at w; obtain ⟨rfl, rfl⟩ := w
  obtain ⟨ω', l, is, k⟩ := m.advise r (x := none) (y := (2 ^ (e.roots + 2), true)) (Nat.le_succ _) fun ω' l g => ⟨_, Nat.lt_succ_self _, g, fun j c u => by
    have := m.advised j _ (Array.getElem?_eq_getElem (m.sizes.1 ▸ c)); rw [g, l.2 j c] at u
    generalize s.advised[j]'_ = y at this; cases y <;> simp only [World.Advises, u] at this; swap; · cases this.1
    obtain ⟨_, a, b, -⟩ := this; have := Nat.pow_right_injective le_rfl (Prod.mk.inj b).1; omega⟩
  exact ⟨ω', l, ⟨rfl, fun _ => .inr ⟨Nat.pow_le_pow_right (n := 2) (i := 2) two_pos (by omega), _, is, .refl⟩, fun _ => is⟩, k⟩
/-- The weights on an advised array are held, and other terms don't read it. -/
theorem Means.weights (m : Means ω s e) (r : e.named < 2 ^ 32) (u : e.known % 4 = 0) {x : Leaf} (advised : isAdvised x.id) {k p} (v : p % 4 = 0)
    (left : ∀ t, ω.Claims e.known e.pushed t → x.id ∉ ids [t] → ω.Claims k p t) : let y := adviceWeights name x s.toWritten
    den ω y.1 ⟨x.shape, 0, false⟩ ∧ Means ω { s with toWritten := y.2 } { e.tick with known := k, pushed := p } ∧ y.2.advised = s.advised ∧
      ∀ i ∈ ids (total y.2.known.toList 0).1, i ≠ x.id ∧ i ∈ ids (total s.known.toList 0).1 := by
  have all := m.known.2.2 (four.1 u).1
  have within t c : ∃ n, n % 4 = 0 ∧ ω.Within false n t := (all t c).elim (⟨_, u, ·⟩) (⟨_, m.known.1, ·.1⟩)
  generalize e' : List.partition (·.fs.countP (·.1 = .leaf x.id) = 1) (total s.known.toList 0).1 = parts
  have is := (List.partition_eq_filter_filter ..).symm.trans e'
  have more (t : KL.Term) : t.fs.countP (·.1 = .leaf x.id) ≤ t.fs.countP advising := List.countP_mono_left fun f _ c => by simp [advising, of_decide_eq_true c, Head.ids, advised]
  have others t (c : t ∈ parts.2) : t ∈ (total s.known.toList 0).1 ∧ x.id ∉ ids [t] := by
    obtain ⟨a, b⟩ := List.mem_filter.1 (is ▸ c :); refine ⟨a, fun i => ?_⟩
    obtain ⟨_, z, f, p, q⟩ := mem_ids.1 i; cases List.mem_singleton.1 z; obtain ⟨n, -, w⟩ := within t a
    have := List.countP_pos_iff (p := (·.1 = .leaf x.id)).2 ⟨f, p, decide_eq_true ((w.1 f p).rests q advised).1⟩
    have := more t; have := w.2; simp at b; omega
  have q : Means ω { s with known := #[.ofTerms parts.2 [] []] } { e with known := k, pushed := p } :=
    { m with known := claimed_terms v fun t c => left t (all t (others t c).1) (others t c).2, clean := { m.clean with } }
  obtain ⟨-, a, b, c, d⟩ := q.plainly (name := name) (a := weightsAmong parts.1 x.id x.shape) r fun t c => .mono (n := 0) (den_ofTerms (fun _ t c => by
    obtain ⟨y, c, z⟩ := List.mem_filterMap.1 c; obtain ⟨n, o, w⟩ := within y (List.mem_of_mem_filter (is ▸ c :))
    unfold untied at z; rw [List.partition_eq_filter_filter] at z; split at z <;> try cases z
    split at z <;> cases z; rename_i f _ g' _; obtain ⟨g, rfl⟩ := Prod.mk.inj g'
    have none : (y.fs.filter (not ∘ fun f => decide (f.1 = .leaf x.id))).countP advising = 0 := by
      have := w.2; rw [List.countP_eq_countP_filter_add _ _ fun f => decide (f.1 = .leaf x.id), g] at this
      have : advising f := by have := (List.mem_filter.1 (g.symm.subst (motive := (f ∈ ·)) (.head _))).2; simp [advising, of_decide_eq_true this, Head.ids, advised]
      simp_all [Function.comp_def]
    have tie {vs : List Var} : ∀ h ∈ vs.zipWith (fun a b => ((.tie 0, [var a, b]) : KL.Factor)) f.2, h.1 = .tie 0 := fun h c => by
      obtain ⟨i, _, rfl⟩ := List.mem_iff_getElem.1 c; rw [List.getElem_zipWith]
    have no {vs} := List.forall_mem_append.2 ⟨fun h c => (fun e => by simp [advising, e, Head.ids] : _ → ¬advising h) (tie (vs := vs) h c), List.countP_eq_zero.1 none⟩
    exact World.Within.bare ⟨List.forall_mem_append.2 ⟨fun h c => by simp [World.Fit, tie h c, Head.ids, Head.names], fun h c => w.1 h (List.mem_of_mem_filter c)⟩,
      (List.countP_eq_zero.2 no).trans_le zero_le_one⟩ o fun h c i j k => no h c (List.any_eq_true.2 ⟨i, j, k⟩)) rfl _ t c) le_rfl .zero
  subst e'; refine ⟨den_held a, b, c, fun i z => ?_⟩
  erw [d] at z; obtain ⟨t, z, f, p, q⟩ := mem_ids.1 z; obtain ⟨_, y, j, z⟩ := mem_total z; cases List.mem_singleton.1 y
  obtain ⟨y, z, _, w⟩ := mem_ofTerms z; rw [w] at p; obtain ⟨g, o, rfl⟩ := List.mem_map.1 p
  exact ⟨fun c => (others y z).2 (mem_ids.2 ⟨y, .head _, g, o, c ▸ q⟩), mem_ids.2 ⟨y, (others y z).1, g, o, q⟩⟩
theorem Means.root (m : Means ω s e) {i n} (h : ω.Is i (n, true)) : (∃ r, n = 2 ^ (r + 2)) ∧ ∀ j, ω.Is j (n, true) → j = i := by
  have root {i n} (h : ω.Is i (n, true)) : ∃ k r, i = 2 ^ 41 + 8 * k ∧ n = 2 ^ (r + 2) ∧ ω.grade k = (n, true) ∧ ∀ j < k, ω.grade j ≠ (n, true) := by
    obtain ⟨k, lt, -, a, b⟩ := h; have := m.advised k _ (Array.getElem?_eq_getElem (m.sizes.1 ▸ lt))
    generalize s.advised[k]'_ = y at this; cases y <;> simp only [World.Advises, b] at this; swap; · cases this.1
    obtain ⟨r, -, c, d⟩ := this; exact ⟨k, r, a, (Prod.mk.inj c).1, b, d⟩
  obtain ⟨k, r, rfl, a, b, c⟩ := root h; refine ⟨⟨r, a⟩, fun j g => ?_⟩
  obtain ⟨l, _, rfl, -, d, f⟩ := root g; obtain lt | rfl | lt := lt_trichotomy k l; exacts [absurd b (f _ lt), rfl, absurd d (c _ lt)]
def V.adviceWeights (y : LeafV) : V LeafV := fun e => V.test (y.root ∧ e.known % 4 = 0) (V.new ⟨y.shape, 0, false⟩) { e with pushed := e.pushed ^^^ (e.pushed &&& y.grade) }
@[denA] theorem den_adviceWeights {x y} (h : den ω x y) : den ω (monadLift (adviceWeights name x) : P Leaf) (V.adviceWeights y) := acts fun ω l s e _ _ _ _ m u w => by
  obtain ⟨⟨c, k⟩, u⟩ := test_ok u; obtain ⟨r, rfl, rfl⟩ := new_ok u; cases w
  have is := (Sem.mono l h).2.2 c; obtain ⟨⟨n, a⟩, one⟩ := m.root is
  have bit i : (e.pushed ^^^ (e.pushed &&& y.grade)).testBit i ↔ e.pushed.testBit i ∧ n + 2 ≠ i := by simp [a, Nat.testBit_two_pow]
  have := m.weights (name := name) (k := e.known) (p := e.pushed ^^^ (e.pushed &&& y.grade)) r k is.advised (by
    have := four.1 m.known.1; have a := (bit 0).1; simp only [Nat.testBit_zero, decide_eq_true_eq] at a; exact four.2 ⟨by omega, fun b => this.2 ((bit 1).1 b).1⟩) fun t => by
    rintro (v | ⟨v, z⟩) no; · exact .inl v
    refine .inr ⟨v.imp_left fun v f p => (v f p).imp_right fun v i q => (v i q).imp (.imp_right (.imp_left fun b => (bit 1).2 ⟨b, by omega⟩)) (.imp_right (.imp_right ?_)), z⟩
    rintro ⟨-, g, b, d⟩; obtain ⟨j, o⟩ := z f p i q b.advised; obtain ⟨⟨j, rfl⟩, -⟩ := m.root o
    obtain rfl : g = (2 ^ (j + 2), true) := by obtain ⟨_, _, _, _, rfl⟩ := b; obtain ⟨_, _, _, _, o⟩ := o; rw [← o]; congr 1; omega
    have := Among.power.2 ((bit _).2 ⟨Among.power.1 d, fun w => no (mem_ids.2 ⟨t, .head _, f, p, one i (a ▸ w ▸ o) ▸ q⟩)⟩)
    exact ⟨.trans (Nat.pow_le_pow_right (n := 2) (i := 2) two_pos (by omega)) this.le, _, o, this⟩
  exact ⟨ω, le_rfl, h.1 ▸ this.1, this.2.1⟩
theorem Graded.overAll {c ns f n} (h : ∀ is : List Ix, is.length = ns.length → Graded c ω (f is) n) : Graded c ω (.overAll ns f) n := by
  induction ns generalizing f with | nil => exact h _ rfl | cons _ _ ih => exact .upTo fun _ => ih fun _ l => h _ (congrArg (· + 1) l)
theorem Means.pushed {fuel} (m : Means ω s e) (r : e.named + fuel < 2 ^ 32) (u : e.known % 4 = 0) (p : e.pushed = 0)
    (few : ∀ k a, 2 ^ 41 + 8 * k ∈ ids (total s.known.toList 0).1 → s.advised[k]? = some (some a) → k < fuel) :
    Means ω { s with toWritten := (pushFrom fuel s.toWritten).2 } { e with known := 0, pushed := e.known, named := e.named + fuel } := by
  have ends {s e n} (m : Means ω s e) (u : e.known % 4 = 0) (p : e.pushed = 0) (no : ∀ k a, 2 ^ 41 + 8 * k ∈ ids (total s.known.toList 0).1 → s.advised[k]? ≠ some (some a)) :
      Means ω s { e with known := 0, pushed := e.known, named := e.named + n } := by
    have all : den ω (total s.known.toList) e.known := by simpa [p] using m.known.2.1
    refine { m with
      sizes := by have := m.sizes; dsimp only; omega
      runs t a := (m.runs t a).trans (Nat.le_add_right ..), known := ⟨u, by simpa using all, fun _ t a => .inr ⟨all (four.1 u).1 _ t a, fun f b i c d => ?_⟩⟩ }
    obtain ⟨-, -, _, ⟨k, lt, x, rfl, rfl⟩, -⟩ := ((all (four.1 u).1 _ t a).1 f b).rests c d
    have y := Array.getElem?_eq_getElem (m.sizes.1 ▸ lt); have := m.advised k _ y
    generalize s.advised[k]'_ = z at this y; cases z; swap; · exact absurd y (no k _ (mem_ids.2 ⟨t, a, f, b, c⟩))
    exact let ⟨_, _, g, _⟩ := this; ⟨_, k, lt, x, rfl, g⟩
  induction fuel generalizing s e with | zero => exact ends m u p fun k a b c => nomatch few k a b c | succ fuel ih => ?_
  have z := m.sizes
  have listed k a (b : 2 ^ 41 + 8 * k ∈ ids (total s.known.toList 0).1) (c : s.advised[k]? = some (some a)) :
      (2 ^ 41 + 8 * k, a) ∈ (advisedIn (total s.known.toList 0).1).filterMap fun id => (s.advised[(id - 2 ^ 41) / 8]?.join).map (id, ·) :=
    have := (Array.getElem?_eq_some_iff.1 c).1
    List.mem_filterMap.2 ⟨_, List.mem_eraseDups.2 (List.mem_filter.2 ⟨b, decide_eq_true (by omega)⟩), by rw [show (_ - _) / 8 = k by omega, c]; rfl⟩
  simp only [pushFrom, W.run_bind, W.run_get]
  rcases o : List.argmax _ _ with _ | ⟨id, a⟩
  · exact ends m u p fun k a b c => nomatch List.argmax_eq_none.1 o ▸ listed k a b c
  obtain ⟨_, b, c⟩ := List.mem_filterMap.1 (List.argmax_mem o); obtain ⟨_, c, ⟨⟩⟩ := Option.map_eq_some_iff.1 c
  obtain ⟨b, d⟩ := List.mem_filter.1 (List.mem_eraseDups.1 b); obtain ⟨t, f, g, h, i⟩ := mem_ids.1 b
  obtain ⟨-, -, _, ⟨k, lt, -, rfl, rfl⟩, among⟩ := ((m.known.2.1 (by simpa [p] using (four.1 u).1) _ t f).1 g h).rests i d
  rw [show (_ - _) / 8 = k by omega, Option.join_eq_some_iff] at c; rw [p, Nat.or_zero] at among
  obtain ⟨w, x, y, v⟩ := m.weights (name := "weights on") (x := ⟨_, a.shape⟩) (by omega) u d m.known.1 fun _ h _ => h
  obtain ⟨-, even, body⟩ := m.advised k _ c
  simp only [W.run_bind]; generalize adviceWeights _ _ _ = q at w x y v ⊢
  have new := Graded.overAll fun is l => (Graded.leaf (is := is) fun _ => .inl (.inl (held_of w rfl))).mul (x := 0) (body is l)
  rw [times, if_pos (.inl four_pos), Nat.zero_or] at new
  have := x.known.push (new.mono ⟨lt.le, fun _ _ => rfl⟩ among); rw [Nat.or_self] at this
  rw [Nat.add_comm fuel, ← Nat.add_assoc]
  refine ih (s := { s with toWritten := { q.2 with known := _ } }) (e := { e with named := e.named + 1 }) { x with
    known := this, clean := { x.clean with }, sizes := ⟨x.sizes.1, y ▸ z.2.1, x.sizes.2.2⟩ } (by dsimp only; omega) u p fun j b l n => ?_
  have := few k a ‹_› c; dsimp only at l n; rw [y] at n; rw [total_push] at l; obtain l | l := List.mem_append.1 (List.flatMap_append.subst (motive := (_ ∈ ·)) l)
  · have := (v _ l).1; have := List.le_of_mem_argmax (listed j b (v _ l).2 n) o; dsimp only at *; omega
  obtain ⟨t, f, g, h, i⟩ := mem_ids.1 l; have := (Array.getElem?_eq_some_iff.1 n).1
  obtain ⟨-, -, _, ⟨_, _, -, _, -⟩, -⟩ := ((new (four.1 even).1 _ t f).1 g h).rests i (decide_eq_true (by omega)); dsimp only at *; omega
def V.push : V Unit := get >>= fun e => V.test (e.known % 4 = 0 ∧ e.named + e.made < 2 ^ 32) (set { e with known := 0, pushed := e.known ||| e.pushed, named := e.named + e.made })
theorem den_pushAdvised : den ω (pushAdvised : P Unit) V.push := acts fun ω _ s e _ _ _ _ m u v => by
  obtain ⟨⟨a, b⟩, ⟨⟩⟩ := test_ok u; cases v; have z := m.sizes
  have c : (e.known ||| e.pushed) % 4 = 0 := (Nat.or_mod_two_pow (n := 2)).trans (congrArg₂ _ a m.known.1)
  have := Means.pushed (e := { e with known := e.known ||| e.pushed, pushed := 0 }) (fuel := s.advised.size)
    { m with known := ⟨rfl, by simpa using m.known.2.1, fun u t k => .inl (m.known.2.1 u _ t k)⟩ } (by dsimp only; omega) c rfl fun _ _ _ h => (Array.getElem?_eq_some_iff.1 h).1
  exact ⟨ω, le_rfl, rfl, { this with sizes := let ⟨a, b, c, d, f⟩ := this.sizes; have g := Nat.add_le_add_left z.2.1 e.named; ⟨a, b, c.trans g, d.trans g, f.trans g⟩, runs t a := (this.runs t a).trans (Nat.add_le_add_left z.2.1 _) }⟩
end Readable.Advised
