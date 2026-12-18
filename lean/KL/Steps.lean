-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Steps.lean. -/
import KL.Watch
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
theorem forall_drawFacts {made} {P : Fact → Prop} (own : ∀ q ∈ made, ∀ f ∈ q.2.2.facts q.1, P f) (both : ∀ q ∈ made, ∀ r ∈ made, r.2.1 = q.2.1 → P (.oneToss q.1 q.2.2 r.1 r.2.2)) :
    ∀ f ∈ drawFacts made, P f := List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 own, fun f hf => by
  obtain ⟨q, hq, e⟩ := List.mem_filterMap.1 hf
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 e
  exact both q (List.mem_filter.1 hq).1 r (List.mem_of_find?_eq_some hr) (by simpa using List.find?_some hr)⟩
variable (cfg : Config) (z : State)
/-- The kernel's moves, case by case. -/
inductive Steps : Move → State → Prop
  | draw {work counts made watch} (hw : work ≤ 55) (few : counts.sum ≤ 2 ^ 60) (apart : (made.map (·.1)).Nodup)
      (new : ∀ q ∈ made, q.1 ∉ z.ids ∧ q.2.2.fits (counts.getD q.2.1 0)) (may : ∀ f ∈ watch, (watchErr cfg z counts made f).isSome)
      (covered : ∀ c ∈ z.live ++ z.sides.flatMap (·.todo.claims), c.covered z.now counts) : Steps (.draw work counts made watch) { z with
        now := z.now + 1, fixed := (made.map fun q => (q.1, q.2.2.shape)) ++ z.fixed, shown := made.map (·.1) ++ z.shown
        known := z.known.add ⟨[], made.flatMap fun q => q.2.2.debts q.1⟩, sure := drawFacts made ++ z.sure, lucky := watch ++ z.lucky }
  | send {id shape} (new : id ∉ z.ids) : Steps (.send id shape) { z with fixed := (id, shape) :: z.fixed, shown := id :: z.shown }
  | commit {id n rows} (new : id ∉ z.ids) (hn : 0 < n) (hn' : n ≤ 2 ^ 35) (hr : 0 < rows) :
      Steps (.commit id n rows) { z with fixed := (id, [n - 1, rows - 1]) :: z.fixed, oracles := id :: z.oracles }
  | query {id f M s i r} (new : id ∉ z.ids) (hf : f ∈ z.oracles) (shape : z.fixed.lookup f = some [i.top, r.top]) (hM : M ∈ z.shown)
      (hot : .oneHot M (s.top + 1) (i.top + 1) ∈ z.sure) (apart : [s, i, r].Nodup) : Steps (.query id f M s i r) { z with
        fixed := (id, [s.top, r.top]) :: z.fixed, shown := id :: z.shown, known := z.known.add ⟨[picked id (leaf M [s, i]) f s i [r]], []⟩ }
  | define {id params body} (new : id ∉ z.ids) (clean : z.clean cfg (ids body)) (closed : closedIn z.now params [] body) (apart : params.Nodup) :
      Steps (.define id params body) { z with
        fixed := (id, tops params) :: z.fixed, shown := if ids body ⊆ z.shown then id :: z.shown else z.shown
        known := z.known.add ⟨[equal (leaf id params) body], []⟩ }
  | ghost {f q} (hq : ghostLeaf f = some q) (new : q.1 ∉ z.ids) (clean : z.clean cfg q.2.2) :
      Steps (.ghost f) { z with fixed := (q.1, q.2.1) :: z.fixed, shown := if (f.told (· ⊆ z.shown)).isSome then q.1 :: z.shown else z.shown, sure := f :: z.sure }
  | assert {d P keep s} (hs : z.sides[d]? = some s) (old : (P.add s.todo).ids ⊆ z.ids) :
      Steps (.assert d P keep) { z with sides := z.sides.set d ⟨P.add s.todo, if keep then s.goals.map P.add else s.goals⟩ }
  | pay {d r q s} (hs : z.sides[d]? = some s) (hr : r.apply cfg.book (z.sure ++ z.lucky) = some q)
      (paid : q.1.sub ((s.todo.without (q.2.add z.known)).add z.known)) (old : (s.todo.without (q.2.add z.known)).ids ⊆ z.ids) :
      Steps (.pay d r) { z with sides := z.sides.set d ⟨s.todo.without (q.2.add z.known), s.goals⟩ }
  | claim {d i x s q c} (hs : z.sides[d]? = some s) (hq : pull i s.todo.claims = some q) (hx : x.apply z.now (z.known.claims ++ q.2) z.live q.1 = some c)
      (old : Props.ids ⟨c :: q.2, s.todo.debts⟩ ⊆ z.ids) : Steps (.claim d i x) { z with sides := z.sides.set d ⟨⟨c :: q.2, s.todo.debts⟩, s.goals⟩ }
  | merge {d i j k s a b c} (hs : z.sides[d]? = some s) (ha : pull i s.todo.claims = some a) (hb : pull j a.2 = some b) (hc : merge z.now k a.1 b.1 = some c)
      (old : Props.ids ⟨c :: b.2, s.todo.debts⟩ ⊆ z.ids) : Steps (.merge d i j k) { z with sides := z.sides.set d ⟨⟨c :: b.2, s.todo.debts⟩, s.goals⟩ }
  | learn {r q} (hr : r.apply cfg.book z.sure = some q) (paid : q.1.sub z.known) (clean : z.clean cfg q.2.ids) : Steps (.learn r) { z with known := q.2.add z.known }
  | prove {c why} (hc : reduces z.now z.known.claims c why) (clean : z.clean cfg (ids c.terms)) : Steps (.prove c why) { z with known := z.known.add ⟨[c], []⟩ }
  | forget {P} : Steps (.forget P) { z with known := z.known.without P }
  | born {n} (h0 : 0 < n) (hn : n < 2 ^ 127) : Steps (.born n) { z with live := ⟨[], [⟨n, [], []⟩]⟩ :: z.live }
  | drop {i stay q} (hq : pull i z.live = some q) : Steps (.live i none stay) { z with live := if stay then z.live else q.2 }
  | live {i x stay q c} (hq : pull i z.live = some q) (hx : x.apply z.now z.known.claims z.live q.1 = some c) (clean : z.clean cfg (ids c.terms)) :
      Steps (.live i (some x) stay) { z with live := c :: if stay then z.live else q.2 }
  | first {common} : Steps (.choose [] common) { z with sides := z.sides.take 1 }
  | choose {b common} (len : b.length = z.sides.length) (some : z.sides ≠ []) (old : b ⊆ z.ids) (all : ∀ s ∈ z.sides, common ⊆ s.todo.claims) :
      Steps (.choose b common) { z with sides := [⟨⟨
        ⟨[], ⟨-1, [], []⟩ :: b.map fun x => one (leaf x [])⟩ :: common ++ (b.zip z.sides).flatMap fun q =>
          (q.2.todo.claims.filter (· ∉ common)).map fun c => ⟨c.pending, c.terms.map (Term.times (leaf q.1 []) 1)⟩,
        (z.sides.flatMap (·.todo.debts)).dedup⟩, z.sides.flatMap (·.goals)⟩] }
  | invert {id x fs} (defs : [equal (leaf x []) [⟨1, [], fs⟩], equal (leaf id []) [one (.power x, [num (cfg.p - 2)])]] ⊆ z.known.claims) (past : ∀ f ∈ fs, ∃ k ∈ f.1.names, k.1 < z.now) :
      Steps (.invert id x fs) { z with known := z.known.add ⟨[⟨[], [⟨1, [], leaf id [] :: fs⟩, ⟨-1, [], []⟩]⟩], []⟩, live := zero (leaf id []) :: z.live }
  | trust {d P s} (hs : z.sides[d]? = some s) (old : P.ids ⊆ z.ids) : Steps (.trust d P) { z with sides := z.sides.set d ⟨P, s.goals⟩ }

variable {cfg z} {z' : State} {m : Move}
theorem step_cases (h : step cfg z m = some z') : Steps cfg z m z' := by
  cases m <;> simp only [step, State.fix, State.onSide, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some,
    Option.ite_none_left_eq_some, Option.some.injEq, if_true, Bool.false_eq_true, if_false, decide_eq_true_eq] at h
  case draw => obtain ⟨⟨a, b, c, d, e, f⟩, rfl⟩ := h; exact .draw a b c d e f
  case send => obtain ⟨a, rfl⟩ := h; exact .send a
  case commit => obtain ⟨⟨a, b, c⟩, _, ⟨d, rfl⟩, rfl⟩ := h; exact .commit d a b c
  case query => obtain ⟨⟨a, b, c, d, e⟩, _, ⟨f, rfl⟩, rfl⟩ := h; exact .query f a b c d e
  case define => obtain ⟨⟨a, b, c⟩, _, ⟨f, rfl⟩, rfl⟩ := h; exact .define f a b c
  case ghost => obtain ⟨q, a, b, _, ⟨f, rfl⟩, rfl⟩ := h; exact .ghost a f b
  case assert => obtain ⟨_, ⟨s, a, rfl⟩, b, rfl⟩ := h; exact .assert a b
  case pay => obtain ⟨q, c, _, ⟨s, a, d, rfl⟩, b, rfl⟩ := h; exact .pay a c d b
  case claim => obtain ⟨_, ⟨s, a, q, d, c, e, rfl⟩, b, rfl⟩ := h; exact .claim a d e b
  case merge => obtain ⟨_, ⟨s, a, q, d, q', d', c, e, rfl⟩, b, rfl⟩ := h; exact .merge a d d' e b
  case learn => obtain ⟨q, a, ⟨b, c⟩, rfl⟩ := h; exact .learn a b c
  case prove => obtain ⟨⟨b, c⟩, rfl⟩ := h; exact .prove b c
  case forget => subst h; exact .forget
  case born => obtain ⟨⟨b, c⟩, rfl⟩ := h; exact .born b c
  case live i x stay =>
    obtain ⟨q, a, h⟩ := h
    cases x <;> simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    · subst h; exact .drop a
    · obtain ⟨c, b, d, rfl⟩ := h; exact .live a b d
  case choose =>
    split at h
    · cases h; subst_vars; exact .first
    · obtain ⟨⟨a, b, c, d⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h; exact .choose a b c d
  case invert => obtain ⟨⟨b, c⟩, rfl⟩ := h; exact .invert b c
  case trust => obtain ⟨_, ⟨s, a, rfl⟩, b, rfl⟩ := h; exact .trust a b

theorem Steps.fixed (h : Steps cfg z m z') : ∀ q ∈ z'.fixed, q ∈ z.fixed ∨ q.1 ∉ z.ids := by
  cases h <;> try exact fun _ => .inl
  case draw new _ _ =>
    intro q hq
    rcases List.mem_append.1 hq with h | h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h; exact .inr (new u hu).1
    · exact .inl h
  all_goals exact List.forall_mem_cons.2 ⟨.inr ‹_›, fun _ => .inl⟩
theorem Steps.fixed_sub (h : Steps cfg z m z') : z.fixed ⊆ z'.fixed := by cases h <;> simp
theorem Steps.ids (h : Steps cfg z m z') : z.ids ⊆ z'.ids := List.map_subset _ h.fixed_sub
theorem Steps.now (h : Steps cfg z m z') : z.now ≤ z'.now := by cases h <;> simp
theorem Steps.shown (h : Steps cfg z m z') : z.shown ⊆ z'.shown := by
  cases h <;> try simp
  all_goals split <;> simp
theorem Fact.told_is {f : Fact} {shown q} (h : f.told shown = some q) : f = .is q.1 q.2 ∧ q.2.plain ∧ (∀ params body, q.2 = .sum params body → params.Nodup) ∧ shown q.2.ids := by
  cases f <;> simp only [Fact.told, Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq] at h
  obtain ⟨⟨a, b, c⟩, rfl⟩ := h
  exact ⟨rfl, a, by rintro _ _ ⟨⟩; exact of_decide_eq_true b, c⟩

theorem Props.mem_ids {P : Props} {i : ℕ} : i ∈ P.ids ↔ (∃ c ∈ P.claims, i ∈ KL.ids c.terms) ∨ ∃ d ∈ P.debts, i ∈ d.ids := by
  simp only [Props.ids, List.mem_append, List.mem_flatMap]
theorem Props.ids_add {P Q : Props} {i : ℕ} : i ∈ (P.add Q).ids ↔ i ∈ P.ids ∨ i ∈ Q.ids := by
  simp only [Props.ids, Props.add, List.flatMap_append, List.mem_append]; tauto
theorem Props.ids_sub {P Q : Props} (h : P.sub Q) : P.ids ⊆ Q.ids := fun _ hi =>
  Props.mem_ids.2 ((Props.mem_ids.1 hi).imp (.imp fun _ => .imp_left fun g => h.1 g) (.imp fun _ => .imp_left fun g => h.2 g))
theorem Props.without_sub (P Q : Props) : (P.without Q).sub P := ⟨List.filter_subset_self _, List.filter_subset_self _⟩
theorem ghost_ids {f : Fact} {q} (h : ghostLeaf f = some q) : (∀ i ∈ f.ids, i = q.1 ∨ i ∈ q.2.2) ∧ f.names = [] := by
  cases f <;> simp only [ghostLeaf, Option.some.injEq, reduceCtorEq] at h <;> subst h <;> exact ⟨fun _ => List.mem_cons.1, rfl⟩
theorem pull_sub {α : Type} {i : ℕ} {l : List α} {q : α × List α} (h : pull i l = some q) : q.1 ∈ l ∧ q.2 ⊆ l :=
  ⟨(pull_perm h).mem_iff.2 (by simp), fun _ g => (pull_perm h).mem_iff.2 (by simp [g])⟩

variable (cfg z) in
/-- What the state reads is fixed, and no client's own unless it stands on a side; facts name past coins. -/
structure Tidy : Prop where
  apart : z.ids.Nodup
  own : cfg.own ⊆ z.ids
  base : z.clean cfg (dom :: wts :: cfg.book.base)
  shown : z.clean cfg z.shown
  oracles : z.clean cfg z.oracles
  known : z.clean cfg z.known.ids
  live : ∀ c ∈ z.live, z.clean cfg (ids c.terms)
  facts : ∀ f ∈ z.sure ++ z.lucky, z.clean cfg f.ids ∧ ∀ k ∈ f.names, k.1 < z.now
  sides : ∀ s ∈ z.sides, s.todo.ids ⊆ z.ids ∧ ∀ g ∈ s.goals, g.ids ⊆ z.ids

theorem Tidy.steps (t : Tidy cfg z) (h : Steps cfg z m z') : Tidy cfg z' := by
  have up {is} (g : z.clean cfg is) : z'.clean cfg is := fun i hi => (g i hi).imp_left fun a => h.ids a
  have fresh {i} (a : i ∉ z.ids) (b : i ∈ z'.ids) : i ∈ z'.ids ∧ i ∉ cfg.own := ⟨b, fun c => a (t.own c)⟩
  have cons {i is} (a : i ∉ z.ids) (b : i ∈ z'.ids) (g : z.clean cfg is) : z'.clean cfg (i :: is) := List.forall_mem_cons.2 ⟨fresh a b, up g⟩
  have set {d s s'} (hs : z.sides[d]? = some s) (old : s'.todo.ids ⊆ z.ids) (g : (∀ g ∈ s.goals, g.ids ⊆ z.ids) → ∀ g ∈ s'.goals, g.ids ⊆ z.ids) :
      ∀ s ∈ z.sides.set d s', s.todo.ids ⊆ z.ids ∧ ∀ g ∈ s.goals, g.ids ⊆ z.ids := fun u hu =>
    (List.mem_or_eq_of_mem_set hu).elim (t.sides u) fun e => e ▸ ⟨old, g (t.sides s (List.mem_of_getElem? hs)).2⟩
  have hi := h.ids
  refine ⟨?_, fun _ a => h.ids (t.own a), up t.base, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases h <;> try exact t.apart
    case draw apart new _ _ =>
      simp only [State.ids, List.map_append, List.map_map]
      refine List.Nodup.append apart t.apart fun i a b => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 a; exact (new q hq).1 b
    all_goals exact List.nodup_cons.2 ⟨‹_›, t.apart⟩
  · cases h <;> try exact up t.shown
    case draw new _ _ =>
      refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun q hq => fresh (new q hq).1 ?_, up t.shown⟩
      simp only [State.ids, List.map_append, List.map_map]; exact List.mem_append_left _ (List.mem_map_of_mem hq)
    case define | ghost => dsimp only; split; exacts [cons ‹_› (by simp [State.ids]) t.shown, up t.shown]
    all_goals exact cons ‹_› (by simp [State.ids]) t.shown
  · cases h <;> try exact up t.oracles
    exact cons ‹_› (by simp [State.ids]) t.oracles
  · cases h <;> try exact up t.known
    case forget => exact fun i a => t.known i (Props.ids_sub (Props.without_sub _ _) a)
    case learn clean => exact fun i a => (Props.ids_add.1 a).elim (clean i) (t.known i)
    all_goals refine fun i b => (Props.ids_add.1 b).elim (up t.known i) fun a => ?_
    case prove clean => exact clean i (by simpa [Props.ids] using a)
    case define new clean _ _ => exact cons new (by simp [State.ids]) clean i (by simpa [Props.ids, equal, ids_cons, ids_neg, one, leaf, Head.ids] using a)
    case invert defs _ =>
      refine t.known i (Props.ids_sub (P := ⟨_, []⟩) ⟨defs, nofun⟩ ?_)
      simp only [Props.ids, equal, ids, Term.neg, one, leaf, List.flatMap_cons, List.map_cons, List.flatMap_nil, List.map_nil, List.mem_append] at a ⊢; tauto
    case query new hf _ hM _ _ =>
      refine cons (is := [_, _]) new (by simp [State.ids]) (List.forall_mem_cons.2 ⟨t.shown _ hM, List.forall_mem_singleton.2 (t.oracles _ hf)⟩) i a
    case draw new _ _ =>
      simp only [Props.ids, List.flatMap_nil, List.nil_append, List.mem_flatMap] at a
      obtain ⟨d, ⟨q, hq, hd⟩, a⟩ := a
      obtain rfl : i = q.1 := by revert hd; cases q.2.2 <;> simp [Made.debts, primeDebts] <;> rintro (rfl | rfl) <;> simpa [Debt.ids, exactly, Over.ids, Claim.reads, under, equal, ids, names, one, Term.neg, Head.ids, Head.names, Nat.mul_add_div] using a
      refine fresh (new q hq).1 ?_
      simp only [State.ids, List.map_append, List.map_map]; exact List.mem_append_left _ (List.mem_map_of_mem hq)
  · cases h <;> try exact fun c a => up (t.live c a)
    case born => exact List.forall_mem_cons.2 ⟨by simp [State.clean, ids], t.live⟩
    case invert defs _ =>
      refine List.forall_mem_cons.2 ⟨fun i a => t.known i (Props.ids_sub (P := ⟨_, []⟩) ⟨defs, nofun⟩ ?_), t.live⟩
      simp only [Props.ids, zero, equal, ids, Term.neg, one, leaf, List.flatMap_cons, List.map_cons, List.flatMap_nil, List.map_nil, List.mem_append] at a ⊢; tauto
    case drop hq => intro c a; dsimp only at a; split at a; exacts [t.live c a, t.live c ((pull_sub hq).2 a)]
    case live hq _ clean => refine List.forall_mem_cons.2 ⟨clean, fun c a => ?_⟩; split at a; exacts [t.live c a, t.live c ((pull_sub hq).2 a)]
  · cases h <;> try exact fun c a => (t.facts c a).imp_left up
    case ghost hq new clean =>
      exact List.forall_mem_cons.2 ⟨⟨fun i a => cons new (by simp [State.ids]) clean i (List.mem_cons.2 ((ghost_ids hq).1 i a)), by simp [(ghost_ids hq).2]⟩,
        fun c a => (t.facts c a).imp_left up⟩
    case draw made watch _ _ _ new may _ =>
      have mine {q} (hq : q ∈ made) := fresh (new q hq).1 (by
        simp only [State.ids, List.map_append, List.map_map]; exact List.mem_append_left _ (List.mem_map_of_mem hq))
      have old f a := (t.facts f a).imp up fun b k c => Nat.lt_succ_of_lt (b k c)
      simp only [List.forall_mem_append, List.forall_mem_flatMap] at old ⊢
      refine ⟨⟨forall_drawFacts (fun q hq f a => ?_) fun q hq r hr _ => ⟨List.forall_mem_cons.2 ⟨mine hq, List.forall_mem_singleton.2 (mine hr)⟩, nofun⟩, old.1⟩, fun f a => ?_, old.2⟩
      · have := mine hq
        revert f; cases q.2.2 <;> simp only [Made.facts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, Fact.names, Fact.ids, and_true, and_self] <;>
          exact List.forall_mem_singleton.2 this
      · obtain ⟨err, he⟩ := Option.isSome_iff_exists.1 (may f a)
        refine ⟨fun i b => ((watch_ids he).1 i b).elim (fun c => ?_) (.imp_left fun c => hi c), fun k b => Nat.lt_succ_of_le ((watch_ids he).2 k b)⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 c; exact mine hq
  · cases h <;> try exact fun s a => (t.sides s a).imp (List.Subset.trans · hi) fun b g c => List.Subset.trans (b g c) hi
    case assert hs old =>
      refine set hs old fun a g b => ?_
      dsimp only at b; split at b
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 b
        exact fun i c => (Props.ids_add.1 c).elim (fun c => old (Props.ids_add.2 (.inl c))) fun c => a u hu c
      · exact a g b
    case first => exact fun s a => t.sides s (List.mem_of_mem_take a)
    case choose b common len some old all =>
      refine List.forall_mem_singleton.2 ⟨fun i a => ?_, List.forall_mem_flatMap.2 fun s a => (t.sides s a).2⟩
      simp only [Props.mem_ids, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_dedup, List.mem_map, List.mem_filter] at a
      rcases a with ⟨c, rfl | hc | ⟨q, hq, c, hc, rfl⟩, a⟩ | ⟨d, ⟨s, hs, hd⟩, a⟩
      · exact old (by simpa [mem_ids, one, leaf, Head.ids] using a)
      · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ some
        exact (t.sides s hs).1 (Props.mem_ids.2 (.inl ⟨c, all s hs hc, a⟩))
      · have := List.of_mem_zip hq
        simp only [mem_ids, List.mem_map] at a
        obtain ⟨_, ⟨u, hu, rfl⟩, f, hf, a⟩ := a
        rcases List.mem_cons.1 hf with rfl | hf
        · exact List.mem_singleton.1 a ▸ old this.1
        · exact (t.sides _ this.2).1 (Props.mem_ids.2 (.inl ⟨c, hc.1, mem_ids.2 ⟨u, hu, f, hf, a⟩⟩))
      · exact (t.sides s hs).1 (Props.mem_ids.2 (.inr ⟨d, hd, a⟩))
    all_goals refine set ‹z.sides[_]? = _› ‹_› ?_; exact id
end KL
