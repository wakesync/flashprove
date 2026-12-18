-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchOneCountLoop.lean: a link for all groups at once is one link for each group in a row. The two runs, side by side. General steps. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.KeyedGRelay
import KL.KeyedGByKeyCore
noncomputable section
set_option autoImplicit false
namespace CommitAndProve.Preprocessing.AtOnce
open Wrap Proof Wraps
open scoped ENNReal Classical
variable {K G Rq Lk Wh P I I' σ : Type}
abbrev Ask (K G Rq : Type) := (K × Option G) × Option Rq
abbrev Given (Lk P : Type) := Lk ⊕ (Option Lk × P)
/-- The groups in their order, and how the links of all groups are laid into one. -/
structure Row (K G Lk Wh : Type) where
  group : K → G
  first : G
  rest : List G
  once : (first :: rest).Nodup
  each : ∀ g, g ∈ first :: rest
  junk : G → Lk
  pack : (G → Lk) → Wh
  unpack : Wh → G → Lk
  inverse : ∀ h, unpack (pack h) = h
variable (X : Row K G Lk Wh)
abbrev Row.all : List G := X.first :: X.rest
def Row.below (name : K × Option G) : G := name.2.getD (X.group name.1)
structure Seen (K G Rq Lk Wh P : Type) where
  out : List ((K × Option Rq) × Given Wh P)
  held : G → Lk
  last : Option Wh
  todo : List G
  key : Option K
def step (s : Seen K G Rq Lk Wh P) : Ask K G Rq × Given Lk P → Seen K G Rq Lk Wh P
  | (((k, some g), none), .inl l) => let held := Function.update s.held g l
    if s.todo.tail = [] then ⟨s.out ++ [((k, none), .inl (X.pack held))], X.junk, some (X.pack held), X.all, none⟩ else ⟨s.out, held, s.last, s.todo.tail, some k⟩
  | (((k, _), some r), .inr π) => { s with out := s.out ++ [((k, some r), .inr (s.last, π.2))] }
  | _ => s
def seen (ss : List (Ask K G Rq × Given Lk P)) : Seen K G Rq Lk Wh P := ss.foldl (step X) ⟨[], X.junk, none, X.all, none⟩
def back (start : I → I') (v : View 256 I (Ask K G Rq) (Given Lk P)) : View 256 I' (K × Option Rq) (Given Wh P) := ⟨start v.ivk, (seen X v.sessions).out, v.trace, v.coins⟩
def up : K × Option Rq → Ask K G Rq
  | (k, none) => ((k, some X.first), none)
  | (k, some r) => ((k, none), some r)
def asker (start : I → I') (Ok : List (Ask K G Rq) → Ask K G Rq → Prop) (Z : View 256 I' (K × Option Rq) (Given Wh P) → Option (K × Option Rq)) (v : View 256 I (Ask K G Rq) (Given Lk P)) : Option (Ask K G Rq) :=
  let s := seen X v.sessions
  (s.key.elim ((Z (back X start v)).map (up X)) fun k => s.todo.head?.map fun g => ((k, some g), none)).filter fun x => Ok (v.sessions.map (·.1)) x
def more (next : (G → Lk) → AdvVerifier 256 (Ask K G Rq) (Given Lk P)) : List G → (G → Lk) → AdvVerifier 256 (Ask K G Rq) (Given Lk P)
  | [], held => next held
  | g :: rest, held => .request fun _ π => π.elim (fun l => more next rest (Function.update held g l)) fun _ => .halt
def down : AdvVerifier 256 (K × Option Rq) (Given Wh P) → Option Wh → AdvVerifier 256 (Ask K G Rq) (Given Lk P)
  | .halt, _ => .halt
  | .query q k, last => .query q fun r => down (k r) last
  | .sample m k, last => .sample m fun r => down (k r) last
  | .request k, last => .request fun x π => x.2.elim
      (π.elim (fun l => more (fun held => down (k (x.1.1, none) (.inl (X.pack held))) (some (X.pack held))) X.rest (Function.update X.junk X.first l)) fun _ => .halt)
      fun r => π.elim (fun _ => .halt) fun π => down (k (x.1.1, some r) (.inr (last, π.2))) last
theorem more_bound {next : (G → Lk) → AdvVerifier 256 (Ask K G Rq) (Given Lk P)} {t} (k : ∀ h, (next h).QueryBound t) : ∀ todo held, (more next todo held).QueryBound t
  | [], _ => k _
  | _ :: rest, _ => bound_request.2 fun | _, .inl _ => more_bound k rest _ | _, .inr _ => bound_halt _
theorem down_bound (U : AdvVerifier 256 (K × Option Rq) (Given Wh P)) : ∀ last t, U.QueryBound t → (down X U last).QueryBound t := by
  induction U with
  | halt => exact fun _ _ _ => bound_halt _
  | query q k ih => exact fun last => fun | 0, h => h.elim | t + 1, h => fun r => ih r last t (h r)
  | sample m k ih => exact fun last t h => bound_sample.2 fun r => ih r last t (bound_sample.1 h r)
  | request k ih => exact fun last t h => bound_request.2 fun
    | (_, none), .inl _ => more_bound (fun _ => ih _ _ _ t (bound_request.1 h ..)) _ _
    | (_, none), .inr _ | (_, some _), .inl _ => bound_halt _
    | (_, some _), .inr _ => ih _ _ _ t (bound_request.1 h ..)
/-- One link for each group, in a row. -/
def renewAll (renew : G → σ → PMF (Lk × σ)) : List G → (G → Lk) → σ → PMF ((G → Lk) × σ)
  | [], held, s => .pure (held, s)
  | g :: rest, held, s => (renew g s).bind fun o => renewAll renew rest (Function.update held g o.1) o.2
/-- Both worlds run on one core. -/
structure Cores (W : World (Ask K G Rq) (Given Lk P)) (W' : World (K × Option Rq) (Given Wh P)) (σ : Type) where
  low : (G → List Lk) → σ → W.State
  high : Option Wh → ℕ → σ → W'.State
  answer : σ → RandomOracleDomain → PMF (Digest 256 × σ)
  prove : σ → K × Rq → PMF (P × σ)
  renew : ℕ → G → σ → PMF (Lk × σ)
  a : ∀ ls s q, W.answer (low ls s) q = (answer s q).map fun o => (o.1, low ls o.2)
  a' : ∀ w n s q, W'.answer (high w n s) q = (answer s q).map fun o => (o.1, high w n o.2)
  p : ∀ ls s k r, W.prove (low ls s) ((k, none), some r) = (prove s (k, r)).map fun o => (.inr ((ls (X.group k)).head?, o.1), low ls o.2)
  p' : ∀ w n s k r, W'.prove (high w n s) (k, some r) = (prove s (k, r)).map fun o => (.inr (w, o.1), high w n o.2)
  l : ∀ ls s k g, W.prove (low ls s) ((k, some g), none) = (renew (ls g).length g s).map fun o => (.inl o.1, low (Function.update ls g (o.1 :: ls g)) o.2)
  l' : ∀ w n s k, W'.prove (high w n s) (k, none) = (renewAll (renew n) X.all X.junk s).map fun o => (.inl (X.pack o.1), high (some (X.pack o.1)) (n + 1) o.2)
/-- What passes below passes above. -/
structure Passing (K G Rq Lk Wh P : Type) (X : Row K G Lk Wh) where
  Low : Ask K G Rq × Given Lk P → Prop
  High : (K × Option Rq) × Given Wh P → Prop
  Link : G → Lk → Prop
  one : ∀ k g l, Low (((k, some g), none), .inl l) → Link g l
  all : ∀ k w, (∀ g, Link g (X.unpack w g)) → High ((k, none), .inl w)
  on : ∀ k r last π, Low (((k, none), some r), .inr (last.map (X.unpack · (X.group k)), π)) → (∀ w ∈ last, ∀ g, Link g (X.unpack w g)) → High ((k, some r), .inr (last, π))
variable {X} (Y : Passing K G Rq Lk Wh P X)
abbrev under (g : G) (ss : List (Ask K G Rq × Given Lk P)) : List (Ask K G Rq) := (ss.map (·.1)).filter (X.below ·.1 = g)
abbrev tail {α β : Type} (l : List (α × Option β)) : ℕ := (l.reverse.takeWhile (·.2.isSome)).length
structure At (ss : List (Ask K G Rq × Given Lk P)) (ls : G → List Lk) (out last) (key : Option K) (done todo : List G) (held : G → Lk) : Prop where
  seen : seen X ss = ⟨out, held, last, todo, key⟩
  split : X.all = done ++ todo
  len : ss.length ≤ out.length * X.all.length + done.length
  count : ∀ g, (ls g).length = (out.map (·.1)).countP (·.2.isNone) + if g ∈ done then 1 else 0
  count' : ∀ g, (under (X := X) g ss).countP (·.2.isNone) = (ls g).length
  run : ∀ g, tail (under (X := X) g ss) ≤ if g ∈ done then 0 else tail (out.map (·.1))
  head : ∀ g, (ls g).head? = if g ∈ done then some (held g) else last.map (X.unpack · g)
  pass : (∀ x ∈ ss, Y.Low x) → (∀ y ∈ out, Y.High y) ∧ (∀ w ∈ last, ∀ g, Y.Link g (X.unpack w g)) ∧ ∀ g ∈ done, Y.Link g (held g)
variable {Y}
theorem At.begin : At Y [] (fun _ => []) [] none none [] X.all X.junk := ⟨rfl, rfl, by simp, by simp, by simp, by simp [tail, under], by simp, by simp⟩
variable {ss : List (Ask K G Rq × Given Lk P)} {ls out last key done todo held}
theorem At.proof (a : At Y ss ls out last none [] X.all held) (k r π) :
    At Y (ss ++ [(((k, none), some r), .inr ((ls (X.group k)).head?, π))]) ls (out ++ [((k, some r), .inr (last, π))]) last none [] X.all held := by
  refine ⟨by rw [AtOnce.seen, List.foldl_append, ← AtOnce.seen, a.seen]; rfl, rfl, ?_, fun g => ?_, fun g => ?_, fun g => ?_, a.head, fun low => ?_⟩
  · have := a.len; simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_mul] at this ⊢; omega
  · simpa using a.count g
  · rw [← a.count' g]; simp only [under, List.map_append, List.filter_append, List.countP_append, List.map_cons, List.map_nil, List.filter_cons]; split <;> simp
  · have := a.run g; simp only [under, tail, List.map_append, List.filter_append, List.map_cons, List.map_nil, List.filter_cons] at this ⊢; split <;> simp at this ⊢ <;> omega
  · obtain ⟨u, v, w⟩ := a.pass fun x m => low x (List.mem_append_left _ m)
    refine ⟨List.forall_mem_append.2 ⟨u, List.forall_mem_singleton.2 (Y.on k r last π ?_ v)⟩, v, w⟩
    have := low _ (List.mem_append_right _ (.head _)); rwa [a.head, if_neg nofun] at this
theorem At.fresh {g rest} (a : At Y ss ls out last key done (g :: rest) held) : g ∉ done := fun m => by
  have := X.once; rw [show X.first :: X.rest = _ from a.split] at this
  exact (List.nodup_append.1 this).2.2 g m g (.head _) rfl
theorem At.link {g rest} (a : At Y ss ls out last key done (g :: rest) held) (k l) : let ss' := ss ++ [(((k, some g), none), .inl l)]; let ls' := Function.update ls g (l :: ls g); let held' := Function.update held g l
    (rest ≠ [] → At Y ss' ls' out last (some k) (done ++ [g]) rest held') ∧
    (rest = [] → At Y ss' ls' (out ++ [((k, none), .inl (X.pack held'))]) (some (X.pack held')) none [] X.all X.junk) := by
  intro ss' ls' held'
  have fresh := a.fresh
  have e : AtOnce.seen X ss' = step X ⟨out, held, last, g :: rest, key⟩ (((k, some g), none), .inl l) := by rw [AtOnce.seen, List.foldl_append, ← AtOnce.seen, a.seen]; rfl
  have c j : (ls' j).length = (out.map (·.1)).countP (·.2.isNone) + if j ∈ done ++ [g] then 1 else 0 := by
    have := a.count j
    by_cases s : j = g
    · subst s; simp [ls', this, fresh]
    · simp [ls', this, s]
  have c' j : (under (X := X) j ss').countP (·.2.isNone) = (ls' j).length := by
    have := a.count' j
    by_cases s : j = g
    · subst s; simpa [ls', ss', under, Row.below, List.filter_append] using this
    · simpa [ls', ss', under, Row.below, List.filter_append, s, Ne.symm s] using this
  have r j : tail (under (X := X) j ss') ≤ if j ∈ done ++ [g] then 0 else tail (out.map (·.1)) := by
    have := a.run j
    by_cases s : j = g
    · subst s; simp [ss', under, tail, Row.below, List.filter_append]
    · simpa [ss', under, tail, Row.below, List.filter_append, s, Ne.symm s] using this
  have h j : (ls' j).head? = if j ∈ done ++ [g] then some (held' j) else last.map (X.unpack · j) := by
    have := a.head j
    by_cases s : j = g
    · subst s; simp [ls', held']
    · simp [ls', held', this, s]
  have p (low : ∀ x ∈ ss', Y.Low x) : (∀ y ∈ out, Y.High y) ∧ (∀ w ∈ last, ∀ g, Y.Link g (X.unpack w g)) ∧ ∀ j ∈ done ++ [g], Y.Link j (held' j) := by
    obtain ⟨u, v, w⟩ := a.pass fun x m => low x (List.mem_append_left _ m)
    refine ⟨u, v, fun j m => ?_⟩
    by_cases s : j = g
    · subst s; simpa [held'] using Y.one k j l (low _ (List.mem_append_right _ (.head _)))
    · simpa [held', s] using w j (by simpa [s] using m)
  have n : ss'.length ≤ out.length * X.all.length + (done ++ [g]).length := by have := a.len; simp only [ss', List.length_append, List.length_cons, List.length_nil] at this ⊢; omega
  refine ⟨fun some => ⟨e.trans (if_neg some), by simp [a.split], n, c, c', r, h, p⟩, ?_⟩
  rintro rfl
  have all j : j ∈ done ++ [g] := a.split ▸ X.each j
  refine ⟨e.trans (by simp [step, held']), rfl, ?_, fun j => ?_, c', fun j => ((r j).trans_eq (if_pos (all j))).trans zero_le, fun j => ?_, fun low => ?_⟩
  · rw [← a.split] at n; simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_mul] at n ⊢; omega
  · simpa [all j] using c j
  · simpa [all j, X.inverse] using h j
  · obtain ⟨u, -, w⟩ := p low
    have k' j : Y.Link j (X.unpack (X.pack held') j) := X.inverse _ ▸ w j (all j)
    exact ⟨List.forall_mem_append.2 ⟨u, List.forall_mem_singleton.2 (Y.all _ _ k')⟩, by rintro _ ⟨⟩; exact k', nofun⟩
theorem At.allows {g rest k links N turns} (a : At Y ss ls out last key done (g :: rest) held) (fair : renewing links N turns (out.map (·.1)) (k, none)) :
    byGroup X.below (turns * X.all.length) (fun _ => renewing links N (turns * X.all.length)) (ss.map (·.1)) ((k, some g), none) := by
  have n := a.len; have s := congrArg List.length a.split; have c := a.count g; have c' := a.count' g; have f := fair.1
  rw [if_neg a.fresh] at c
  have lt : ss.length < turns * X.all.length := by
    have := Nat.mul_le_mul_right X.all.length (show out.length + 1 ≤ turns by simpa using f)
    simp only [List.length_append, List.length_cons, Nat.add_mul] at this s n ⊢; omega
  exact ⟨by simpa using lt, (List.length_filter_le ..).trans_lt (by simpa using lt), (c'.trans c).trans_lt fair.2⟩
theorem At.allows' {k r links N turns} (a : At Y ss ls out last none [] X.all held) (fair : renewing links N turns (out.map (·.1)) (k, some r)) :
    byGroup X.below (turns * X.all.length) (fun _ => renewing links N (turns * X.all.length)) (ss.map (·.1)) ((k, none), some r) := by
  have n := a.len; have f := fair.1
  have lt : ss.length < turns * X.all.length := by
    have := Nat.mul_le_mul_right X.all.length (show out.length + 1 ≤ turns by simpa using f)
    simp only [List.length_nil, List.length_cons, Nat.add_mul] at this n ⊢; omega
  exact ⟨by simpa using lt, (List.length_filter_le ..).trans_lt (by simpa using lt), (a.run (X.group k)).trans_lt fair.2⟩
variable {W : World (Ask K G Rq) (Given Lk P)} {W' : World (K × Option Rq) (Given Wh P)} (C : Cores X W W' σ) (start : I → I') {Right : K → Rq → Prop} {links N turns : ℕ}
  {Z : View 256 I' (K × Option Rq) (Given Wh P) → Option (K × Option Rq)} (fair : ∀ v x, Z v = some x → (∀ r ∈ x.2, Right x.1 r) ∧ renewing links N turns (v.sessions.map (·.1)) x)
variable (X Right links N turns) in
def Ok (served : List (Ask K G Rq)) (x : Ask K G Rq) : Prop := (∀ r ∈ x.2, Right x.1.1 r ∧ x.1.2 = none) ∧ byGroup X.below (turns * X.all.length) (fun _ => renewing links N (turns * X.all.length)) served x
variable (Y) in
/-- The run above is the run below, read back; and what passes below passes above. -/
def Matches (i : I) (high : PMF (View 256 I' (K × Option Rq) (Given Wh P))) (low : PMF (View 256 I (Ask K G Rq) (Given Lk P))) : Prop :=
  high = low.map (back X start) ∧ ∀ w ∈ low.support, w.ivk = i ∧ ((∀ x ∈ w.sessions, Y.Low x) → ∀ y ∈ (back X start w).sessions, Y.High y)
variable {start} {i : I}
theorem Matches.bind {γ} (p : PMF γ) {f g} (h : ∀ a, Matches Y start i (f a) (g a)) : Matches Y start i (p.bind f) (p.bind g) :=
  ⟨by rw [PMF.map_bind]; exact congrArg _ (funext fun a => (h a).1), fun w m => let ⟨a, _, y⟩ := (PMF.mem_support_bind_iff ..).1 m; (h a).2 w y⟩
theorem Matches.stop (a : At Y ss ls out last key done todo held) (tr cs) : Matches Y start i (.pure ⟨start i, out, tr, cs⟩) (.pure ⟨i, ss, tr, cs⟩) := by
  refine ⟨by rw [PMF.pure_map, back, a.seen], fun w m => ?_⟩
  cases (PMF.mem_support_pure_iff ..).1 m; exact ⟨rfl, fun low => by simp only [back, a.seen]; exact (a.pass low).1⟩
theorem block {k tr cs next} {F : (G → Lk) → σ → PMF (View 256 I' (K × Option Rq) (Given Wh P))} (may : renewing links N turns (out.map (·.1)) (k, none)) (after : ∀ ss ls held s, At Y ss ls (out ++ [((k, none), .inl (X.pack held))]) (some (X.pack held)) none [] X.all X.junk →
      Matches Y start i (F held s) (loop W (asker X start (Ok X Right links N turns) Z) (next held) ⟨i, ss, tr, cs⟩ (C.low ls s))) :
    ∀ rest g done ss ls key held, At Y ss ls out last key done (g :: rest) held → ∀ l s, let held' := Function.update held g l
      Matches Y start i ((renewAll (C.renew ((out.map (·.1)).countP (·.2.isNone))) rest held' s).bind fun o => F o.1 o.2)
        (loop W (asker X start (Ok X Right links N turns) Z) (more next rest held') ⟨i, ss ++ [(((k, some g), none), .inl l)], tr, cs⟩ (C.low (Function.update ls g (l :: ls g)) s))
  | [], g, done, ss, ls, key, held, a, l, s => by simpa only [renewAll, more, PMF.pure_bind] using after _ _ _ s ((a.link k l).2 rfl)
  | g' :: rest, g, done, ss, ls, key, held, a, l, s => by
    have b := (a.link k l).1 nofun
    intro held'
    have e : asker X start (Ok X Right links N turns) Z ⟨i, ss ++ [(((k, some g), none), .inl l)], tr, cs⟩ = some ((k, some g'), none) := by
      simp only [asker, b.seen, Option.elim_some, List.head?_cons, Option.map_some]; exact Option.filter_some_pos (decide_eq_true ⟨nofun, b.allows may⟩)
    simp only [renewAll, more, loop, e, C.l, PMF.bind_map, PMF.bind_bind, Function.comp_def, Sum.elim_inl, b.count g', if_neg b.fresh, Nat.add_zero]
    exact .bind _ fun o => block may after rest g' _ _ _ _ _ b o.1 o.2
include fair in
theorem loop_back (U : AdvVerifier 256 (K × Option Rq) (Given Wh P)) : ∀ ss ls out last tr cs s, At Y ss ls out last none [] X.all X.junk →
    Matches Y start i (loop W' Z U ⟨start i, out, tr, cs⟩ (C.high last ((out.map (·.1)).countP (·.2.isNone)) s)) (loop W (asker X start (Ok X Right links N turns) Z) (down X U last) ⟨i, ss, tr, cs⟩ (C.low ls s)) := by
  induction U with
  | halt => exact fun _ _ _ _ _ _ _ a => .stop a ..
  | query q k ih =>
    intro ss ls out last tr cs s a; simp only [down, loop, C.a, C.a', PMF.bind_map, Function.comp_def]
    exact .bind _ fun o => ih o.1 ss ls out last _ cs o.2 a
  | sample m k ih => intro ss ls out last tr cs s a; simp only [down, loop]; exact .bind _ fun o => ih o ss ls out last tr _ s a
  | request k ih =>
    intro ss ls out last tr cs s a
    have e : asker X start (Ok X Right links N turns) Z ⟨i, ss, tr, cs⟩ = (Z ⟨start i, out, tr, cs⟩).map (up X) := by
      simp only [asker, a.seen, back, Option.elim_none]
      rcases z : Z ⟨start i, out, tr, cs⟩ with _ | ⟨key, _ | r⟩; · rfl
      · exact Option.filter_some_pos (decide_eq_true ⟨nofun, a.allows (fair _ _ z).2⟩)
      · exact Option.filter_some_pos (decide_eq_true ⟨fun r m => ⟨(fair _ _ z).1 r m, rfl⟩, a.allows' (fair _ _ z).2⟩)
    simp only [down, loop, e]
    rcases z : Z ⟨start i, out, tr, cs⟩ with _ | ⟨key, _ | r⟩; · exact .stop a ..
    · simp only [Option.map_some, up, C.l, C.l', PMF.bind_map, Function.comp_def, Option.elim_none, Sum.elim_inl, renewAll, PMF.bind_bind, PMF.map_bind, a.count X.first, List.not_mem_nil, if_false, Nat.add_zero]
      refine .bind _ fun o => ?_
      refine block C (F := fun held s => loop W' Z (k (key, none) (.inl (X.pack held))) ⟨start i, out ++ [((key, none), .inl (X.pack held))], tr, cs⟩ (C.high (some (X.pack held)) ((out.map (·.1)).countP (·.2.isNone) + 1) s)) (fair _ _ z).2 (fun ss ls held s b => ?_) _ _ _ _ _ _ _ a o.1 o.2
      simpa using ih (key, none) (.inl (X.pack held)) ss ls _ _ tr cs s b
    · simp only [Option.map_some, up, C.p, C.p', PMF.bind_map, Function.comp_def, Option.elim_some, Sum.elim_inr]
      refine .bind _ fun o => ?_
      simpa using ih (key, some r) (.inr (last, o.1)) _ ls _ last tr cs o.2 (a.proof key r o.1)
end CommitAndProve.Preprocessing.AtOnce
