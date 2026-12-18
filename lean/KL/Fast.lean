-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Fast.lean: the kernel's run with maps keyed by id; its yes implies the kernel's. -/
import KL.Plan
import KL.Steps
set_option linter.unusedSectionVars false
namespace KL
open scoped NNRat

/-- A map from numbers: a tree that branches on the key's bits. -/
inductive Dst (α : Type) | nil | node (k : ℕ) (v : α) (l r : Dst α)
namespace Dst
variable {α : Type}
def find (k : ℕ) : Dst α → ℕ → Option α
  | nil, _ => none
  | node k' v l r, b => if k = k' then some v else if b % 2 = 0 then l.find k (b / 2) else r.find k (b / 2)
def place (k : ℕ) (v : α) : Dst α → ℕ → Dst α
  | nil, _ => node k v nil nil
  | node k' v' l r, b => if k = k' then node k v l r else if b % 2 = 0 then node k' v' (l.place k v (b / 2)) r else node k' v' l (r.place k v (b / 2))
def get (t : Dst α) (k : ℕ) : Option α := t.find k k
def put (t : Dst α) (k : ℕ) (v : α) : Dst α := t.place k v k
def has (t : Dst α) (k : ℕ) : Bool := (t.get k).isSome
def load (t : Dst α) (l : List (ℕ × α)) : Dst α := l.foldr (fun q t => t.put q.1 q.2) t
def mark (t : Dst Unit) (l : List ℕ) : Dst Unit := t.load (l.map (·, ()))
theorem find_same (t : Dst α) (k v b) : (t.place k v b).find k b = some v := by
  induction t generalizing b <;> simp only [place] <;> (try split_ifs) <;> simp [find, *]
theorem find_other (t : Dst α) {k k'} (h : k' ≠ k) (v b b') : (t.place k v b).find k' b' = t.find k' b' := by
  induction t generalizing b b' <;> simp only [place] <;> (try split_ifs) <;> simp_all [find]
theorem get_put (t : Dst α) (k v k') : (t.put k v).get k' = if k' = k then some v else t.get k' := by
  split_ifs with h
  · subst h; exact t.find_same ..
  · exact t.find_other h ..
/-- The map answers as the list does. -/
def Is (t : Dst α) (l : List (ℕ × α)) : Prop := ∀ i, t.get i = l.lookup i
def Has (t : Dst α) (l : List ℕ) : Prop := ∀ i, t.has i ↔ i ∈ l
theorem is_nil : (nil : Dst α).Is [] := fun _ => rfl
theorem Is.put {t : Dst α} {l} (h : t.Is l) (k v) : (t.put k v).Is ((k, v) :: l) := fun i => by
  rw [get_put, List.lookup_cons, h i]; by_cases e : i = k <;> simp [e, beq_false_of_ne]
theorem Is.load {t : Dst α} {l} (h : t.Is l) (l') : (t.load l').Is (l' ++ l) := by
  induction l' with | nil => exact h | cons q _ ih => exact ih.put q.1 q.2
theorem has_mark (t : Dst Unit) (l i) : (t.mark l).has i ↔ i ∈ l ∨ t.has i := by
  induction l with
  | nil => simp [mark, load]
  | cons a l ih => simp only [mark, load, has, List.map_cons, List.foldr_cons, get_put, List.mem_cons] at ih ⊢; split_ifs <;> simp [*]
theorem has_marks (l) : (nil.mark l).Has l := fun i => by simp [has_mark]; simp [has, get, find]
end Dst

def Head.key : Head → ℕ | .leaf i | .power i | .tie i => i | .vec k => k.1 + 7 * k.2 | .pow k i | .bit k i => 3 * k.1 + i
def Claim.key (c : Claim) : ℕ := ((c.terms.take 2).foldl (fun h t => (t.fs.take 3).foldl (fun h f => (h * 1000003 + f.1.key * 1009 + (f.2.headD (num 0)).c) % 2147483647) h) c.terms.length)
/-- A set of claims that have terms. -/
abbrev Bag := Dst (List Claim)
namespace Bag
def at' (b : Bag) (c : Claim) : List Claim := (b.get c.key).getD []
def mem (b : Bag) (c : Claim) : Bool := c.terms ≠ [] ∧ c ∈ b.at' c
def add (b : Bag) (l : List Claim) : Bag := l.foldr (fun c b => b.put c.key (c :: b.at' c)) b
def del (b : Bag) (l : List Claim) : Bag := l.foldr (fun c b => b.put c.key ((b.at' c).filter (· ≠ c))) b
theorem mem_add (b : Bag) (l c) : (b.add l).mem c ↔ c.terms ≠ [] ∧ c ∈ l ∨ b.mem c := by
  induction l with
  | nil => simp [add]
  | cons a l ih => simp only [add, mem, at', List.foldr_cons, Dst.get_put, List.mem_cons, decide_eq_true_eq] at ih ⊢; split_ifs <;> grind
def Is (b : Bag) (l : List Claim) : Prop := ∀ c, b.mem c ↔ c.terms ≠ [] ∧ c ∈ l
theorem is_new (l) : (add .nil l).Is l := fun c => by simp [mem_add]; simp [mem, at', Dst.get, Dst.find]
end Bag

/-- A step that asks for the claims beside it one by one. -/
def Step.asked (now : ℕ) (has : Claim → Bool) (live : List Claim) (c : Claim) : Step → Option Claim
  | .use h ps n a => if has h ∧ (h.pending = [] ∧ (∀ k ∈ c.pending, now ≤ k.1) ∨ h.pending = c.pending ∧ ∀ k ∈ c.pending, k ∉ names [a]) ∧ (∀ p ∈ ps, p.2.most ≤ p.1.top) ∧
        (a.fs.all (·.2.all (·.ms.all (·.2.name < n)))) ∧ h.terms.all fun t => t.fs.all (·.2.all (·.ms.all fun m => m.2 ∈ t.bound || (subBy ps m.2).ms.all (·.2.name < n)))
      then some ⟨c.pending, (h.terms.map fun t => a.inside (if n = 0 ∧ ps.isEmpty then t else t.inst ps n)) ++ c.terms⟩ else none
  | .both a b => if a.even ∧ b.even then (a.asked now has live c).bind fun c' => b.asked now has live c' else none
  | x => x.apply now [] live c
theorem Step.asked_ok {now has live beside} (g : ∀ h, has h = true → h ∈ beside) {x : Step} {c c'} (h : x.asked now has live c = some c') : x.apply now beside live c = some c' := by
  induction x generalizing c c' <;> try exact h
  case use u ps n a =>
    have (t : Term) : (if n = 0 ∧ ps.isEmpty then t else t.inst ps n) = t.inst ps n := by
      split; swap; · rfl
      obtain ⟨rfl, e⟩ := ‹_ ∧ _›
      simp [List.isEmpty_iff.1 e, Term.inst, subAll, subBy, show moved 0 = id from rfl, show Aff.sub var = id from funext fun a => by simp [Aff.sub, Aff.val, var]]
    simp only [asked, apply, Option.ite_none_right_eq_some, this] at h ⊢
    obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩ := h
    simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h4 h5
    simp only [Term.mem_free, Term.vars, mem_varsOf, Aff.vars, List.mem_map]
    exact ⟨⟨g _ h1, h2, h3, fun _ ⟨f, a, x, b, m, c, e⟩ => e ▸ h4 f a x b m c, fun t ht _ ⟨⟨f, a, x, b, m, c, e⟩, d⟩ _ ⟨w, hw, e'⟩ => by
      subst e e'; exact (h5 t ht f a x b m c).resolve_left d w hw⟩, h6⟩
  case both a b => 
    simp only [asked, apply, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at h ⊢
    exact h.imp_right (.imp fun _ => .imp a b)
/-- Terms in an array, the first at the end. -/
def take (j : ℕ) (a : Array Term) : Option (Term × Array Term) := if h : j < a.size then let i := a.size - 1 - j; let t := a[i]; some (t, a.eraseIdx i) else none
def give (ts : List Term) (a : Array Term) : Array Term := ts.foldr (fun t a => a.push t) a
theorem take_ok {j a q} (h : take j a = some q) : pull j a.toList.reverse = some (q.1, q.2.toList.reverse) := by
  have key (l : List Term) (j) (h : j < l.length) : pull j l = some (l[j], l.eraseIdx j) := by
    induction l generalizing j with
    | nil => cases h
    | cons x l ih => cases j; exacts [rfl, by rw [pull, ih _ (Nat.lt_of_succ_lt_succ h)]; rfl]
  unfold take at h; split at h <;> cases h
  rw [key _ _ (by simpa)]
  simp only [List.getElem_reverse, Array.length_toList, Array.getElem_toList, Array.toList_eraseIdx, Option.some.injEq, Prod.mk.injEq, true_and]
  rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, List.reverse_append, List.take_reverse, List.drop_reverse, Array.length_toList]
  congr 3 <;> omega
theorem give_ok (ts a) : (give ts a).toList.reverse = ts ++ a.toList.reverse := by induction ts <;> simp_all [give]
def Step.run (now : ℕ) (has : Claim → Bool) (live : List Claim) : Step → List Name → Array Term → Option (List Name × Array Term)
  | .rw j r, p, a => (take j a).bind fun (q, a) => (r.apply q).map fun ts => (p, give ts a)
  | .collect j j', p, a => (take j a).bind fun (u, a) => (take j' a).bind fun (q, a) => if q.bound = u.bound ∧ q.fs.Perm u.fs then
      some (p, if u.coef + q.coef = 0 then a else a.push ⟨u.coef + q.coef, u.bound, u.fs⟩) else none
  | .use h ps n u, p, a => (Step.asked now has live ⟨p, []⟩ (.use h ps n u)).map fun c => (p, give c.terms a)
  | .both x y, p, a => (x.run now has live p a).bind fun (p, a) => y.run now has live p a
  | .pad k t, p, a => if k ∈ p then some (p, give [t.times (coin k 2) 1, t.times (coin k) (-1)] a) else none
  | x, p, a => (x.asked now has live ⟨p, a.toListRev⟩).map fun c => (c.pending, c.terms.toArray.reverse)
def Step.evens : Step → Bool | .both x y => x.evens && y.evens | x => x.even
theorem Step.run_ok {now has live} {x : Step} {p a q} (h : x.run now has live p a = some q) (e : x.evens) : x.asked now has live ⟨p, a.toList.reverse⟩ = some ⟨q.1, q.2.toList.reverse⟩ := by
  induction x generalizing p a q <;> simp only [run, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Array.toListRev_eq] at h
  case rw => obtain ⟨u, x, ts, y, rfl⟩ := h; simp [asked, apply, take_ok x, y, give_ok]
  case collect => obtain ⟨u, x, v, y, w, rfl⟩ := h; simp only [asked, apply, take_ok x, take_ok y, Option.bind_some, if_pos w]; split <;> simp
  case use => obtain ⟨c, x, rfl⟩ := h; obtain ⟨y, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 x; simp only [asked, if_pos y, give_ok, List.append_nil]
  case pad => obtain ⟨x, rfl⟩ := h; simp [asked, apply, x, give_ok]
  case both x y =>
    obtain ⟨u, v, w⟩ := h
    have e := Bool.and_eq_true_iff.1 e
    have even {s : Step} (a : s.evens) : s.even := by cases s <;> first | rfl | exact a
    simp only [asked, even e.1, even e.2, and_self, if_true, x v e.1, Option.bind_some, y w e.2]
  all_goals obtain ⟨c, x, rfl⟩ := h; simpa [give_ok] using x
def Step.ask (now : ℕ) (has : Claim → Bool) (live : List Claim) (c : Claim) : Step → Option Claim
  | .both x y => if (c.terms.drop 24).isEmpty then Step.asked now has live c (.both x y) else if x.evens && y.evens then
      (Step.run now has live (.both x y) c.pending (c.terms.toArray.reverse)).map fun q => ⟨q.1, q.2.toListRev⟩ else none
  | x => x.asked now has live c
theorem Step.ask_ok {now has live beside} (g : ∀ h, has h = true → h ∈ beside) {x : Step} {c c'} (h : x.ask now has live c = some c') : x.apply now beside live c = some c' := by
  refine asked_ok g ?_
  cases x <;> try exact h
  simp only [ask] at h; split_ifs at h with _ e; · exact h
  obtain ⟨q, r, rfl⟩ := Option.map_eq_some_iff.1 h
  simpa [give_ok] using run_ok r e
def asks (now : ℕ) (has : Claim → Bool) (c : Claim) : List Step → Bool
  | [] => c.terms = []
  | y :: ys => (y.ask now has [] c).any (asks now has · ys)
theorem asks_ok {now has beside} (g : ∀ h, has h = true → h ∈ beside) {c why} (h : asks now has c why) : reduces now beside c why := by
  induction why generalizing c with
  | nil => exact h
  | cons y ys ih => obtain ⟨c', a, b⟩ := (Option.any_eq_true ..).1 h; simpa [reduces, Step.ask_ok g a] using ih b

structure Ix where
  fixed : Dst (List ℕ)
  shown : Dst Unit
  known : Bag
structure Ix.Ok (x : Ix) (z : State) : Prop where
  fixed : x.fixed.Is z.fixed
  shown : x.shown.Has z.shown
  known : x.known.Is z.known.claims
  sides : ∀ s ∈ z.sides, s.todo.ids ⊆ z.ids
namespace Ix
variable (x : Ix) (cfg : Config) (z : State)
def of : Ix := ⟨.load .nil z.fixed, .mark .nil z.shown, .add .nil z.known.claims⟩
def after (m : Move) : Ix := let n := m.news.length
  ⟨x.fixed.load (z.fixed.take n), x.shown.mark (z.shown.take n), match m with
    | .query id f M s i r => x.known.add [picked id (leaf M [s, i]) f s i [r]] | .define id ps body => x.known.add [equal (leaf id ps) body] | .prove c _ => x.known.add [c]
    | .learn r => x.known.add ((r.apply cfg.book z.sure).elim [] (·.2.claims)) | .forget P => x.known.del P.claims
    | .invert id _ fs => x.known.add [⟨[], [⟨1, [], leaf id [] :: fs⟩, ⟨-1, [], []⟩]⟩] | _ => x.known⟩
def old (is : List ℕ) : Bool := is.all x.fixed.has
def clean (is : List ℕ) : Bool := x.old is ∧ ∀ i ∈ is, i ∉ cfg.own
def fix (id : ℕ) (shape : List ℕ) (shown : Bool) : Option State :=
  if x.fixed.has id then none else some { z with fixed := (id, shape) :: z.fixed, shown := if shown then id :: z.shown else z.shown }
def side (d : ℕ) (f : Side → Option Side) : Option State := (z.sides[d]?.bind f).map fun s => { z with sides := z.sides.set d s }
def watch (counts : List ℕ) (made : List (ℕ × ℕ × Made)) (f : Fact) : Option ℚ≥0 :=
  watchErr cfg { z with fixed := (f.ids.filter x.fixed.has).map (·, []) } counts made f
def step : Move → Option State
  | .draw work counts made watch => if work ≤ 55 ∧ counts.sum ≤ 2 ^ 60 ∧ (made.map (·.1)).Nodup ∧ (∀ q ∈ made, ¬ x.fixed.has q.1 ∧ q.2.2.fits (counts.getD q.2.1 0)) ∧
        (∀ f ∈ watch, (x.watch cfg z counts made f).isSome) ∧ ∀ c ∈ z.live ++ z.sides.flatMap (·.todo.claims), c.covered z.now counts
      then some { z with
        now := z.now + 1, fixed := (made.map fun q => (q.1, q.2.2.shape)) ++ z.fixed, shown := made.map (·.1) ++ z.shown
        known := ⟨z.known.claims, z.known.debts ++ made.flatMap fun q => q.2.2.debts q.1⟩, sure := drawFacts made ++ z.sure, lucky := watch ++ z.lucky } else none
  | .send id shape => x.fix z id shape true
  | .commit id n rows => if 0 < n ∧ n ≤ 2 ^ 35 ∧ 0 < rows then (x.fix z id [n - 1, rows - 1] false).map fun z' => { z' with oracles := id :: z.oracles } else none
  | .query id f M s i r => if f ∈ z.oracles ∧ x.fixed.get f = some [i.top, r.top] ∧ x.shown.has M ∧ .oneHot M (s.top + 1) (i.top + 1) ∈ z.sure ∧ [s, i, r].Nodup
      then (x.fix z id [s.top, r.top] true).map fun z' => { z' with known := z.known.add ⟨[picked id (leaf M [s, i]) f s i [r]], []⟩ } else none
  | .define id params body => if x.clean cfg (ids body) ∧ closedIn z.now params [] body ∧ params.Nodup
      then (x.fix z id (tops params) ((ids body).all x.shown.has)).map fun z' => { z' with known := z.known.add ⟨[equal (leaf id params) body], []⟩ } else none
  | .ghost f => (ghostLeaf f).bind fun q => if x.clean cfg q.2.2 then (x.fix z q.1 q.2.1 (f.told (·.all x.shown.has)).isSome).map fun z' => { z' with sure := f :: z.sure } else none
  | .assert d P keep => if x.old P.ids then side z d fun s => some ⟨P.add s.todo, if keep then s.goals.map P.add else s.goals⟩ else none
  | .pay d r => (r.apply cfg.book (z.sure ++ z.lucky)).bind fun q => side z d fun s =>
      let rest : Props := ⟨s.todo.claims.filter fun c => c.terms ≠ [] ∧ ¬ x.known.mem c ∧ c ∉ q.2.claims, s.todo.debts.filter (· ∉ q.2.debts ++ z.known.debts)⟩
      if q.1 = {} ∨ q.1.sub (rest.add z.known) then some ⟨rest, s.goals⟩ else none
  | .claim d i y => side z d fun s => (pull i s.todo.claims).bind fun q => (y.ask z.now (fun h => x.known.mem h ∨ h ∈ q.2) z.live q.1).bind fun c =>
      if x.old (ids c.terms) then some ⟨⟨c :: q.2, s.todo.debts⟩, s.goals⟩ else none
  | .merge d i j k => side z d fun s => (pull i s.todo.claims).bind fun a => (pull j a.2).bind fun b => (merge z.now k a.1 b.1).bind fun c =>
      if x.old (ids c.terms) then some ⟨⟨c :: b.2, s.todo.debts⟩, s.goals⟩ else none
  | .learn r => (r.apply cfg.book z.sure).bind fun q => if q.1.sub z.known ∧ x.clean cfg q.2.ids then some { z with known := q.2.add z.known } else none
  | .prove c why => if asks z.now x.known.mem c why ∧ x.clean cfg (ids c.terms) then some { z with known := z.known.add ⟨[c], []⟩ } else none
  | .live i (some y) stay => (pull i z.live).bind fun q => (y.apply z.now z.known.claims z.live q.1).bind fun c =>
      if x.clean cfg (ids c.terms) then some { z with live := c :: if stay then z.live else q.2 } else none
  | .choose b common => (KL.step cfg z (.choose b common)).bind fun z' => if ∀ s ∈ z'.sides, x.old s.todo.ids then some z' else none
  | .trust .. => none
  | m => KL.step cfg z m
end Ix

namespace Programs
variable (S : Programs)
theorem start_ok (b) : (Ix.of (S.start b)).Ok (S.start b) :=
  ⟨by simpa [Ix.of] using Dst.is_nil.load _, Dst.has_marks _, Bag.is_new _, by simp +contextual [start, Props.ids]⟩
end Programs
end KL
