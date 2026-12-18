-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The view that a prover gives, and what its plan needs. -/
import Prover.Plan
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
local notation "F" => ZMod prime
local notation "Values" => List ℕ → ZMod prime
section
variable (covers : List (ℕ × Covered))
def maskedIn : List ℕ := covers.filterMap fun | (id, .masked) => some id | _ => none
def answersIn : List (ℕ × ℕ × ℕ) := covers.filterMap fun | (id, .answers f z) => some (id, f, z) | _ => none
def veilsIn : List (ℕ × Veil) := covers.filterMap fun | (f, .oracle v) => some (f, v) | _ => none
/-- Late messages are lists in G, or modulo one of few drawn primes. -/
def Lately (ms : List Move) : Prop := (primesIn covers).length ≤ 2 ^ 12 ∧ ∀ q ∈ lateIn covers,
  (width q.1 ≠ 16 → q.2 = dom ∧ ∃ n, .send q.1 [n, 1] ∈ ms) ∧
  (width q.1 = 16 → (∃ n, .send q.1 [n] ∈ ms) ∧ q.2 ∈ drawn ms ∧ ∀ x ∈ madeIn ms, x.1 = q.2 → x.2.2 = .prime)
theorem mem_late {covers id q} : (id, q) ∈ lateIn covers ↔ (id, .late q) ∈ covers :=
  List.mem_filterMap.trans ⟨fun ⟨⟨_, m⟩, a, b⟩ => by cases m <;> cases b; exact a, fun a => ⟨_, a, rfl⟩⟩
def lateItem (id q i : ℕ) : Item := if width id = 16 then .residue id i q 352 else .pair id i
theorem at_lateItem {id q i} : lateSeen (lateItem id q i) = some (id, i) := by unfold lateItem; split <;> rfl
def itemsOf : Move → List Item
  | .send id shape => if id ∉ maskedIn covers then ((lateIn covers).lookup id).elim [] fun q =>
      (List.range (shape.headD 0 + 1)).map (lateItem id q) else if width id = 16 then [.value id] else (List.range (shape.headD 0 + 1)).map (.entry id)
  | .commit f _ rows => ((veilsIn covers).lookup f).toList.flatMap fun v => if width f ≠ 16 then
      [.rows f (if rows = 16 then 1 else 0) rows (if rows = 16 then v.tails else v.tails - 2)] else
      ([(0, v.uniform.1), (v.uniform.2, rows - v.uniform.2)].filter (0 < ·.2)).map fun q => .rows f q.1 q.2 v.tails
  | _ => []
/-- Items, answers and sizes; first has the items of the kept words. -/
def viewOf (first : List Item) (ms : List Move) : View where
  items := first ++ ms.flatMap (itemsOf covers)
  answers := answersIn covers
  solve := []
  maskCheck := ([], [])
  maskWhy := []
  more := (veilsIn covers).map fun q => (q.1, q.2.points - if width q.1 = 16 then 2 else 1)
  skips := (veilsIn covers).map fun q => (q.1, q.2.skip)
end
namespace Rig
variable (R : Rig)
theorem hid_second {σ} : (R.hid σ).second ↔ R.second := by cases e : R.second <;> simp [Hid.second, hid, Cell.ok, e]
variable (say : ℕ → Scene → Hid → Values) (rule : Scene → Prop)
/-- The points of the first word are themselves if and only if the rule holds. -/
def ruling : How := .body (anyAxes [1]) [] <| anyTerms (R.ken R.P.moves) (anyAxes [1]) fun σ ρ l => σ givenZ l + if rule (R.scene σ ρ) then 0 else 1
def firstItems : List Item := (R.P.kept.filter (0 < ·.tails)).map fun w => .rows w.id 0 w.rows w.tails
/-- **The view.** -/
def view (maskCheck : List Var × List KL.Term) : View :=
  { viewOf R.P.covers R.firstItems R.P.moves with solve := [.made givenZ (R.ruling rule)], maskCheck }

/-- The program runs and shows all that it defines. -/
structure Ok : Prop where
  prime : R.cfg.p = prime
  left : ∃ goal checks, R.start.left = trusting R.P.moves goal checks
  plain : R.P.moves.all (·.plain)
  ran : run R.cfg R.start.left R.start.z = some R.fin
  final : R.fin.final R.cfg ∧ ∀ c ∈ R.fin.checks, ids c.terms ⊆ R.fin.ids
  tidy : Tidy R.cfg R.start.z
  now : R.start.z.now = 0
  play : R.P.start = R.start.z.shown ∧ R.P.own = R.cfg.own ∧ R.P.shared = R.fin.checks.filter (·.shared R.cfg) ∧
    R.P.reads = R.fin.checks.filter (!·.shared R.cfg)
  shown : R.shownAt R.P.moves ⊆ R.fin.shown
  points : (dom, [2 ^ 35 - 1]) ∈ R.start.z.fixed ∧ (givenZ, [1]) ∈ R.start.z.fixed ∧ [dom, givenZ] ⊆ R.P.start ∧ givenZ ∉ R.cfg.book.base
  base : R.cfg.book.base ⊆ R.P.start
  cool : ∀ M t n, .oneHot M t n ∉ R.start.z.sure
  few : ∀ id g, .ghost (.is id g) ∈ R.P.moves → Few g.val
  plainly : ∀ d ∈ drawsOf R.P.moves, ∀ q ∈ d.2, ¬q.2.2 matches .matrix ..
  small : ∀ i ∈ R.fin.ids ++ R.start.made.map (·.1) ++ R.wit.map (·.1), i < 2 ^ 44 ∨ i % 8 = 0
  made : (R.start.made.map (·.1)).Nodup ∧ (R.wit.map (·.1)).Nodup ∧ ∀ q ∈ R.start.made, (¬q.2 matches .scalars ..) ∧ ∀ m ∈ R.P.moves, q.1 ∉ m.news
  dep : (∀ i ∈ R.P.start ++ R.start.z.oracles ++ R.tails.map (·.2.1), i ∈ R.start.dep.map (·.1)) ∧ ∀ q ∈ R.held, (q.1, 0) ∈ R.start.dep
  special : ∀ a id shape b, R.P.moves = a ++ .send id shape :: b → ((R.special.lookup id).isSome ↔ ∃ w ∈ R.P.kept, ∃ z, (id, .answers w.id z) ∈ R.P.covers) ∧
    ∀ how ∈ R.special.lookup id, width id = 16 ∧ how.shape = some shape ∧ (how matches .body .. | .eval ..) ∧ (∀ now slots size, how.ok now slots size) ∧
      ∀ i ∈ how.reads, i ∈ R.shownAt a ++ R.start.dep.map (·.1)
  unspecial : ∀ f n rows, .commit f n rows ∈ R.P.moves → R.special.lookup f = none ∧ ∀ w ∈ R.P.kept, w.id ≠ f
  late : Lately R.P.covers R.P.moves
theorem Ok.again {R : Rig} (ok : R.Ok) (b) : (R.again b).Ok := { ok with }
/-- The public side of a run. -/
structure Open (G : Ground prime) (σ : Leaves F) (ρ : Coins F) : Prop where
  domain : σ dom = domLeaf G
  drew : ∀ r, ∀ d ∈ (drawsOf R.P.moves)[r]?, Drew G σ ρ (r, d)
  defined : ∀ id ps ts, .define id ps ts ∈ R.P.moves → σ id = bodyVal σ ρ ps [] ts
  ghosts : ∀ id g, .ghost (.is id g) ∈ R.P.moves → σ id = g.val σ
  sent : ∀ id shape, .send id shape ∈ R.P.moves → clip shape (σ id) = σ id
  opened : ∀ id f M s i r, .query id f M s i r ∈ R.P.moves → clip [s.top, r.top] (σ id) = σ id
/-- And the secret side. -/
structure Shut (G : Ground prime) (σ : Leaves F) (ρ : Coins F) : Prop where
  made : ∀ a m b id shape, R.P.moves = a ++ m :: b → m.takes = some (id, some shape) → R.special.lookup id = none → ∀ q ∈ R.owns say a m, σ q.1 = q.2.val 0 0 σ ρ
  opened : ∀ id f M s i r, .query id f M s i r ∈ R.P.moves → σ id = clip [s.top, r.top] fun l => σ f (placeOf (σ M) (i.top + 1) (l.headD 0) :: l.tail)
  words : ∀ f ∈ R.start.z.oracles, ∃ w ∈ R.P.kept.find? (·.id = f), ∀ s, (f, s) ∈ R.start.z.fixed → ∀ l, In l s → σ f l = w.word (R.hid σ) G l
  answers : ∀ w ∈ R.P.kept, ∀ id z, (id, .answers w.id z) ∈ R.P.covers → clip [1, w.rows - 1] ((R.scene σ ρ).τ id) = w.answers (R.hid σ) ((R.scene σ ρ).τ z)
/-- The mind behind all moves. -/
structure Walked (h : KL.Mind) : Prop where
  (z : h.z = R.fin) (left : h.left = [])
  apart : (h.made.map (·.1)).Nodup
  made : R.start.made ++ R.firsts ⊆ h.made ∧ ∀ a m b, R.P.moves = a ++ m :: b → R.owns say a m ⊆ h.made
  dep : R.start.dep ⊆ h.dep
  facts : R.start.facts ⊆ h.facts ∧ ∀ m ∈ R.P.moves, m.facts ⊆ h.facts
  draws : ∀ r, ∀ d ∈ (drawsOf R.P.moves)[r]?, (r, d) ∈ h.draws
  all : R.start.all.sub h.all
  defined : ∀ id ps ts, .define id ps ts ∈ R.P.moves → equal (leaf id ps) ts ∈ h.all.claims
  opened : ∀ id f M s i r, .query id f M s i r ∈ R.P.moves → picked id (leaf M [s, i]) f s i [r] ∈ h.all.claims ∧ .oneHot M (s.top + 1) (i.top + 1) ∈ h.facts
  hoped : R.flags ⊆ h.made ∧ R.primes.map raised ⊆ h.all.debts
end Rig
end Readable.Direct
