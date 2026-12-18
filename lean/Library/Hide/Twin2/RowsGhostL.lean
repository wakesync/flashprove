-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RowsGhostL.lean: the ghost of the salted maker ahead (randomness, all links' draws, all salts and labels by life), the release of each life, the row trees of all lives, twins, and the ghost's law.
About definitions, not programs.
-/
import Hide.Twin2.RelTwin
import Hide.Twin2.DraftTwin
import Hide.Twin2.RowsStart
import Hide.Twin2.LinkValue
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin
variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape) (links : ℕ) (secrets : Secrets) (string : List Bytes) (keys : List HeldKey)

abbrev TreeL : Type := Option ℕ × ℕ × Tr
abbrev GhostL : Type := Twin.Drawn (T.Randomness × (ℕ → later.Fresh)) TreeL (Option ℕ × At)
abbrev NoteL : Type := TreeL → Finset ℕ

variable {later} in
def GhostL.salts (g : GhostL later) (j : Option ℕ) : Salts2 := ofSalts fun κ => g.2.1 ((j, κ.1), κ.2)
variable {later} in
def GhostL.W (g : GhostL later) : Option ℕ → At → Digest
  | none => fun a => g.2.2 (none, a)
  | some n => joinL linkOwn (fun a => g.2.2 (none, a)) fun a => g.2.2 (some n, a)
variable {later} in
def GhostL.Z (g : GhostL later) : Option ℕ → Salts2
  | none => g.salts none
  | some n => joinS linkOwnS (g.salts none) (g.salts (some n))

/-- The protocol and the committers of a life. -/
def relAt (mode : T.Mode) (x : T.Randomness × (ℕ → later.Fresh)) : Option ℕ → Σ P : Protocol T.Weights Safeguard Verdict, P.Committers
  | none => ⟨protocol mode, honest.committers mode secrets x.1⟩
  | some n => ⟨later.after mode, (honest.afterLink later n (x.2 n)).committers mode secrets x.1⟩

def lifeOf (j : Option ℕ) : Tr → Option ℕ
  | .anchor | .seal => none
  | _ => j

def treesL : Finset TreeL :=
  (Finset.range (copiesOf (protocol honest.first)).length ×ˢ insert Tr.anchor (insert Tr.seal ((Finset.Icc 1 (protocol honest.first).model.copies).image Tr.copy))).image (none, ·) ∪
    (Finset.Icc 1 links ×ˢ Finset.range (copiesOf (protocol honest.first)).length ×ˢ Finset.Icc 1 (protocol honest.first).model.copies).image fun x => (some x.1, x.2.1, .copy x.2.2)
def addrL (t : TreeL) (l : Loc) : Option ℕ × At := (t.1, trAddr t.2 l)
def openedL (l : List NoteL) (t : TreeL) : Finset ℕ := l.foldr (fun n acc => n t ∪ acc) ∅
def pubL (l : List NoteL) (t : TreeL) : Option (TreeShape × Finset ℕ) := if t ∈ treesL honest links then some (rowShape (protocol honest.first) t.2, openedL l t) else none
def leavesL (g : GhostL later) (t : TreeL) : Leaves := fun p => (toSalts (g.salts t.1) (t.2, p), relContent _ string (relAt honest later secrets honest.first g.1 t.1).2 (g.W t.1) t.2 p)
/-- **x is the input of an entry of a row tree of some life.** -/
def rowL (g : GhostL later) (x : BitString) : Prop := ∃ t ∈ treesL honest links, ∃ e ∈ (tl fun l => g.2.2 (addrL t l)).log (rowShape (protocol honest.first) t.2) (leavesL honest later secrets string g t), e.2.1 = x
def rowsL (l : List NoteL) (g : GhostL later) : Set BitString :=
  {x | ∃ t ∈ treesL honest links, ∃ e ∈ (tl fun l => g.2.2 (addrL t l)).now (rowShape (protocol honest.first) t.2) (leavesL honest later secrets string g t) (openedL l t), e.2.1 = x}
def noteRel (g : GhostL later) (j : Option ℕ) : NoteL := fun t =>
  if t.1 = none ∧ (t.2.2 = .anchor ∨ t.2.2 = .seal) then relNote _ string (relAt honest later secrets honest.first g.1 j).2 (g.W j) t.2 else ∅

theorem openedL_snoc (n : NoteL) (t) : ∀ l : List NoteL, openedL (l ++ [n]) t = openedL l t ∪ n t
  | [] => by simp [openedL]
  | a :: l => by have := openedL_snoc n t l; simp only [openedL, List.cons_append, List.foldr_cons] at this ⊢; rw [this, Finset.union_assoc]

variable {honest later links secrets string keys}

theorem mem_treesL {t : TreeL} : t ∈ treesL honest links ↔ RowIn (protocol honest.first) t.2 ∧ (t.1 = none ∨ ∃ n ∈ Set.Icc 1 links, t.1 = some n ∧ ∃ c, t.2.2 = .copy c) := by
  obtain ⟨j, s, t⟩ := t
  cases j <;> cases t <;> simp [treesL, RowIn, and_assoc, and_comm, and_left_comm]

theorem pubL_mem {l t y} : y ∈ pubL honest links l t ↔ t ∈ treesL honest links ∧ y = (rowShape (protocol honest.first) t.2, openedL l t) := by unfold pubL; split_ifs with m <;> simp [m, eq_comm]

theorem rel_shape (mode x j) : rowShape (relAt honest later secrets mode x j).1 = rowShape (protocol mode) ∧ (copiesOf (relAt honest later secrets mode x j).1).length = (copiesOf (protocol mode)).length ∧
    (relAt honest later secrets mode x j).1.model.copies = (protocol mode).model.copies := by
  cases j with
  | none => exact ⟨rfl, rfl, rfl⟩
  | some n =>
    refine ⟨funext fun ⟨s, t⟩ => ?_, congrArg List.length (copiesOf_via ..), rfl⟩
    cases t <;> simp only [rowShape, relAt, LinkStrategies.after, anchorShapes_via, copyShape_via]
    cases (protocol mode).safeguard <;> rfl

theorem W_tr (g : GhostL later) (j t l) : g.W j (trAddr t l) = g.2.2 (addrL (lifeOf j t.2, t) l) := by
  obtain ⟨s, t⟩ := t
  cases j <;> cases t <;> first | rfl | exact if_pos trivial | exact if_neg id
theorem Z_tr (g : GhostL later) (j t p) : toSalts (g.Z j) (t, p) = toSalts (g.salts (lifeOf j t.2)) (t, p) := by
  obtain ⟨s, t⟩ := t
  cases j with
  | none => cases t <;> rfl
  | some n => cases t <;> simp only [toSalts, trKey, GhostL.Z, lifeOf] <;> (try split_ifs) <;> rcases s with _ | _ | s <;> simp [saltsFor, joinS, linkOwnS]

/-- The ghosts agree but for row trees' labels and salts that the notes don't show. -/
structure TwL (honest : Honest protocol Secrets Tape Report) (links : ℕ) (l : List NoteL) (g g' : GhostL later) : Prop where
  fst : g'.1 = g.1
  lab : ∀ a, (∀ t ∈ treesL honest links, ∀ y, a = addrL t y → HashCore.Hide.Twin2.Seen (rowShape (protocol honest.first) t.2) (openedL l t) y) → g'.2.2 a = g.2.2 a
  salt : ∀ κ, (κ.1 ∈ treesL honest links → κ.2 ∈ openedL l κ.1) → g'.2.1 κ = g.2.1 κ

variable {l : List NoteL} {g g' : GhostL later}

theorem TwL.symm (h : TwL honest links l g g') : TwL honest links l g' g := ⟨h.fst.symm, fun a z => (h.lab a z).symm, fun a z => (h.salt a z).symm⟩

theorem twL_again {κ} (un : ¬ shownBy addrL (pubL honest links l) κ) (h : again κ g g' ≠ 0) : TwL honest links l g g' := by
  rcases again_cases h with ⟨k, x, rfl, rfl⟩ | ⟨a, d, rfl, rfl⟩
  · simp only [shownBy, not_forall, not_or] at un
    obtain ⟨y, hy, no, -⟩ := un
    obtain ⟨m, rfl⟩ := pubL_mem.1 hy
    exact ⟨rfl, fun _ _ => rfl, fun κ z => dif_neg fun e : κ = k => no (e ▸ z (e ▸ m))⟩
  · obtain ⟨t, y, hy, b, -, rfl, no⟩ := not_not.1 un
    obtain ⟨m, rfl⟩ := pubL_mem.1 hy
    exact ⟨rfl, fun a z => dif_neg fun e => no (z t m b e), fun _ _ => rfl⟩

theorem TwL.rel (h : TwL honest links l g g') (j) : RelTw (relAt honest later secrets honest.first g.1 j).1 (fun t => openedL l (lifeOf j t.2, t)) (g.W j) (g'.W j) (g.Z j) (g'.Z j) := by
  have row : ∀ t ∈ treesL honest links, rowTr t.2.2 := fun t m => by rcases (mem_treesL.1 m).1.2 with e | e | ⟨_, _, _, e⟩ <;> rw [e] <;> trivial
  refine ⟨fun a z => ?_, fun t y _ s => ?_, fun t p z => ?_⟩
  · have := fun j' => h.lab (j', a) fun t m y e => absurd (congrArg Prod.snd e) (z t.2 y (row t m))
    cases j <;> simp only [GhostL.W, joinL, this]
  · rw [W_tr, W_tr]
    refine h.lab _ fun t' _ y' e => ?_
    obtain ⟨a, b⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := trAddr_inj b
    rw [(rel_shape ..).1] at s; exact (show (lifeOf j t'.2.2, t'.2) = t' from Prod.ext a rfl) ▸ s
  · rw [Z_tr, Z_tr]
    obtain ⟨s, t⟩ := t
    simp only [toSalts, GhostL.salts]
    cases e : trKey t p with
    | none => rfl
    | some k =>
      have q := trKey_iff.1 e
      have := h.salt ((lifeOf j t, s, t), p) fun m => z.resolve_left (not_not.2 (row _ m))
      rcases s with _ | _ | s <;> simp [saltsFor, ofSalts, q, this]

theorem shownL_snoc {n : NoteL} {κ} (h : shownBy addrL (pubL honest links l) κ) : shownBy addrL (pubL honest links (l ++ [n])) κ := by
  cases κ with
  | inl k =>
    intro y hy
    obtain ⟨m, rfl⟩ := pubL_mem.1 hy
    exact (h (_, _) (pubL_mem.2 ⟨m, rfl⟩)).imp_left fun a => openedL_snoc .. ▸ Finset.mem_union_left _ a
  | inr a =>
    rintro ⟨t, y, hy, b, m', e, no⟩
    obtain ⟨m, rfl⟩ := pubL_mem.1 hy
    exact h ⟨t, _, pubL_mem.2 ⟨m, rfl⟩, b, m', e, fun z => no (z.mono (openedL_snoc .. ▸ Finset.subset_union_left))⟩

/-- All draws are in their supports. -/
def DrawnL (honest : Honest protocol Secrets Tape Report) (links : ℕ) (x : T.Randomness × (ℕ → later.Fresh)) : Prop := x.1 ∈ (lawOf honest.sample).support ∧ ∀ n ∈ Set.Icc 1 links, lawOf later.draw (x.2 n) ≠ 0

section facts
variable {admits sizes} (small : honest.Small admits sizes) (form : honest.FormLinks later links admits sizes) (starts : honest.Starts secrets string) {x} (drawn : DrawnL (later := later) honest links x)
  {j : Option ℕ} (life : ∀ n, j = some n → n ∈ Set.Icc 1 links)
include small form life

theorem rel_one (mode) : let both mode : Σ P : Protocol T.Weights Safeguard Verdict, P.Committers :=
      ⟨(relAt honest later secrets mode x j).1.commitments, (relAt honest later secrets mode x j).2.model, (relAt honest later secrets mode x j).2.safeguard⟩
    both mode = both honest.first := by
  cases j with
  | none => exact small.oneRelease mode secrets x.1
  | some n => exact (form.after n (life n rfl)).oneRelease mode secrets (x.1, x.2 n)

include starts drawn in
theorem rel_fit (ω) : ∀ held ∈ relBase _ string (relAt honest later secrets honest.first x j).2 ω, Fit (relAt honest later secrets honest.first x j).1 sizes.oracles held ∧ Salted held.anchor ∧ Salted held.sealed := by
  cases j with
  | none =>
    intro held m
    obtain ⟨a, b, b', -, c, d⟩ := (small.offline secrets string _ starts x.1 drawn.1).2 held m
    exact ⟨⟨⟨a.2.1, fun τ => (a.2.2 τ).2.2, b.2.2.2.1⟩, c, d⟩, b, b'⟩
  | some n =>
    intro held m
    have mem : (x.1, x.2 n) ∈ (lawOf (honest.atLink later n).sample).support := by
      refine (congrArg PMF.support (Twin2.run_bind _ _ honest.sample)).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨x.1, drawn.1, ?_⟩
      exact (congrArg PMF.support (Twin2.run_bind _ _ later.draw)).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨x.2 n, drawn.2 n (life n rfl), (PMF.mem_support_pure_iff ..).2 rfl⟩
    obtain ⟨a, b, b', -, c, d⟩ := ((form.after n (life n rfl)).offline secrets string _ starts (x.1, x.2 n) mem).2 held m
    exact ⟨⟨⟨a.2.1, fun τ => (a.2.2 τ).2.2, b.2.2.2.1⟩, c, d⟩, b, b'⟩
end facts

/-! ## The law -/

theorem draws_inner {K X : Type} [Inhabited X] {q : PMF X} {res : X → PMF X} (h : Stable q res) {l : List K} {n : K} (m : n ∈ l) : Stable (draws q l) fun σ => (res (σ n)).map (Function.update σ n) := fun f => by
  refine (draws_stable q m f).trans (Eq.trans ?_ (draws_stable q m _).symm)
  simp only [redraw, tsum_map, Function.update_self, Function.update_idem]
  exact tsum_congr fun σ => congrArg _ (h fun x => f (Function.update σ n x))

def putS (s : ℕ) (k : HeldKey) (σ : Salts2) (x : Bytes) : Salts2 := if s = 0 then (Function.update σ.1 k x, σ.2) else (σ.1, Function.update σ.2 k x)

theorem putS_stable {s k} (m : k ∈ keys) : Stable (saltsLaw keys) fun σ => (lawOf (drawBytes 32)).map (putS s k σ) := by
  unfold putS
  split_ifs
  · have := (draws_stable (lawOf (drawBytes 32)) m).fst (draws (lawOf (drawBytes 32)) keys)
    simp only [redraw, PMF.map_comp, Function.comp_def] at this; exact this
  · have := Stable.snd (draws (lawOf (drawBytes 32)) keys) (draws_stable (lawOf (drawBytes 32)) m)
    simp only [redraw, PMF.map_comp, Function.comp_def] at this; exact this

theorem toSalts_putS {s k} (le : s ≤ 1) (σ x κ) : toSalts (putS s k σ x) κ = if κ = ((s, (keyTr k).1), (keyTr k).2) then x else toSalts σ κ := by
  obtain ⟨⟨s', t⟩, p⟩ := κ
  cases q : trKey t p with
  | none => rw [if_neg fun e => by cases e; rw [trKey_keyTr] at q; cases q]; simp [toSalts, q]
  | some k' =>
    have : (((s', t), p) = ((s, (keyTr k).1), (keyTr k).2)) ↔ s' = s ∧ k' = k := ⟨fun e => by cases e; rw [trKey_keyTr] at q; cases q; exact ⟨rfl, rfl⟩, fun ⟨a, b⟩ => by rw [← b, trKey_iff.1 q, a]⟩
    simp only [toSalts, q, Option.map_some, Option.getD_some, this]
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    all_goals rcases s' with _ | _ | s' <;> by_cases e : k' = k <;> simp [saltsFor, putS, e]

/-- The ghost of the draws. -/
def ghostOf (x : T.Randomness × (ℕ → later.Fresh)) (ω₀ : At → Digest) (ω : ℕ → At → Digest) (σ₀ : Salts2) (σ : ℕ → Salts2) : GhostL later :=
  (x, fun κ => toSalts (κ.1.1.elim σ₀ σ) (κ.1.2, κ.2), fun a => a.1.elim ω₀ ω a.2)

theorem salts_ghostOf (x : T.Randomness × (ℕ → later.Fresh)) (ω₀ ω σ₀ σ j) : (ghostOf x ω₀ ω σ₀ σ).salts j = j.elim σ₀ σ := of_to (j.elim σ₀ σ)

variable (honest later links keys) (S : Finset At) {Y : Type} (pre : PMF Y)

def ghostLawL : PMF (GhostL later × Y) :=
  (both (both (aheadLaw honest later links) pre) (both (labelsLaw links S) (both (saltsLaw keys) (draws (saltsLaw keys) (List.range' 1 links))))).map fun z =>
    (ghostOf z.1.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2, z.1.2)

variable {honest later links keys S pre}

theorem ghostL_label {j a} (life : ∀ n, j = some n → n ∈ Set.Icc 1 links) (m : a ∈ S) : Stable (ghostLawL honest later links keys S pre) fun y => (again (.inr (j, a)) y.1).map (·, y.2) := by
  cases j with
  | none =>
    refine Stable.image (Stable.snd _ (Stable.fst (Stable.fst (labLaw_stable m) _) _)) _ fun z => ?_
    simp only [again, relabel, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun d => Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun ⟨j, b⟩ => ?_))) rfl)
    cases j <;> simp [ghostOf, Function.update]
  | some n =>
    refine Stable.image (Stable.snd _ (Stable.fst (Stable.snd _ (draws_inner (labLaw_stable m) (List.mem_range'_1.2 ⟨(life n rfl).1, by have := (life n rfl).2; omega⟩))) _)) _ fun z => ?_
    simp only [again, relabel, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun d => Prod.ext (Prod.ext rfl (Prod.ext rfl (funext fun ⟨j, b⟩ => ?_))) rfl)
    cases j with
    | none => simp [ghostOf, Function.update]
    | some n' => by_cases e : n' = n <;> simp [ghostOf, Function.update, e]

theorem ghostL_salt {j s k} (life : ∀ n, j = some n → n ∈ Set.Icc 1 links) (le : s ≤ 1) (m : k ∈ keys) :
    Stable (ghostLawL honest later links keys S pre) fun y => (again (.inl ((j, s, (keyTr k).1), (keyTr k).2)) y.1).map (·, y.2) := by
  cases j with
  | none =>
    refine Stable.image (Stable.snd _ (Stable.snd _ (Stable.fst (putS_stable (s := s) m) _))) _ fun z => ?_
    simp only [again, redraw, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun d => Prod.ext (Prod.ext rfl (Prod.ext (funext fun ⟨⟨j, t⟩, p⟩ => ?_) rfl)) rfl)
    cases j <;> simp [ghostOf, Function.update, toSalts_putS le, Prod.ext_iff]
  | some n =>
    refine Stable.image (Stable.snd _ (Stable.snd _ (Stable.snd _ (draws_inner (putS_stable (s := s) m) (List.mem_range'_1.2 ⟨(life n rfl).1, by have := (life n rfl).2; omega⟩))))) _ fun z => ?_
    simp only [again, redraw, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun d => Prod.ext (Prod.ext rfl (Prod.ext (funext fun ⟨⟨j, t⟩, p⟩ => ?_) rfl)) rfl)
    cases j with
    | none => simp [ghostOf, Function.update]
    | some n' => by_cases e : n' = n <;> simp [ghostOf, Function.update, e, toSalts_putS le, Prod.ext_iff]

/-- The salts at the keys are 32 bytes long. -/
def LongL (links : ℕ) (keys : List HeldKey) (g : GhostL later) : Prop := ∀ j, (∀ n, j = some n → n ∈ Set.Icc 1 links) → ∀ s ≤ 1, ∀ k ∈ keys, (g.2.1 ((j, s, (keyTr k).1), (keyTr k).2)).length = 32

theorem ghostL_mass {y} (h : ghostLawL honest later links keys S pre y ≠ 0) : DrawnL honest links y.1.1 ∧ LongL links keys y.1 := by
  obtain ⟨z, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  have range : ∀ n ∈ Set.Icc 1 links, n ∈ List.range' 1 links := fun n a => List.mem_range'_1.2 ⟨a.1, by have := a.2; omega⟩
  have a := both_ne (p := lawOf honest.sample) (q := draws (lawOf later.draw) (List.range' 1 links)) (both_ne (both_ne m).1).1
  have b := both_ne (both_ne (both_ne m).2).2
  refine ⟨⟨a.1, fun n i => Twin.draws_mem (σ := z.1.1.2) (range n i) a.2⟩, fun j life s le k mk => ?_⟩
  have one : ∀ σ, saltsLaw keys σ ≠ 0 → (toSalts σ ((s, (keyTr k).1), (keyTr k).2)).length = 32 := fun σ z =>
    (salts_stable keys _ (List.mem_flatMap.2 ⟨k, mk, by obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
                                                        all_goals simp⟩)).2 _ ((PMF.mem_support_map_iff ..).2 ⟨σ, z, rfl⟩)
  cases j with
  | none => exact one _ b.1
  | some n => exact one (z.2.2.2 n) (Twin.draws_mem (range n (life n rfl)) b.2)

end FlashProve.Compiler.Twin2
