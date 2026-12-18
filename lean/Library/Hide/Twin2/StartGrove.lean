-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/StartGrove.lean: the whole start of the maker with fresh salts as a layout of NewFile: definitions (names, shapes, coins, startGrove, startLayout).
-/
import Hide.Twin2.StartLayout
import Hide.Twin2.DraftNew

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

variable {Weights Safeguard Verdict V : Type}

/-! ## 1. Names, addresses, shapes -/

/-- A tree of the start: of a secret; none is the tree over the copies' roots. -/
abbrev Nm : Type := ℕ × Option Tr

def addrO : Nm → Loc → At
  | (s, some t) => trAddr (s, t)
  | (s, none) => upperLoc s

theorem upperLoc_inj {s s' : ℕ} {a b : Loc} (e : upperLoc s a = upperLoc s' b) : s = s' ∧ a = b := by
  cases a <;> cases b <;> simp only [upperLoc, Loc.ad, At.root.injEq, At.roots.injEq, reduceCtorEq, Ad.part.injEq, Ad.four.injEq, Ad.node.injEq, Nat.add_right_cancel_iff, true_and, and_false] at e <;>
    first | exact ⟨e.1, by rw [e.2]⟩ | exact ⟨e.1, by rw [e.2.1, e.2.2]⟩

theorem addrO_inj {t t' : Nm} {a b : Loc} (e : addrO t a = addrO t' b) : t = t' ∧ a = b := by
  obtain ⟨s, _ | t⟩ := t <;> obtain ⟨s', _ | t'⟩ := t'
  · obtain ⟨rfl, rfl⟩ := upperLoc_inj e; exact ⟨rfl, rfl⟩
  · cases t' <;> cases a <;> cases e
  · cases t <;> cases b <;> cases e
  · obtain ⟨q, rfl⟩ := trAddr_inj e; cases q; exact ⟨rfl, rfl⟩

def treesOf (copies O s : ℕ) : List (ℕ × Tr) := (s, .anchor) :: ((List.range copies).map fun j => (s, .copy (j + 1))) ++ (s, .seal) :: (List.range O).map fun k => (s, .proof k)
def namesOf (copies O s : ℕ) : List Nm :=
  (s, some .anchor) :: ((List.range copies).map fun j => (s, some (.copy (j + 1)))) ++ (s, none) :: (s, some .seal) :: (List.range O).map fun k => (s, some (.proof k))
def startTrees (copies O : ℕ) : List (ℕ × Tr) := [0, 1].flatMap (treesOf copies O)
def startNames (copies O : ℕ) : List Nm := [0, 1].flatMap (namesOf copies O)

theorem namesOf_nodup (copies O s : ℕ) : (namesOf copies O s).Nodup := by
  have a : ((List.range copies).map fun j => ((s, some (.copy (j + 1))) : Nm)).Nodup := List.nodup_range.map fun _ _ e => by simpa using e
  have b : ((List.range O).map fun k => ((s, some (.proof k)) : Nm)).Nodup := List.nodup_range.map fun _ _ e => by simpa using e
  simp only [namesOf, List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, List.mem_map, a, b]
  simp

theorem treesOf_nodup (copies O s : ℕ) : (treesOf copies O s).Nodup := by
  have a : ((List.range copies).map fun j => ((s, .copy (j + 1)) : ℕ × Tr)).Nodup := List.nodup_range.map fun _ _ e => by simpa using e
  have b : ((List.range O).map fun k => ((s, .proof k) : ℕ × Tr)).Nodup := List.nodup_range.map fun _ _ e => by simpa using e
  simp only [treesOf, List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append, List.mem_cons, List.mem_map, a, b]
  simp

theorem mem_namesOf {copies O s : ℕ} {t : Nm} (m : t ∈ namesOf copies O s) : t.1 = s := by
  simp only [namesOf, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at m
  rcases m with rfl | ⟨_, -, rfl⟩ | rfl | rfl | ⟨_, -, rfl⟩ <;> rfl

theorem mem_treesOf {copies O s : ℕ} {t : ℕ × Tr} (m : t ∈ treesOf copies O s) : t.1 = s := by
  simp only [treesOf, List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at m
  rcases m with rfl | ⟨_, -, rfl⟩ | rfl | ⟨_, -, rfl⟩ <;> rfl

theorem startNames_nodup (copies O : ℕ) : (startNames copies O).Nodup := by
  simp only [startNames, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.nodup_append.2 ⟨namesOf_nodup .., namesOf_nodup .., fun a m b m' e => by have := mem_namesOf m; have := mem_namesOf m'; subst e; omega⟩

theorem startTrees_nodup (copies O : ℕ) : (startTrees copies O).Nodup := by
  simp only [startTrees, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact List.nodup_append.2 ⟨treesOf_nodup .., treesOf_nodup .., fun a m b m' e => by have := mem_treesOf m; have := mem_treesOf m'; subst e; omega⟩

section shapes
variable {Name Secret : Type} [DecidableEq Name]

def trShape (part : Committed Name Secret) (h : Held Name) (τ : Tosses) : Tr → Option TreeShape
  | .anchor => some part.anchor.2
  | .seal => some part.sealShape
  | .copy c => if 1 ≤ c ∧ c ≤ part.copies then some part.copy.2 else none
  | .proof k => ((h.play τ).sent[k]?).map (·.2.1)

end shapes

variable (protocol : Protocol Weights Safeguard Verdict)

def shapeAt (hs : List (Held protocol.Name)) (coins : ℕ → SetupCoins) (t : ℕ × Tr) : Option TreeShape :=
  (partAt protocol t.1).bind fun p => (hs[t.1]?).bind fun h => trShape p.2 h (coins t.1).tosses t.2

def shapeO (hs : List (Held protocol.Name)) (coins : ℕ → SetupCoins) : Nm → Option TreeShape
  | (s, some t) => shapeAt protocol hs coins (s, t)
  | (s, none) => (partAt protocol s).bind fun p => (hs[s]?).map fun _ => upperShape p.2

/-! ## 2. Coins -/

def rootLoc (shape : TreeShape) : Loc := below (lowLoc shape) (lowWidth shape) (Nat.clog 2 (lowWidth shape)) 0

/-- The labels that the provers of the one-time proofs are given: the tosses, the points, the anchors' roots. -/
def startCoins : Set At := {a | (∃ s t j, a = .proof s false (.cell t j)) ∨ (∃ s, a = .sample s (.cell 0 0)) ∨ ∃ s, a = .anchor s ((rootLoc (anchorShapes protocol s)).ad 0)}

def coinsFrom (c : startCoins protocol → Digest) (s : ℕ) : SetupCoins :=
  ⟨c ⟨_, .inr (.inr ⟨s, rfl⟩)⟩, c ⟨_, .inr (.inl ⟨s, rfl⟩)⟩, fun t j => c ⟨_, .inl ⟨s, t, j, rfl⟩⟩⟩

theorem coinsFrom_in (pos : ∀ s, 0 < lowWidth (anchorShapes protocol s)) (ω : At → Digest) : coinsFrom protocol (coinsIn (startCoins protocol) ω) = coinsOf (anchorShapes protocol) ω := funext fun s => by
  have root : digestIn ((TL.of ω (At.anchor s) 0).root (anchorShapes protocol s)) 0 = ω (.anchor s ((rootLoc (anchorShapes protocol s)).ad 0)) := by
    refine digest_inj ((digest_in (root_length ..)).trans ((root_below _ _ (pos s)).trans (congrArg digestBytes ?_)))
    show _ = ω (.anchor s ((below _ _ _ _).ad 0))
    generalize below _ _ _ _ = l
    cases l <;> rfl
  simp only [coinsFrom, coinsOf, coinsIn, root]

/-! ## 3. Grove and layout -/

variable (helds : V → (ℕ → SetupCoins) → List (Held protocol.Name)) (copies O N : ℕ)

def startGrove : Grove V (ℕ × Tr) At where
  coins := startCoins protocol
  kept v c := (∀ entry ∈ (helds v (coinsFrom protocol c)).zipIdx, (entry.1.play (coinsFrom protocol c entry.2).tosses).result.2 = true) ∧
    ((startNames copies O).map fun t => (shapeO protocol (helds v (coinsFrom protocol c)) (coinsFrom protocol c) t).elim 0 fun sh => (addrs sh).length).sum ≤ N
  shape v c := shapeAt protocol (helds v (coinsFrom protocol c)) (coinsFrom protocol c)
  content v c t q := ((helds v (coinsFrom protocol c))[t.1]?).elim [] fun h => (trLeaves h (coinsFrom protocol c t.1).tosses t.2 q).2

/-- The states: of the points and of the proofs, the two secrets in turn. -/
def stateOf (k : ℕ) : At := if k / 2 = 0 then .sample (k % 2) (.state 0) else .proof (k % 2) false (.state (k / 2 - 1))

variable (keys : List HeldKey) (hashes : Bytes × Bytes)

/-- The salted helds at drawn salts and labels. -/
def saltedAt' (z : Drawn V (ℕ × Tr) At) : List (Held protocol.Name) :=
  (((helds z.1 (coinsOf (anchorShapes protocol) z.2.2)).map Held.trim).modify 0 (saltHeld keys (ofSalts z.2.1).1)).modify 1 (saltHeld keys (ofSalts z.2.1).2)

def startLayout : Layout (startGrove protocol helds copies O N) where
  wood v c := (startNames copies O).filterMap fun t => (shapeO protocol (helds v (coinsFrom protocol c)) (coinsFrom protocol c) t).map (·, addrO t)
  state _ _ := stateOf
  others z := startOthers z.2.2 protocol hashes fun s => (((helds z.1 (coinsOf (anchorShapes protocol) z.2.2))[s]?).map fun h => (h.attempts false).1).getD []
  asked z := [0, 1].flatMap fun s => (partAt protocol s).elim [] fun p => ((saltedAt' protocol helds keys z)[s]?).elim [] fun H => askedOne z.2.2 s p.2 (hashAt hashes s) H

end FlashProve.Compiler.Twin2
