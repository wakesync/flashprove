-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/HitsPlay.lean: the trees of one proof as a Forest reads them: shapes and opened places from the moves, the form from Strategy.Regular, parts as Play.part names them, and how many there are.
About definitions, not programs.
-/
import Hide.Twin2.Hits
import Hide.Twin2.RenderWrite
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference HashCore.Hide.Twin2
variable {Name α Ω View : Type} [DecidableEq Name]

/-- The shape of the oracle with a number and the places at which it is opened. -/
def pubOf (moves : List (Move Name)) (k : ℕ) : Option (TreeShape × Finset ℕ) := ((oraclesOf moves)[k]?).map fun o => (o.2, opened moves o.1)

def contentOf (play : Play Name α) (k p : ℕ) : Bytes := ((play.sent[k]?).map fun o => (o.2.2 p).2).getD []

theorem pubOf_play {τ : Tosses} {given : Oracles Name} {s : Strategy Name α} {k : ℕ} {x : TreeShape × Finset ℕ} (h : x ∈ pubOf (s.play τ given [] []).moves k) :
    ∃ o ∈ (s.play τ given [] []).sent[k]?, x = (o.2.1, opened (s.play τ given [] []).moves o.1) := by
  rw [pubOf, ← play_sent τ given s [] [] rfl, List.getElem?_map, Option.map_map] at h
  obtain ⟨o, a, b⟩ := Option.mem_map.1 h
  exact ⟨o, a, b.symm⟩

/-- A bare part of a shut leaf is the part that Play.part names, and its leaf isn't opened. -/
theorem bare_part {play : Play Name α} {k q j : ℕ} {o : Name × TreeShape × Leaves} (ho : o ∈ play.sent[k]?) (c : o.2.1.Carries o.2.2) {part : Bytes}
    (h : Bare (o.2.1, opened play.moves o.1) (contentOf play k) q j part) : play.part (k, q, j) = some part ∧ ¬ play.Opens (k, q, j) := by
  obtain ⟨lt, no, h⟩ := h
  have l := c.2.2.2 q lt
  have ho := Option.mem_def.1 ho
  refine ⟨?_, fun ⟨o', a, b⟩ => no (by rw [Option.mem_def, ho] at a; cases a; exact b)⟩
  simp only [contentOf, ho, Option.map_some, Option.getD_some] at h
  rcases h with ⟨r, rfl, rfl⟩ | ⟨n, r, hj, rfl⟩
  · simp [Play.part, guard, ho, show o.2.1.rule = _ from r, show q < o.2.1.leaves from lt, ← l]
  · simp [Play.part, guard, ho, show o.2.1.rule = _ from r, show q < o.2.1.leaves from lt, hj, l]

/-- The places and parts that a tree of at most B queries can have. -/
def spots (B : ℕ) : Finset (ℕ × ℕ) := (Finset.range 8).biUnion fun j => (Finset.range (B / (j + 1))).image (·, j)

theorem card_spots (B : ℕ) : (spots B).card ≤ 3 * B :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun _ _ => Finset.card_image_le).trans (by
    have h : ∀ j, B / j * j ≤ B := Nat.div_mul_le_self B
    simp only [Finset.card_range, Finset.sum_range_succ, Finset.sum_range_zero]
    linarith [h (0 + 1), h (1 + 1), h (2 + 1), h (3 + 1), h (4 + 1), h (5 + 1), h (6 + 1), h (7 + 1)]))

theorem bare_spots {s : TreeShape × Finset ℕ} (reg : s.1.Regular) {B : ℕ} (few : (addrs s.1).length ≤ B) {c : ℕ → Bytes} {q j : ℕ} {part : Bytes} (h : Bare s c q j part) : (q, j) ∈ spots B := by
  have key : ∀ n, j < n → n ≤ 8 → (∀ p, ((tl default).leafEntries s.1.rule p [] []).length ≥ n) → (q, j) ∈ spots B := fun n a b e => by
    have : s.1.leaves * n ≤ B := by
      refine le_trans ?_ few
      simp only [addrs, TL.log, List.length_map, List.length_append, List.length_flatMap]
      refine le_trans ?_ (le_self_add.trans le_self_add)
      refine le_trans (le_of_eq ?_) (List.card_nsmul_le_sum _ n fun x m => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 m; exact e p)
      simp
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega), Finset.mem_image.2 ⟨q, Finset.mem_range.2 ?_, rfl⟩⟩
    exact (Nat.le_div_iff_mul_le (by omega)).2 ((Nat.mul_le_mul h.1 a).trans this)
  rcases h.2.2 with ⟨r, rfl, -⟩ | ⟨n, r, hj, -⟩
  · exact key 1 one_pos (by omega) fun p => by simp [TL.leafEntries, r]
  · exact key n hj (by rw [TreeShape.Regular, r] at reg; exact reg.1) fun p => by simp [TL.leafEntries, r]

/-- A tree's log reads a salt only where the rule has one. -/
theorem log_salts (t : TL) (s : TreeShape) {leaf leaf' : Leaves} (c : ∀ p < s.leaves, (leaf p).2 = (leaf' p).2 ∧ (s.rule.saltLength ≠ 0 → (leaf p).1 = (leaf' p).1)) : t.log s leaf = t.log s leaf' := by
  unfold TL.log
  refine congrArg (· ++ _ ++ _) (List.flatMap_congr fun p m => ?_)
  obtain ⟨a, b⟩ := c p (List.mem_range.1 m)
  rw [a]
  cases r : s.rule with
  | salted _ _ => rw [b (by rw [r]; simp [LeafRule.saltLength])]
  | _ => rfl

/-! ## The replay reads what is shown -/

variable {A : Type} {ω ω' : A → Digest} {i : Ad → A}

theorem shown_same {all : List (Move Name)} {name : Name} {t t' : TL} {s : TreeShape} {salt salt' : ℕ → Bytes} (same : ∀ l, Seen s (opened all name) l → t.at l = t'.at l)
    (salts : s.rule.saltLength ≠ 0 → ∀ p ∈ opened all name, salt p = salt' p) : (t.shown s salt).root = (t'.shown s salt').root ∧ SameAt all name (t.shown s salt) (t'.shown s salt') := by
  refine ⟨TL.root_seen same, fun names places marked found m n => funext fun contents => ?_⟩
  have on : ∀ p ∈ places, p ∈ opened all name := fun p mp => List.mem_toFinset.2 (List.mem_flatMap.2 ⟨_, m, by simpa [n] using mp⟩)
  simp only [Shown.opening, TL.shown, TL.beside_seen same on]
  refine congrArg (· ++ _) (List.flatMap_congr fun p mp => ?_)
  by_cases z : s.rule.saltLength = 0
  · simp [z]
  · rw [salts z _ (on _ (List.of_mem_zip mp).1)]

/-- **The proof's file and the questions of its transcript** read states, cells and tries, and of each tree what is shown. -/
theorem attempt_blind (states : ∀ a, (∀ k (l : Loc), a ≠ l.ad k) → ω' (i a) = ω (i a)) {shows shows' : ℕ → TreeShape → Shown} (label : String) (statement : Bytes) (moves : List (Move Name))
    {seen seen' : List (Name × Shown)} (given : List.Forall₂ (fun a b => a.1 = b.1 ∧ SameAt moves a.1 a.2 b.2) seen seen')
    (own : ∀ o ∈ (oraclesOf moves).zipIdx 0, (shows o.2 o.1.2).root = (shows' o.2 o.1.2).root ∧ SameAt moves o.1.1 (shows o.2 o.1.2) (shows' o.2 o.1.2)) :
    Addr.labRun ω (attemptA i shows label statement moves seen) = Addr.labRun ω' (attemptA i shows' label statement moves seen') := by
  have e : Addr.labRun ω (attemptA i shows label statement moves seen) = Addr.labRun ω (attemptA i shows' label statement moves seen') := by
    simp only [attemptA, labRun_bind]; rw [replay_congr ω i shows shows' moves moves _ seen seen' _ _ (fun _ m => m) given own]
  rw [e]
  refine (labRun_congr _ fun x m => ?_).symm
  simp only [attemptA, labRun_bind, List.mem_append] at m
  rcases m with m | m
  · obtain rfl : x = (i (.state 0), _, _) := List.mem_singleton.1 m
    exact states _ fun k l => by cases l <;> nofun
  · obtain ⟨l, a, -, b⟩ := replay_addresses ω i shows' moves _ seen' [] ⟨0, 1, 0, 0⟩ _ le_rfl
    obtain ⟨y, c, d⟩ := List.mem_map.1 (show x.1 ∈ l.map i from a ▸ List.mem_map_of_mem (f := fun e : Addr.Entry A => e.1) m)
    rw [← d]
    exact states _ fun k l q => by have := b y c; rw [q] at this; cases l <;> exact this

end FlashProve.Compiler.Twin
