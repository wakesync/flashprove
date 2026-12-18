-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/DraftPlay.lean: facts on regular plays: openings stay inside, sent trees carry their leaves, the given oracles enter the moves only through what is found; and a prover with drawn salts.
-/
import Hide.Twin2.Reading
import Hide.Twin2.HitsPlay

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
namespace FlashProve.Compiler.Twin
open VerifiableInference HashCore.Hide.Twin2

variable {Name α A : Type} [DecidableEq Name]

theorem coins_values (τ : Tosses) (moves : List (Move Name)) (count : ℕ) : Coins count (Strategy.play.values τ moves count) :=
  ⟨by simp [Strategy.play.values], fun coin mem => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 mem; simp [digestBytes, littleEndian]⟩

theorem opened_snoc (moves : List (Move Name)) (move : Move Name) (name : Name) : opened (moves ++ [move]) name = opened moves name ∪ opened [move] name := by
  simp [opened]

theorem inside_play (τ : Tosses) (given : Oracles Name) (s : Strategy Name α) : ∀ moves sent taken,
    s.Regular ((sent.reverse ++ given).map fun o => (o.1, o.2.1)) taken → (∀ o ∈ sent, o.2.1.Carries o.2.2) →
    (∀ name, ∀ place ∈ opened moves name, ∃ o ∈ (sent.reverse ++ given).lookup name, place < o.1.leaves) →
      (∀ o ∈ (s.play τ given moves sent).sent, o.2.1.Carries o.2.2) ∧
      ∀ name, ∀ place ∈ opened (s.play τ given moves sent).moves name, ∃ o ∈ ((s.play τ given moves sent).sent.reverse ++ given).lookup name, place < o.1.leaves := by
  induction s with
  | done => exact fun _ _ _ _ c h => ⟨c, h⟩
  | message _ _ ih => exact fun _ _ _ regular c h => ih _ _ _ regular c (by simpa [opened] using h)
  | work _ _ ih => exact fun _ _ _ regular c h => ih _ _ _ _ regular.2 c (by simpa [opened] using h)
  | coins _ _ ih => exact fun _ _ _ regular c h => ih _ _ _ _ (regular.2 _ (coins_values ..)) c (by simpa [opened] using h)
  | draw _ _ ih => exact fun _ _ _ regular c h => ih _ _ _ _ (regular.2.2 _ (coins_values ..)) c (by simpa [opened] using h)
  | oracle name shape leaves next ih =>
    intro moves sent _ regular c h
    refine ih _ _ _ (by simpa using regular.2.2) (List.forall_mem_append.2 ⟨c, List.forall_mem_singleton.2 regular.2.1⟩) fun n place mem => ?_
    obtain ⟨o, ho, lt⟩ := h n place (by simpa [opened] using mem)
    have other : n ≠ name := fun same => by
      have := regular.1
      rw [lookup_shape, ← same, Option.mem_def.1 ho] at this
      cases this
    exact ⟨o, by simpa [List.lookup_cons, beq_false_of_ne other] using ho, lt⟩
  | answer names places marked next ih =>
    intro moves sent _ regular c h
    refine ih _ _ _ regular.2 c fun n place mem => ?_
    rw [opened_snoc, Finset.mem_union] at mem
    refine mem.elim (h n place) fun new => ?_
    have both : n ∈ names ∧ place ∈ places := by simpa [opened] using new
    obtain ⟨shape, found, lt⟩ := regular.1 n both.1
    rw [Option.mem_def, lookup_shape] at found
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 found
    exact ⟨o, ho, lt place both.2⟩

/-- A move without what it found. -/
def blind : Move Name → Move Name
  | .answer names places marked _ => .answer names places marked []
  | move => move

theorem play_blind (τ : Tosses) (given given' : Oracles Name) (s : Strategy Name α) : ∀ moves moves' sent, moves.map blind = moves'.map blind →
    (s.play τ given moves sent).moves.map blind = (s.play τ given' moves' sent).moves.map blind ∧
    (s.play τ given moves sent).result = (s.play τ given' moves' sent).result ∧ (s.play τ given moves sent).sent = (s.play τ given' moves' sent).sent := by
  have values {moves moves' : List (Move Name)} (e : moves.map blind = moves'.map blind) (count) : Strategy.play.values τ moves count = Strategy.play.values τ moves' count := by
    have count (l : List (Move Name)) : tossesIn (l.map blind) = tossesIn l := by
      rw [tossesIn, List.countP_map]
      exact List.countP_congr fun m _ => by cases m <;> rfl
    show List.map (fun i => digestBytes (τ (tossesIn moves) i)) _ = List.map (fun i => digestBytes (τ (tossesIn moves') i)) _
    rw [← count moves, e, count]
  induction s with
  | done => exact fun _ _ _ e => ⟨e, rfl, rfl⟩
  | message _ _ ih | oracle _ _ _ _ ih | answer _ _ _ _ ih => exact fun _ _ _ e => ih _ _ _ (by simp [e, blind])
  | work _ _ ih => exact fun _ _ _ e => ih _ _ _ _ (by simp [e, blind])
  | coins _ _ ih | draw _ _ ih =>
    intro moves moves' sent e
    rw [Strategy.play, Strategy.play, values e]
    exact ih _ _ _ _ (by simp [e, blind])

theorem opened_blind (moves : List (Move Name)) (name : Name) : opened (moves.map blind) name = opened moves name := by
  rw [opened, List.flatMap_map]
  exact congrArg _ (List.flatMap_congr fun m _ => by cases m <;> rfl)

omit [DecidableEq Name] in
theorem finds_blind (ω : A → Digest) (i : Ad → A) : ∀ (moves : List (Move Name)) (w : ℕ), HashCore.Hide.Twin2.Finds ω i (moves.map blind) w ↔ HashCore.Hide.Twin2.Finds ω i moves w
  | [], _ => Iff.rfl
  | .work _ :: rest, _ => and_congr_right fun _ => finds_blind ω i rest _
  | .message _ :: rest, _ | .oracle _ _ :: rest, _ | .coins _ :: rest, _ | .draw _ :: rest, _ | .answer _ _ _ _ :: rest, _ => finds_blind ω i rest _

omit [DecidableEq Name] in
/-- What a tree shows reads salts only where the rule has them. -/
theorem now_salts (t : TL) (shape : TreeShape) {leaf leaf' : Leaves} {P : Finset ℕ}
    (h : ∀ p ∈ P, p < shape.leaves → (leaf p).2 = (leaf' p).2 ∧ (shape.rule.saltLength ≠ 0 → (leaf p).1 = (leaf' p).1)) : t.now shape leaf P = t.now shape leaf' P := by
  rw [t.now_congr shape (leaf := leaf') (leaf' := fun p => if p ∈ P then leaf' p else leaf p) fun p mem => (if_pos mem).symm, TL.now, TL.now,
    log_salts t shape (leaf := leaf) (leaf' := fun p => if p ∈ P then leaf' p else leaf p) fun p lt => by
      by_cases mem : p ∈ P
      · simpa only [if_pos mem] using h p mem lt
      · simp [mem]]

/-! ## Drawn salts -/

variable {Weights Safeguard Verdict : Type} {protocol : Protocol Weights Safeguard Verdict}

/-- The salts of a batch: of its trees by oracle and place, of requests and of replies by slot. -/
abbrev Salts : Type := (ℕ × ℕ → Bytes) × (ℕ → Bytes) × (ℕ → Bytes)

def treeKeys (oracles : ℕ) : List (ℕ × ℕ) := List.range oracles ×ˢ List.range (2 ^ 40)

def saltLaw (oracles slots : ℕ) : PMF Salts :=
  (draws (lawOf (drawBytes 32)) (treeKeys oracles)).bind fun a => (draws (lawOf (drawBytes 40)) (List.range slots)).bind fun b =>
    (draws (lawOf (drawBytes 40)) (List.range slots)).map fun c => (a, b, c)

def putTree (κ : ℕ × ℕ) (salt : Bytes) (prover : protocol.Prover) : protocol.Prover :=
  { prover with attempts := fun string data data' => (prover.attempts string data data').withSalt κ.1 κ.2 salt }
def putSalt (slot : ℕ) (salt : Bytes) (prover : protocol.Prover) : protocol.Prover :=
  { prover with seat := Function.update prover.seat slot { prover.seat slot with salt } }
def putReply (slot : ℕ) (replySalt : Bytes) (prover : protocol.Prover) : protocol.Prover :=
  { prover with seat := Function.update prover.seat slot { prover.seat slot with replySalt } }

def salted (oracles : ℕ) (σ : Salts) (prover : protocol.Prover) : protocol.Prover :=
  putAll putReply (List.range protocol.slots) σ.2.2 (putAll putSalt (List.range protocol.slots) σ.2.1 (putAll putTree (treeKeys oracles) σ.1 prover))

theorem putAll_keeps {G K X Y : Type} (replace : K → X → G → G) (k : G → Y) (h : ∀ κ x g, k (replace κ x g) = k g) (σ : K → X) (g : G) : ∀ l : List K, k (putAll replace l σ g) = k g
  | [] => rfl
  | _ :: l => (h ..).trans (putAll_keeps replace k h σ g l)

theorem putAll_at {G X : Type} {replace : ℕ → X → G → G} (k : G → ℕ → X) (h : ∀ κ x g, k (replace κ x g) = Function.update (k g) κ x) (σ : ℕ → X) (g : G) {a : ℕ} :
    ∀ {l : List ℕ}, a ∈ l → k (putAll replace l σ g) a = σ a
  | b :: l, mem => by
    show k (replace b (σ b) _) a = _
    rw [h]
    by_cases e : a = b
    · rw [e, Function.update_self]
    · rw [Function.update_of_ne e]; exact putAll_at k h σ g ((List.mem_cons.1 mem).resolve_left e)

variable (oracles : ℕ) (σ : Salts) (prover : protocol.Prover)

theorem salted_copy : (salted oracles σ prover).copy = prover.copy ∧ (salted oracles σ prover).free = prover.free :=
  ⟨((putAll_keeps putReply Protocol.Prover.copy (fun _ _ _ => rfl) ..).trans (putAll_keeps putSalt Protocol.Prover.copy (fun _ _ _ => rfl) ..)).trans (putAll_keeps putTree Protocol.Prover.copy (fun _ _ _ => rfl) ..),
    ((putAll_keeps putReply Protocol.Prover.free (fun _ _ _ => rfl) ..).trans (putAll_keeps putSalt Protocol.Prover.free (fun _ _ _ => rfl) ..)).trans (putAll_keeps putTree Protocol.Prover.free (fun _ _ _ => rfl) ..)⟩

theorem salted_attempt (string data data') : (salted oracles σ prover).attempts string data data' false =
    ((prover.attempts string data data' false).1, saltAll (treeKeys oracles) σ.1 (prover.attempts string data data' false).2) := by
  rw [salted, putAll_keeps putReply Protocol.Prover.attempts (fun _ _ _ => rfl), putAll_keeps putSalt Protocol.Prover.attempts (fun _ _ _ => rfl)]
  induction treeKeys oracles with
  | nil => rfl
  | cons κ l ih =>
    show ((putAll putTree l σ.1 prover).attempts string data data').withSalt κ.1 κ.2 (σ.1 κ) false = _
    rw [Attempts.withSalt, Function.update_self, ih]
    rfl

theorem salted_seat {slot : ℕ} (lt : slot < protocol.slots) : ((salted oracles σ prover).seat slot).salt = σ.2.1 slot ∧ ((salted oracles σ prover).seat slot).replySalt = σ.2.2 slot := by
  constructor
  · refine (putAll_keeps putReply (fun p : protocol.Prover => (p.seat slot).salt) (fun κ x g => ?_) ..).trans ?_
    · by_cases e : slot = κ
      · subst e; simp [putReply]
      · simp [putReply, e]
    exact putAll_at (fun (p : protocol.Prover) s => (p.seat s).salt) (fun κ x g => funext fun s => by by_cases e : s = κ <;> simp [putSalt, e]) _ _ (List.mem_range.2 lt)
  · exact putAll_at (fun (p : protocol.Prover) s => (p.seat s).replySalt) (fun κ x g => funext fun s => by by_cases e : s = κ <;> simp [putReply, e]) _ _ (List.mem_range.2 lt)

/-- **Salts that are fresh one by one may be drawn apart.** -/
theorem salted_law {Ω Z : Type} (law : PMF Ω) (value : Ω → protocol.Prover × Z)
    (fresh : ∀ length replace, Protocol.Prover.Resalts length replace → FreshIn law value length fun salt both => (replace salt both.1, both.2)) :
    law.map value = law.bind fun ω => (saltLaw oracles protocol.slots).map fun σ => (salted oracles σ (value ω).1, (value ω).2) := by
  have pair {K : Type} (replace : K → Bytes → protocol.Prover → protocol.Prover) (σ : K → Bytes) (g : protocol.Prover × Z) (l : List K) :
      putAll (fun κ x (g : protocol.Prover × Z) => (replace κ x g.1, g.2)) l σ g = (putAll replace l σ g.1, g.2) := by
    induction l with
    | nil => rfl
    | cons κ l ih => exact congrArg (fun y : protocol.Prover × Z => (replace κ (σ κ) y.1, y.2)) ih
  have trees := Stable.all (replace := fun κ x (g : protocol.Prover × Z) => (putTree κ x g.1, g.2)) (l := treeKeys oracles) (List.nodup_range.product List.nodup_range)
    fun κ _ => FreshIn.stable (fresh 32 _ (.proof κ.1 κ.2))
  have seats := Stable.all (replace := fun κ x (g : protocol.Prover × Z) => (putSalt κ x g.1, g.2)) (l := List.range protocol.slots) List.nodup_range
    fun κ mem => FreshIn.stable (fresh 40 _ (.seat κ (List.mem_range.1 mem) 40 (fun salt seat => { seat with salt }) (by simp)))
  have replies := Stable.all (replace := fun κ x (g : protocol.Prover × Z) => (putReply κ x g.1, g.2)) (l := List.range protocol.slots) List.nodup_range
    fun κ mem => FreshIn.stable (fresh 40 _ (.seat κ (List.mem_range.1 mem) 40 (fun replySalt seat => { seat with replySalt }) (by simp)))
  rw [← ((trees.then seats).then replies).law, PMF.bind_map]
  refine congrArg _ (funext fun ω => ?_)
  simp only [Function.comp, saltLaw, PMF.bind_map, PMF.bind_bind, PMF.map_bind, PMF.map_comp, pair, salted, Function.comp_def]

end FlashProve.Compiler.Twin
