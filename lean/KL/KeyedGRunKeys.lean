-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunKeys.lean: a key schedule that is told neither the hashing at the start nor the asks for parts, as a derivation for a service. -/
import KL.KeyedHides
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.AsRun.Proof
open FlashProve FlashProve.Compiler VerifiableInference Keyed.Proof.Hides
variable {A A' B L α : Type} {t : A → A'}
def isTurn : SeedNote (A ⊕ B) L → Bool | .call (.inl _) => true | _ => false
/-- The notes with renamed turns, without asks for parts, and without the questions ahead of the first turn. -/
def seen (t : A → A') : List (SeedNote (A ⊕ B) L) → List (SeedNote (A' ⊕ Empty) L)
  | [] => []
  | .call (.inl a) :: n => .call (.inl (t a)) :: seen t n
  | .call (.inr _) :: n => seen t n
  | .asked x y :: n => if n.any isTurn then .asked x y :: seen t n else seen t n
  | .drew a b :: n => .drew a b :: seen t n
  | .made s :: n => .made s :: seen t n
  | .askedForLabel x y :: n => .askedForLabel x y :: seen t n
  | .read a b :: n => .read a b :: seen t n
  | .fresh :: n => .fresh :: seen t n
theorem seen_made (l : List (SeedStep L)) (n : List (SeedNote (A ⊕ B) L)) : seen t (l.map SeedNote.made ++ n) = l.map SeedNote.made ++ seen t n ∧ (l.map SeedNote.made ++ n).any isTurn = n.any isTurn := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih => exact ⟨congrArg (_ :: ·) ih.1, ih.2⟩
theorem seen_read (b v) (l : List (SeedNode L)) (n : List (SeedNote (A ⊕ B) L)) : seen t (notesAfterRead b v l n) = notesAfterRead b v l (seen t n) ∧ (notesAfterRead b v l n).any isTurn = n.any isTurn := by
  have e {C} : (l.map fun leaf => (.made (.leaf leaf) : SeedNote C L)).reverse = ((l.map .leaf).reverse).map .made := by simp [List.map_reverse]
  have k := seen_made (t := t) (l.map .leaf).reverse n
  unfold notesAfterRead; rw [e, e]; exact ⟨congrArg (_ :: _ :: ·) k.1, k.2⟩
theorem seen_counts : ∀ n : List (SeedNote (A ⊕ B) L), (seen t n).filterMap (·.step) = n.filterMap (·.step) ∧ (seen t n).countP (·.isForLabel) = n.countP (·.isForLabel) ∧
    ((seen t n).map (·.bias)).sum = (n.map (·.bias)).sum ∧ ((seen t n).filterMap (·.called)).countP (·.isLeft) = (n.filterMap (·.called)).countP (·.isLeft)
  | [] => ⟨rfl, rfl, rfl, rfl⟩
  | x :: n => by
    obtain ⟨a, b, c, d⟩ := seen_counts n
    rcases x with (_ | _) | _ | _ | _ | _ | _ | _ <;> simp only [seen] <;> (try split) <;>
      simp [SeedNote.step, SeedNote.isForLabel, SeedNote.bias, SeedNote.called] <;> simp_all [SeedNote.step, SeedNote.isForLabel, SeedNote.bias, SeedNote.called]
theorem seen_leaves {b} {after : List (SeedNote (A ⊕ B) L)} : ∀ (r : SeedRecipe L) n, RecipeLeaves b after r n → RecipeLeaves b (seen t after) r (seen t n)
  | .fresh, _, ⟨v, le, e⟩ => ⟨v, le, e ▸ rfl⟩
  | .read _, _, ⟨v, le, e⟩ => ⟨v, le, e ▸ (seen_read ..).1⟩
  | .root r, _, k => seen_leaves r _ k
  | .inner _ r, _, k => seen_leaves r _ k
  | .ask _ r, _, ⟨y, k⟩ => ⟨y, seen_leaves (r y) _ k⟩
variable (B t) (D : Derivation (A' ⊕ Empty)) in
def blind : Derivation (A ⊕ B) := { D.toSeedLayout with recipe n := D.recipe (seen t n) }
variable {D : Derivation (A' ⊕ Empty)}
theorem seen_writes {n} (w : (blind B t D).Writes n) : D.Writes (seen t n) := by
  induction w with
  | start => exact .start
  | call c _ ih => rcases c with c | c; exacts [.call _ ih, ih]
  | asked x y _ ih => simp only [seen]; split; exacts [.asked _ _ ih, ih]
  | drew b _ l ih => exact .drew b ih (seen_leaves _ _ l)
open KeyPlan in
/-- KeyPlan.costs. -/
theorem costs {I : Interface} (name : I.Mode × List ClientRequest → A') (K : KeyPlan (A' ⊕ Empty)) (limits : Limits I.Mode) (start batch : ℕ) :
    (blind (ℕ × I.Ask) name K.derivation).Costs limits start batch 0 (price (limits.queries + start + limits.batches * batch) limits.batches) :=
  ⟨2 * (limits.batches + 1), 1 / 2 ^ 256, .inr ⟨16 * (limits.batches + 64), 16 * (limits.batches + 64), fun n w few _ => by
    obtain ⟨t, r, -, d, g⟩ := keeps (seen_writes w)
    obtain ⟨e₁, e₂, e₃, e₄⟩ := seen_counts (t := name) n
    erw [e₁] at t d; erw [e₂] at d g; erw [e₄] at g
    replace g := g.trans (Nat.mul_le_mul_left 2 (Nat.succ_le_succ few)); replace d : _ ≤ 16 * (limits.batches + 64) := d.trans (by split <;> omega)
    exact ⟨t.1, ⟨t.2.2, (Nat.le_add_right ..).trans d, (Nat.le_add_left ..).trans d⟩, g, e₃ ▸ le_self_add.trans r⟩, by rw [show (blind (ℕ × I.Ask) name K.derivation).rootBits = 256 from K.long]; exact le_rfl⟩⟩
theorem derive_bind {C β : Type} (D : Derivation C) (f : α → RandomizedOracleAlgorithm β) : ∀ (a : RandomizedOracleAlgorithm α) W n, D.derive (a.bind f) W n = (D.derive a W n).bind fun m => D.derive (f m.1) m.2.1 m.2.2
  | .done _, _, _ => rfl
  | .query _ k, _, _ => congrArg (RandomizedOracleAlgorithm.query _) (funext fun d => derive_bind D f (k d) _ _)
  | .sample _ k, _, _ => Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun m => (derive_bind D f (k m.1) _ _).symm)))
variable (h : Hash)
theorem hashAll_blind (kept) : ∀ l, (blind B t D).hashAll kept l = D.hashAll kept l
  | [] => rfl
  | _ :: l => congrArg (RandomizedOracleAlgorithm.query _) (funext fun _ => congrArg (RandomizedOracleAlgorithm.bind · _) (hashAll_blind kept l))
/-- The same result and kept values, and the notes as they are seen. -/
abbrev Sees (n : (blind B t D).Notes) (y : α × List BitString × (blind B t D).Notes) (z : α × List BitString × D.Notes) : Prop := z = (y.1, y.2.1, seen t y.2.2) ∧ y.2.2.any isTurn = n.any isTurn
theorem follow_seen (b) : ∀ r kept n, Coupled (((blind B t D).follow b r kept n).run h) ((D.follow b r kept (seen t n)).run h) (Sees n)
  | .fresh, _, _ => fun _ f g k => by
    simp only [Derivation.follow, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]; exact congrArg _ (funext fun v => k _ _ ⟨rfl, rfl⟩)
  | .read l, _, _ => fun _ f g k => by
    simp only [Derivation.follow, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, hashAll_blind]
    exact congrArg _ (funext fun v => k _ _ ⟨congrArg (_, _, ·) (seen_read ..).1.symm, (seen_read (t := t) ..).2⟩)
  | .root r, _, n => fun _ f g k => by
    simp only [Derivation.follow, RandomizedOracleAlgorithm.run, PMF.bind_bind]; exact congrArg _ (funext fun v => follow_seen b r _ (.made .root :: n) _ f g k)
  | .inner u r, _, n => follow_seen b r _ (.made (.inner u) :: n)
  | .ask x r, _, n => follow_seen b (r _) _ (.askedForLabel x (h x) :: n)
theorem derive_seen : ∀ (a : RandomizedOracleAlgorithm α) kept n, n.any isTurn ∨ a.QueryBound 0 → Coupled (((blind B t D).derive a kept n).run h) ((D.derive a kept (seen t n)).run h) (Sees n)
  | .done _, _, _, _ => fun _ f g k => (PMF.pure_bind ..).trans ((k _ _ ⟨rfl, rfl⟩).trans (PMF.pure_bind ..).symm)
  | .query x next, kept, n, c => by
    have c : n.any isTurn := c.resolve_right fun q => absurd q (by simp [RandomizedOracleAlgorithm.QueryBound])
    have := derive_seen (next (h x)) kept (.asked x (h x) :: n) (.inl c)
    erw [show seen t (.asked x (h x) :: n) = .asked x (h x) :: seen t n from if_pos c] at this; exact this
  | .sample b next, kept, n, c => fun _ f g k => by
    simp only [Derivation.derive, Ride.run_bind, PMF.bind_bind]
    refine follow_seen h b _ kept n _ _ _ ?_
    rintro y _ ⟨rfl, e⟩
    exact derive_seen (next y.1) _ _ (c.imp (e ▸ id) fun q => q _) _ f g fun _ _ s => k _ _ ⟨s.1, s.2.trans e⟩
theorem derive_step : ∀ (d : DeterministicOracleAlgorithm α) kept (n : (blind B t D).Notes), n.any isTurn = false →
    ∃ m, ((blind B t D).derive d.asExperimentStep kept n).run h = PMF.pure (d.evaluate h, kept, m) ∧ seen t m = seen t n ∧ m.any isTurn = false
  | .done _, _, n, c => ⟨n, rfl, rfl, c⟩
  | .query x next, kept, n, c => let ⟨m, a, b, e⟩ := derive_step (next (h x)) kept (.asked x (h x) :: n) c; ⟨m, a, b.trans (if_neg (by simp [c])), e⟩
end KL.Keyed.AsRun.Proof
