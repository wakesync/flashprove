-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysOnceShare.lean: kits on one copy of the weights have one index for its one-time program, and paste the same openings. -/
import KL.AheadOnce
import KL.OnceShare
import KL.OnceStamp
import KL.KeysTimid
import KL.KeysLinkServe
noncomputable section
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference Paths
open scoped ENNReal
variable {p : ℕ} [Big p]
theorem System.SameOnce.ahead {A B : System p} (k : A.SameOnce B) (a : A.accepts) (b : B.accepts) (K : Paths.Once ℕ) (c) :
    Paths.ahead (K.keyed (A.scheme.dress A.schemeLayout).salted) c = Paths.ahead (K.keyed (B.scheme.dress B.schemeLayout).salted) c := by
  rw [← (k.eq a b).2.1]; generalize A.schemeLayout = L; clear a b
  obtain ⟨⟨⟩, ⟨⟩, rfl⟩ := A; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := B; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := k
  rfl
theorem Paths.Once.paste_congr {N X Y : Type} [DecidableEq N] {K : Paths.Once N} {P : Committed N X} {Q : Committed N Y} {s s' c} (a : Paths.ahead (K.keyed P) c = Paths.ahead (K.keyed Q) c) (b : K.rounds s = K.rounds s') (w word tree) :
    K.paste P s c w word tree = K.paste Q s' c w word tree := by simp only [Paths.Once.paste, Paths.Once.rewrite, a, b]
namespace Guarded
variable {A B : Guarded p} {round total round' total'} (a : A.Vouched round total) (b : B.Vouched round' total') (F : A.FormedOnce) (G : B.FormedOnce) (k : A.model.SameOnce B.model)
include a b F G k
theorem makes_same (frames frames' : Bool → Bytes) (e : frames false = frames' false) (h) : A.hasIndex false = B.hasIndex false ∧ (A.makeOne frames false).evaluate h = (B.makeOne frames' false).evaluate h := by
  obtain ⟨⟨near, -, rows⟩, -⟩ := keys_at a b F G false fun _ => k
  have has : A.hasIndex false = B.hasIndex false := congrArg Option.isSome near
  refine ⟨has, ?_⟩
  unfold makeOne; rw [← has, ← e]; split; swap; · rfl
  rename_i u
  have one : (A.stack false).OneIndex (B.stack false) := ⟨by simp only [Programs.onceSizes, near], rows u, k.pt⟩
  have f := F.1 false u; have g := G.1 false (has.symm.trans u)
  rw [System.indexer_eq, System.indexer_eq, one.job f g, System.indexed, System.indexed, one.job f g, (f.onceAt _).1, (g.onceAt _).1]
  simp only [System.onceWord, domLeaf, one.1, one.2.1, one.2.2]
theorem pastes_same (z s s' c w word tree) : (A.onceKey false z).elim (pure w) (·.paste (A.model.scheme.dress A.model.schemeLayout).salted s c w word tree) =
    (B.onceKey false z).elim (pure w) (·.paste (B.model.scheme.dress B.model.schemeLayout).salted s' c w word tree) := by
  rw [(keys_at a b F G false fun _ => k).2.2.1]
  have e : ∀ K ∈ B.onceKey false z, K.rounds s = K.rounds s' := by
    rw [onceKey, show B.stackAt false = fun _ => B.model from funext fun _ => rfl]; generalize B.stack false = S; generalize B.model = M
    split <;> rintro _ ⟨⟩; rfl
  have all {α β : Type} {K : Option α} {d : β} {f g : α → β} (e : ∀ x ∈ K, f x = g x) : K.elim d f = K.elim d g := by cases K; exacts [rfl, e _ rfl]
  exact all fun K m => Paths.Once.paste_congr (k.ahead (sides a.passes).1 (sides b.passes).1 K c) (e K m) w word tree
end Guarded
namespace Band
variable {B : Band p} {admits : B.Admits} {w b n start asks : ℕ} {g ε : ℝ≥0∞} (r : ∀ k, (B.C k).Steady w b n g ε) (firm : B.model.Firm w start ε ∧ ∀ k, (B.guard k).Firm w start ε) (room : w + n + 2 ≤ B.trees)
theorem other (D : Stack p) : Joint.Other D.store.part ∧ ∀ L : D.Link, Joint.Other L.renewal.store.part := by
  obtain ⟨_, _, _, _, _, _, _ | _⟩ := D <;> exact ⟨by simp [Joint.Other, Stack.store, Iop.Scheme.dress], fun _ => by simp [Joint.Other, Stack.store, Stack.Link.renewal, Committed.via, Iop.Scheme.dress]⟩
include r firm room
theorem mild (few : ∀ k i second, effort (((B.C k).room i).online second) ≤ asks) (pieces : B.pieces.length ≤ start) (x) : (B.real admits).Mild x start n asks := by
  refine ⟨⟨(firm.1.good (room := 0) (show w + 2 ≤ B.trees by omega) (Nat.zero_le _)).tame (other _).1 _, fun k => ((firm.2 k).good (room := 0) (show w + 2 ≤ B.trees by omega) (Nat.zero_le _)).tame (other _).1 _⟩, pieces,
    fun k m => ⟨fun _ => trivial, rfl, ((r k).one.small.2 m.1).1.1.2, fun y d t l s a b c => ?_⟩⟩
  have f : Follows ((B.C k).room m.1).config ((B.C k).room m.1).begin (((B.C k).room m.1).online c) ((B.C k).real m (B.mix k y) (B.join k d) t l (B.pick k s) a.1 b.1 c) := Guarded.both_follows _ _ _ (((r k).1 _ _).each m.1).passes ..
  cases c <;> exact ⟨f.aside, fun _ _ _ => few_le (f.runs' (fun x => by rw [Nat.zero_add]; rfl) _ _ _) (few ..)⟩
end Band
end KL
