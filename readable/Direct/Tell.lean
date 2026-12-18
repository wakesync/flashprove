-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A tensor is told under masks. -/
import Direct.DescentTerms
import Direct.TensorAlgebra
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open List
variable [Setting] {a : Tensor.V} {v : Axis} {A : Axes} {x : SecretV} {s : State} {ks : List CoinV} {θ : Tabs F}
def weighedBy (ks : List CoinV) (A : Axes) (y : Values) : F := overAll (sizes A) fun is => (ks.zipWith CoinV.entry is).prod * y is
/-- The tensor as an array on these axes. -/
def _root_.Readable.Tensor.V.onAxes (a : Tensor.V) (A : Axes) (θ : Tabs F) : Values := fun is => a.val θ (assign 0 (A.zip is))
/-- What was sent is the tensor plus the masks m. -/
def SentAs (a : Tensor.V) (v : Axis) (A : Axes) (sent : LeafV) (θ : Tabs F) (m : Values) : Prop :=
  ∀ η, InRange η → sent [η v, index A η] = a.val θ η + m ((v :: A).map η)
theorem val_onAxes (sub : a.axes ⊆ A) (η) : a.onAxes A θ (A.map η) = a.val θ η := val_congr fun _ m => assign_zip_map (sub m)
theorem inBox_map {η} (p : Proper A) (r : InRange η) : InBox (A.map η) (sizes A) := by
  rw [sizes, InBox, forall₂_map_left_iff, forall₂_map_right_iff, forall₂_same]; exact fun w m => r w (p.2.2 w m)
theorem sentAs_iff (p : Proper (v :: A)) (sub : a.axes ⊆ v :: A) {sent m} : SentAs a v A sent θ m ↔
    ∀ is, InBox is (sizes (v :: A)) → a.onAxes (v :: A) θ is + (m is - sent [is.head!, flat.V A is.tail]) = 0 := by
  have e η : (sent [η v, index A η] = a.val θ η + m ((v :: A).map η)) ↔ a.onAxes (v :: A) θ ((v :: A).map η) +
      (m ((v :: A).map η) - sent [((v :: A).map η).head!, flat.V A ((v :: A).map η).tail]) = 0 := by
    rw [val_onAxes sub, ← add_sub_assoc, sub_eq_zero, eq_comm, ← flat_map']; rfl
  exact ⟨fun h is b => by obtain ⟨η, r, rfl⟩ := exists_place p.1 b; exact (e η).1 (h η r), fun h η r => (e η).2 (h _ (inBox_map p r))⟩
theorem weighedBy_add (y z : Values) : weighedBy ks A (fun l => y l + z l) = weighedBy ks A y + weighedBy ks A z := by
  simp only [weighedBy, mul_add, overAll_add]
theorem overAll_sums (S : Finset ℕ) (ns) (f : ℕ → Values) : overAll ns (fun l => ∑ i ∈ S, f i l) = ∑ i ∈ S, overAll ns (f i) := by
  induction ns generalizing f with
  | nil => rfl
  | cons n ns ih => simp only [overAll_cons, ih]; exact Finset.sum_comm
/-- Batching under a vector of coins on each axis. -/
theorem wp_weigh {J : Type} (c : J → F) (y : J → Values) : wp (A.mapM fun w => V.coins w.size (degreeRisk 1)) s fun ks s' =>
    (∃ u o, s' = s.at u o) ∧ ks.length = A.length ∧ ((∀ j, c j + weighedBy ks A (y j) = 0) →
      (A ≠ [] → ∀ j, c j = 0) ∧ ∀ j is, InBox is (sizes A) → c j + y j is = 0) := by
  induction A generalizing s y with
  | nil => exact wp_pure ⟨⟨_, _, rfl⟩, rfl, fun h => ⟨nofun, by rintro j _ ⟨⟩; simpa [weighedBy, sizes] using h j⟩⟩
  | cons v A ih =>
    rw [mapM_cons]
    refine wp_bind (wp_batch (J := J × {l // InBox l (sizes A)}) (c ·.1) (fun q i => y q.1 (i :: q.2)) fun k _ _ _ luck =>
      wp_then (ih fun j l => ∑ i ∈ .range v.size, k i * y j (i :: l)) ?_)
    rintro ks _ ⟨⟨_, _, rfl⟩, len, back⟩
    refine wp_pure ⟨⟨_, _, rfl⟩, congrArg _ len, fun h => ?_⟩
    obtain ⟨zero, all⟩ := back fun j => by
      simpa only [weighedBy, Finset.mul_sum, overAll_sums, sizes, map_cons, overAll_cons, zipWith_cons_cons, prod_cons, mul_assoc, mul_left_comm] using h j
    replace luck := luck fun q => all _ _ q.2.2
    refine ⟨fun _ j => (em (A = [])).elim (fun e => (luck (j, ⟨[], e ▸ .nil⟩)).1) (zero · j), ?_⟩
    rintro j _ (_ | ⟨lt, b⟩); rw [(luck (j, ⟨_, b⟩)).1, (luck (j, ⟨_, b⟩)).2 _ lt, add_zero]
theorem wp_weighed [Judge] {β} {b : β} {y} (fine : s.Fine) (linear : IsLinearMap F x.entry) :
    wp (do V.claim x (weighedBy ks A) 1; V.addKnown (-weighedBy ks A y); pure b) s fun b' s' =>
      b' = b ∧ Gains s s' fun μ => weighedBy ks A fun l => x.at μ 1 l - y l :=
  wp_then (wp_claim fine (Lin.overAll fun l => .left _ (.at l linear))) fun _ _ g => wp_then (wp_addKnown g.1.fine) fun _ _ g' =>
    wp_pure ⟨rfl, (g.1.trans g').congr fun μ => add_neg_eq_of_eq_add (by rw [← weighedBy_add]; simp [weighedBy])⟩
theorem sub_of_within {B} (h : within A B) : A ⊆ B := fun u m => of_decide_eq_true (all_eq_true.1 h u m)
/-- The axes fit, and each has its coins. -/
def CoinsOn (a : Tensor.V) (A : Axes) (ks : List CoinV) : Prop := (Proper A ∧ a.axes ⊆ A) ∧ ks.length = A.length
/-- **Sound.** -/
theorem wp_tellUnder (fine : s.Fine) (linear : IsLinearMap F x.entry) (p : Proper (v :: A)) (θ μ r) :
    wp (tellUnder.V a (v :: A) x) s fun q s' => q.1.shape = [Setting.parameters.cards, volume A] ∧ CoinsOn a (v :: A) q.2 ∧ (∃ δ, Gains s s' δ) ∧
      (s'.worth μ + (r + weighedBy q.2 (v :: A) (a.onAxes (v :: A) θ)) = 0 → s.worth μ + r = 0 ∧ SentAs a v A q.1 θ (x.at μ)) := by
  refine wp_bind (wp_require fun fit => wp_bind (wp_ghost (wp_bind (wp_pure (wp_bind (wp_send fun y e _ => wp_then (wp_weigh (J := Unit) (fun _ => s.worth μ + r)
    fun _ l => a.onAxes (v :: A) θ l + (x.at μ 1 l - y [l.head!, flat.V A l.tail])) ?_))))))
  have sub := sub_of_within fit
  rintro ks _ ⟨⟨_, _, rfl⟩, len, luck⟩
  refine wp_mono (wp_weighed fine linear) ?_
  rintro _ s' ⟨rfl, g⟩
  refine ⟨e, ⟨⟨p, sub⟩, len⟩, ⟨_, g.at.at⟩, fun h => ?_⟩
  obtain ⟨zero, all⟩ := luck fun _ => by rw [← h, g.at.at.worth, weighedBy_add]; dsimp only [tail_cons]; ring
  exact ⟨zero nofun (), (sentAs_iff p sub).2 fun l b => by simpa only [zero nofun (), zero_add] using all () l b⟩
variable [Walk] {I : Order} {I' : LeafV → Order} {lucky : Prop} {d : Descent.V} {w : W} {r : Rider}
variable (I I') in
def TellsOn (a : Tensor.V) (A : Axes) (x : SecretV) : Prop := ∀ w r {K}, I K w r → go (fromP (tellUnder.V a A x)) w fun q w' =>
  CoinsOn a A q.2 ∧ I' q.1 K w' fun θ => r θ + weighedBy q.2 A (a.onAxes A θ)
/-- The floor behind the message may depend on all that went before. -/
theorem goes_tell_at {Q} (h : a.Good) (told : go (fromP (tellUnder.V a A x)) w fun q w' => CoinsOn a A q.2 ∧ ∃ I', Floor I' lucky ∧
    StandsOn I' d w' (fun θ => r θ + weighedBy q.2 A (a.onAxes A θ)) ∧ ∀ d' w'', d.Like d' → StandsOn I' d' w'' r → Q q.1 d' w'') : Goes (tell.V a A x) d w Q := by
  refine .bind (.lift (Walk.mono told fun ⟨y, ks⟩ w ⟨⟨⟨p, sub⟩, len⟩, I', Φ, s, fin⟩ => (Goes.mapM_each (fun d' w => d' = d ∧ StandsOn I' d w _)
    (fun q z => Shows z [q.1] fun η => q.2 (η q.1)) ⟨rfl, s⟩ ?_).then ?_))
  · rintro q m _ w ⟨rfl, s⟩
    exact Φ.make (makes_vectorOn fun u k => p.2.1 u (mem_singleton.1 k ▸ (of_mem_zip m).1)) s fun _ _ k s => ⟨by simpa using k, rfl, s⟩
  rintro zs _ w ⟨all, rfl, s⟩
  have key θ : ∀ {l : List (Axis × CoinV)} {zs}, Forall₂ (fun q z => Shows z [q.1] fun η => q.2 (η q.1)) l zs → (∀ q ∈ l, q.1 ∈ A) →
      ∀ {a f}, Has a θ f → a.axes ⊆ A → let b := zs.foldl (fun a (z : Atom.V) => a * (z : Tensor.V)) a
      b.axes ⊆ A ∧ Has b θ fun η => (l.map fun q => q.2 (η q.1)).prod * f η := fun k => by
    induction k with
    | nil => exact fun _ _ _ h s => ⟨s, h.congr (by simp)⟩
    | cons k _ ih =>
      intro m a f h s; rw [forall_mem_cons] at m
      exact (ih m.2 (h.mul (k.2 θ)) fun u c => (mem_mul.1 c).elim (@s u) fun c => mem_singleton.1 (k.1 ▸ c :) ▸ m.1).imp_right
        (·.congr fun η _ => by simp only [map_cons, prod_cons]; ring)
  have key θ := key θ all (fun _ m => (of_mem_zip m).1) (.self h) sub
  have whole θ := (key θ).2.summed p.1 p.2.1
  beta_reduce; rw [foldl_map]
  refine (adds_addTerms Φ (whole 0).1.terms _ _ _ (s.congr fun θ => congrArg _ ?_)).then fun _ _ _ q => .pure (fin _ _ q.1 q.2)
  have := (whole θ).2 0 .zero
  rw [Tensor.V.val, eq_nil_iff_forall_not_mem.2 fun u m => ((mem_summed p.2.1).1 m).elim fun b c => c ((key θ).1 b)] at this
  refine .trans ?_ this.symm
  rw [weighedBy, overAll_sizes (η := 0) p.1]; congr; funext η
  rw [val_onAxes sub, zipWith_map_right, zipWith_comm, ← map_uncurry_zip_eq_zipWith]; rfl
theorem goes_tell (Φ : ∀ y, Floor (I' y) lucky) (h : a.Good) (told : TellsOn I I' a A x) (takes : ∀ y, Taking (I' y) d)
    (s : StandsOn I d w r) : Goes (tell.V a A x) d w fun y d' w' => d.Like d' ∧ StandsOn (I' y) d' w' r :=
  goes_tell_at h (Walk.mono (told _ _ s.2.2) fun q _ k => ⟨k.1, _, Φ q.1, ⟨s.1, takes _, same_rider k.2 fun _ => add_right_comm ..⟩, fun _ _ => .intro⟩)
end Readable.Direct
