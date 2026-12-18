-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/FamilyL.lean: the setup's one-time proofs and those of all links as one object, drawn ahead, and its domination at any places within the budgets.
-/
import Face.HidesLinks
import Hide.Twin2.Exchange
import Hide.Twin2.Overload
import Hide.Twin2.Salts

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference

variable {F O V : Type}

/-- One draw for each number of the list, each by its own law. -/
def drawsBy [Inhabited O] (q : ℕ → PMF O) : List ℕ → PMF (ℕ → O)
  | [] => PMF.pure fun _ => default
  | m :: l => (drawsBy q l).bind fun τ => (q m).map (Function.update τ m)

/-- The objects of the draws. -/
def objectsOf [Inhabited O] (l : List ℕ) (object : ℕ → F → O) (σ : ℕ → F) : ℕ → O := fun m => if m ∈ l then object m (σ m) else default

theorem family_sum [Inhabited F] [Inhabited O] (law : PMF F) (kept : ℕ → F → Prop) (object : ℕ → F → O) (q : ℕ → PMF O) (cut : ℕ → O → V) : ∀ (l : List ℕ), l.Nodup →
    (∀ m ∈ l, Dominated law (kept m) (cut m ∘ object m) ((q m).map (cut m))) → ∀ g : (ℕ → O) → ℝ≥0∞, (∀ a a', (∀ m, cut m (a m) = cut m (a' m)) → g a = g a') →
      avg (draws law l) (fun σ => if ∀ m ∈ l, kept m (σ m) then g (objectsOf l object σ) else 0) ≤ avg (drawsBy q l) g
  | [], _, _, g, _ => by
    rw [draws, drawsBy, avg_pure, avg_pure, if_pos nofun]
    exact le_rfl
  | a :: l, nodup, dominated, g, reads => by
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    rw [draws, drawsBy, avg_bind, avg_bind]
    refine le_trans (avg_mono _ fun σ _ => ?_) (family_sum law kept object q cut l nodup (fun m mem => dominated m (List.mem_cons_of_mem _ mem)) _ fun τ τ' same => ?_)
    · rw [avg_map, avg_map]
      have objects (x : F) : objectsOf (a :: l) object (Function.update σ a x) = Function.update (objectsOf l object σ) a (object a x) := funext fun m => by
        by_cases e : m = a
        · subst e; simp [objectsOf]
        · simp [objectsOf, e]
      have each (x : F) : (∀ m ∈ a :: l, kept m (Function.update σ a x m)) ↔ kept a x ∧ ∀ m ∈ l, kept m (σ m) := by
        rw [List.forall_mem_cons, Function.update_self]
        exact and_congr_right fun _ => forall₂_congr fun m mem => by rw [Function.update_of_ne fun e : m = a => new (e ▸ mem)]
      refine le_trans (avg_mono _ (g := fun x => if kept a x ∧ ∀ m ∈ l, kept m (σ m) then g (Function.update (objectsOf l object σ) a (object a x)) else 0) fun x _ =>
        le_of_eq (@if_congr _ _ _ (_) (_) _ _ _ _ (by convert each x) (congrArg g (by convert objects x)) rfl)) ?_
      split_ifs with all
      · have := Dominated.sum (dominated a List.mem_cons_self) (g := fun y => g (Function.update (objectsOf l object σ) a y)) fun y y' e => reads _ _ fun m => by
          by_cases same : m = a
          · subst same; simpa using e
          · simp [same]
        rw [keptLaw_sum] at this
        simpa only [avg, and_iff_left all] using this
      · exact avg_le _ fun x _ => (if_neg fun both => all both.2).le
    · simp only [avg_map]
      refine congrArg _ (funext fun y => reads _ _ fun m => ?_)
      by_cases e : m = a
      · subst e; simp
      · simpa [e] using same m

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {honest : Honest protocol Secrets Tape Report} {later : LinkStrategies protocol Secrets Tape}
  {leak admits bounds} {hides : honest.Hides leak admits bounds} {links opens : ℕ} (linked : honest.HidesLinks later hides links opens)

instance : Inhabited later.Fresh := ⟨(lawOf later.draw).support_nonempty.choose⟩

variable (honest) in
/-- The one-time proofs by life: 0 the setup, then the links. -/
abbrev Family : Type := ℕ → List (Offline (protocol honest.first).Name)

variable (secrets : Secrets) (string : List Bytes) (coins : ℕ → ℕ → SetupCoins)

variable (honest later links) in
/-- The randomness of the setup and of all links. -/
def aheadLaw : PMF (T.Randomness × (ℕ → later.Fresh)) := (lawOf honest.sample).bind fun r => (draws (lawOf later.draw) (List.range' 1 links)).map (r, ·)

variable (honest later links) in
/-- All one-time proofs are kept. "coins" gives the coins by life. -/
def KeptAll (x : T.Randomness × (ℕ → later.Fresh)) : Prop := honest.KeptOffline honest.first secrets string (coins 0) x.1 ∧
  ∀ m ∈ List.range' 1 links, (honest.afterLink later m (x.2 m)).KeptOffline honest.first secrets string (coins m) x.1

variable (honest later links) in
def familyOf (x : T.Randomness × (ℕ → later.Fresh)) : Family honest :=
  Function.update (objectsOf (List.range' 1 links) (fun m fresh => (honest.afterLink later m fresh).offline honest.first secrets string (coins m) x.1) x.2) 0
    (honest.offline honest.first secrets string (coins 0) x.1)

/-- What a link is given of the setup. -/
def knownTo (m : ℕ) (setup : List (Offline (protocol honest.first).Name)) := cutAt (fun i copy => if copy = 0 then linked.places m string (coins m) i else ∅) setup

/-- The family without secrets. -/
def familyLaw : PMF (Family honest) := (hides.offline string (coins 0)).bind fun setup =>
  (drawsBy (fun m => linked.law m string (coins m) (knownTo linked string coins m setup)) (List.range' 1 links)).map (Function.update · 0 setup)

/-- The places read by life; in the setup also the anchors' places of all links. -/
def placesL (read : ℕ → ℕ → ℕ → Finset ℕ) (life i copy : ℕ) : Finset ℕ :=
  if life = 0 ∧ copy = 0 then ((List.range' 1 links).toFinset.biUnion fun m => linked.places m string (coins m) i) ∪ read life i copy else read life i copy

theorem placesL_more (read : ℕ → ℕ → ℕ → Finset ℕ) (life i copy : ℕ) : read life i copy ⊆ placesL linked string coins read life i copy := by
  unfold placesL; split_ifs; exacts [Finset.subset_union_right, subset_rfl]

theorem placesL_mono (read read' : ℕ → ℕ → ℕ → Finset ℕ) (le : ∀ life i copy, read life i copy ⊆ read' life i copy) (life i copy : ℕ) :
    placesL linked string coins read life i copy ⊆ placesL linked string coins read' life i copy := by
  unfold placesL; split_ifs; exacts [Finset.union_subset_union_right (le ..), le ..]

/-- Two families agree where they are read. -/
def SameL (read : ℕ → ℕ → ℕ → Finset ℕ) (o o' : Family honest) : Prop := ∀ life, cutAt (placesL linked string coins read life) (o life) = cutAt (placesL linked string coins read life) (o' life)

variable {secrets string coins}

/-- **The premise "under" of the exchange, with links.** -/
theorem family_under (starts : honest.Starts secrets string) (same : ∀ m i, (coins m i).root = (coins 0 i).root ∧ (coins m i).point = (coins 0 i).point) (room : links * opens ≤ bounds.spare)
    {read : ℕ → ℕ → ℕ → Finset ℕ} (within : ∀ life i copy, (read life i copy).card ≤ if copy = 0 then 0 else bounds.opens * bounds.serves)
    (g : Family honest → ℝ≥0∞) (reads : ∀ o o', SameL linked string coins read o o' → g o = g o') :
    ∑' o, keptLaw (aheadLaw honest later links) (KeptAll honest later links secrets string coins) (familyOf honest later links secrets string coins) (some o) * g o ≤
      ∑' o, familyLaw linked string coins o * g o := by
  let G (setup : List (Offline (protocol honest.first).Name)) : ℝ≥0∞ :=
    avg (drawsBy (fun m => linked.law m string (coins m) (knownTo linked string coins m setup)) (List.range' 1 links)) fun τ => g (Function.update τ 0 setup)
  have budget : InBudget bounds (placesL linked string coins read 0) := fun i copy => by
    by_cases zero : copy = 0
    · simp only [placesL, zero, and_self, if_true, Finset.card_eq_zero.1 (Nat.le_zero.1 (within 0 i 0)), Finset.union_empty]
      refine (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ opens fun m _ => linked.few _ _ _ _)).trans (le_trans ?_ room)
      exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (by simp))
    · simpa only [placesL, zero, and_false, if_false] using within 0 i copy
  have last := commitments_under hides (coins 0) starts (fun _ : Unit => placesL linked string coins read 0) () budget G fun o o' e => by
    have known (l : List ℕ) (sub : ∀ m ∈ l, m ∈ List.range' 1 links) : drawsBy (fun m => linked.law m string (coins m) (knownTo linked string coins m o)) l =
        drawsBy (fun m => linked.law m string (coins m) (knownTo linked string coins m o')) l := by
      induction l with
      | nil => rfl
      | cons m l ih =>
        have : knownTo linked string coins m o = knownTo linked string coins m o' := cutAt_mono (fun i copy => by
          by_cases zero : copy = 0
          · simp only [placesL, zero, and_self, if_true]
            exact (Finset.subset_biUnion_of_mem (fun m => linked.places m string (coins m) i) (List.mem_toFinset.2 (sub m List.mem_cons_self))).trans Finset.subset_union_left
          · simp [zero]) e
        rw [drawsBy, drawsBy, ih fun m mem => sub m (List.mem_cons_of_mem _ mem), this]
    simp only [G, known _ fun _ mem => mem]
    refine congrArg _ (funext fun τ => reads _ _ fun life => ?_)
    by_cases zero : life = 0
    · subst zero; simpa using e
    · simp [zero]
  rw [keptLaw_sum] at last ⊢
  refine le_trans ((avg_bind _ _ _).trans_le (avg_mono _ fun r drawn => ?_)) (last.trans_eq ((avg_bind _ _ _).trans (congrArg _ (funext fun setup => avg_map _ _ _))).symm)
  rw [avg_map]
  split_ifs with kept
  · refine le_trans (avg_mono _ fun σ _ => le_of_eq ?_) (family_sum (lawOf later.draw) (fun m fresh => (honest.afterLink later m fresh).KeptOffline honest.first secrets string (coins m) r)
      (fun m fresh => (honest.afterLink later m fresh).offline honest.first secrets string (coins m) r) _ (fun m => cutAt (read m)) _ List.nodup_range'
      (fun m mem => linked.link m (by have := List.mem_range'_1.1 mem; exact ⟨this.1, by omega⟩) secrets string (coins 0) (coins m) r (read m) ⟨starts, drawn, kept, same m⟩ (within m))
      (fun τ => g (Function.update τ 0 (honest.offline honest.first secrets string (coins 0) r))) fun a a' e => reads _ _ fun life => ?_)
    · simp only [KeptAll, kept, true_and]
      rfl
    · by_cases zero : life = 0
      · subst zero; simp
      · have : placesL linked string coins read life = read life := by funext i copy; simp [placesL, zero]
        simpa [zero, this] using e life
  · exact avg_le _ fun σ _ => (if_neg fun both => kept both.1).le

end FlashProve.Compiler.Twin
