-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Join
import Proofs.Blind.LinkLaws

/-! The implementation's provers with renewals, joined with any other tables for the same plans. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Blind
open KL FlashProve FlashProve.Compiler VerifiableInference
variable {p : ℕ} [Big p]

section
open KL.Spun
variable {S : Spun p} {H : PairPlans} {L : PairLinks} {first : S.Mode} {trees : ℕ} {ε : ℝ≥0∞}

theorem spun_joint {W₀ W : S.Witnesses} (yes : S.passes) (plans : H.passes S.toPair) (m₀ : S.Meets H W₀) (m : S.Meets H W)
    (r₀ : S.Seldom H W₀ S.bareKinds id id first ε) (r : S.Seldom H W S.bareKinds id id first ε) (small : 0 < S.slots) (big : S.forest ≤ trees) :
    Joint (S.dressed H W₀ first trees) (S.dressed H W first trees) (S.tells W₀) (S.tells W) W.admits ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩ fun _ => ε := by
  have fit (W : S.Witnesses) (m : S.Meets H W) : Fit (S.customs H W S.bareKinds id id first).honest (S.laidAll H S.bareKinds id)
      (S.even H W S.bareKinds id id first) W.admits (S.guess H) S.toPair.sizes trees (2 ^ 35) :=
    ⟨S.noGuess H W S.bareKinds id id first yes plans m _, S.setApart H W S.bareKinds id id first yes,
      S.cladSmall H W S.bareKinds id id first yes small _, within_mono (S.cladWithin H W S.bareKinds id id first yes) big⟩
  exact joint_laidOut (bounds := ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩) (S.hides H W₀ S.bareKinds id id first yes plans m₀ r₀)
    (S.hides H W S.bareKinds id id first yes plans m r) (fit W₀ m₀) (fit W m) rfl ⟨rfl, rfl⟩ ⟨HEq.rfl, rfl, rfl, rfl⟩

variable (S H L trees ε) in
/-- What the tests of files and plans give. No tables occur in it. -/
structure Tested : Prop where
  yes : S.passes
  one : S.Settled
  small : 0 < S.slots
  plans : H.passes S.toPair
  links : L.passes S.toPair H
  hopes : ∃ certs tails tails', H.hopeful S.toPair certs tails ∧ (S.after H L).hopeful S.atLink.toPair certs tails' ∧
    Tailed S.toGround certs ∧ up tails.count ≤ ε ∧ up tails'.count ≤ ε
  big : S.forest ≤ trees
  big' : S.atLink.forest ≤ trees

theorem Tested.seldom (t : Tested S H L trees ε) (first) {W} (m : S.Meets H W) :
    S.Seldom H W S.bareKinds id id first ε ∧ S.atLink.Seldom (S.after H L) (W.atLink S) S.atLink.bareKinds id id first ε := by
  obtain ⟨certs, tails, tails', hopes, hopes', overflow, r, r'⟩ := t.hopes
  have a := S.seldom H W S.bareKinds id id first t.yes t.plans t.one m hopes overflow
  have b := S.atLink.seldom (S.after H L) (W.atLink S) S.bareKinds id id first (Pair.atLink_passes t.yes (some_rule t.plans m)) (of_decide_eq_true t.links).1
    (atLink_settled t.one) (atLink_meets m) hopes' overflow
  exact ⟨⟨fun x s c => (a.1 x s c).trans r, fun x u => (a.2 x u).trans r⟩, fun x s c => (b.1 x s c).trans r', fun x u => (b.2 x u).trans r'⟩

theorem Tested.linkedBy (t : Tested S H L trees ε) (first) {W} (m : S.Meets H W) {sizes} (le : SizesBelow S.toPair.sizes sizes) (le' : SizesBelow S.atLink.toPair.sizes sizes) :
    LinkedBy (S.dressed H W first trees) (S.later' H W L first trees) (S.tells W) W.admits ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩ sizes L.opens
      S.linkPlaces (S.lawOfLinks H L (S.atLink.laidAll (S.after H L) S.bareKinds id first)) := by
  have yes' : S.atLink.passes := Pair.atLink_passes t.yes (some_rule t.plans m)
  obtain ⟨⟨z, e⟩, form⟩ := laidHides first trees t.yes t.plans m (t.seldom first m).1 t.small le t.big
  obtain ⟨⟨z', e'⟩, form'⟩ := laidHides (S := S.atLink) first trees yes' (of_decide_eq_true t.links).1 (atLink_meets m) (t.seldom first m).2 t.small le' t.big'
  exact ⟨z, form, fun n => ⟨hidesLinksBy first trees t.yes t.plans t.links m rfl z z' (e'.trans e.symm).le n,
    S.formLinks H W L first _ t.yes yes' _ t.big t.big' le' form'⟩⟩

set_option maxHeartbeats 1000000 in
theorem Tested.linked (t : Tested S H L trees ε) (first) {W₀ W} (m₀ : S.Meets H W₀) (m : S.Meets H W) {sizes}
    (le : SizesBelow S.toPair.sizes sizes) (le' : SizesBelow S.atLink.toPair.sizes sizes) :
    Linked (join (S.dressed H W₀ first trees) (S.dressed H W first trees))
      (joinLater (S.dressed H W₀ first trees) (S.later' H W₀ L first trees) (S.later' H W L first trees).provers (S.later' H W L first trees).strategy)
      (fun x => x.elim (S.tells W₀ (S.dressed H W₀ first trees).blank) (S.tells W)) W.admits ⟨H.opens, H.serves, H.spare, ε, S.guess H⟩ sizes L.opens := by
  refine join_linked rfl rfl (t.linkedBy first m₀ le le') (t.linkedBy first m le le')
    (spun_joint t.yes t.plans m₀ m (t.seldom first m₀).1 (t.seldom first m).1 t.small t.big) fun n => ⟨S.linkedSide H W L first trees n, HEq.rfl, ?_⟩
  have j := spun_joint (S := S.atLink) (trees := trees) (Pair.atLink_passes t.yes (some_rule t.plans m)) (of_decide_eq_true t.links).1 (atLink_meets m₀) (atLink_meets m)
    (t.seldom first m₀).2 (t.seldom first m).2 t.small t.big'
  have j₂ := Joint.relink (T := S.dressedTypes H) (protocol := S.onceAt H L) (B := S.asOnce H W₀ L first trees) (A := S.asOnce H W L first trees)
    (Y := S.side₂ H W L first trees n) (c' := (S.side₂ H W L first trees n).committers) j
    (S.linked_eq H W₀ L first trees n) (S.linked_eq H W L first trees n) (S.both_law H W₀ L first trees n)
    (S.held_relink H W₀ L first trees n) (S.held_relink H W L first trees n) (fun _ => Eq.trans (b := 1) rfl rfl) fun _ _ => rfl
  have j₁ : Joint (S.side₁ H W₀ L first trees n) (S.side₁ H W L first trees n) (S.tells W₀) (S.tells W) W.admits ⟨H.opens, H.serves, 0, ε, S.guess H⟩ fun _ => ε := j₂
  exact j₁

theorem Tested.cross (t : Tested S H L trees ε) (first) {W₀ W} (m₀ : S.Meets H W₀) (m : S.Meets H W)
    (budget : LinkBudget) (room : budget.links * L.opens ≤ H.spare) (k q parts x) :
    ZeroKnowledgeBy (((S.dressed H W₀ first trees).linkingSimulator (S.later H W₀ L first trees) fun _ => none).within budget)
      (((S.dressed H W first trees).linkingService (S.later H W L first trees) x).within budget) (leakWithLinks (S.tells W x))
      (Limits.withLinks ⟨W.admits, k, q, parts⟩) (S.linkError H ε budget k q) := by
  rw [later_eq, later_eq]
  exact (t.linked first m₀ m (below_left _ S.atLink.toPair.sizes) (below_right S.toPair.sizes _)).cross (L' := S.later' H W L first trees) rfl rfl rfl budget room k q parts x trivial
end

section
open KL.Troupe
variable {I : Type} {w b n : ℕ} {g ε : ℝ≥0∞} {trees start : ℕ} {L : PairLinks} {K : I → PairLinks}

theorem troupe_joint (C₀ : Troupe p I) (W tables verdict) (first : C₀.Mode) (blank₀ blank : C₀.Secrets) (V₀ V : C₀.Secrets → Prop)
    {admits' admits : C₀.Mode → List ClientRequest → Prop} :
    let C : Troupe p I := { C₀ with W, tables, verdict }
    C₀.Steady w b n g ε → C.Steady w b n g ε → (∀ x m l, V₀ x ∧ admits' m l ∨ x = blank₀ ∧ l = [] → C₀.Met x m l) →
    (∀ x m l, V x ∧ admits m l ∨ x = blank ∧ l = [] → C.Met x m l) → w + n + 2 ≤ trees →
    Joint (C₀.dressed first blank₀ V₀ trees) (C.dressed first blank V trees) C₀.tells C.tells admits ⟨C₀.H.opens, C₀.H.serves, C₀.H.spare, ε, g⟩ fun _ => ε := by
  intro C r₀ r met₀ met wide
  exact joint_laidOut (T := C₀.kinds (C₀.S.Both C₀.H)) (family := C₀.strings.at (T := C₀.kinds (C₀.S.Both C₀.H))) (layouts := C₀.laidAll)
    (b := (C₀.customs first blank₀ V₀).honest) (a := (C.customs first blank V).honest)
    (db := C₀.even first blank₀ _) (da := C.even first blank _) (admits' := admits') (admits := admits)
    (bounds := ⟨C₀.H.opens, C₀.H.serves, C₀.H.spare, ε, g⟩) (r₀.hides first blank₀ met₀) (r.hides (C := C) first blank met)
    ⟨r₀.noGuess first blank₀, r₀.setApart first blank₀, r₀.cladSmall first blank₀, r₀.cladWithin first blank₀ wide⟩
    ⟨r.noGuess (C := C) first blank, r.setApart (C := C) first blank, r.cladSmall (C := C) first blank, r.cladWithin (C := C) first blank wide⟩
    rfl ⟨rfl, rfl⟩ ⟨HEq.rfl, rfl, rfl, rfl⟩

theorem troupe_linkedBy {C : Troupe p I} (first blank) {V admits} (r : C.Steady w b n g ε) (r' : (C.atLink L K).Steady w b n g ε) (links : L.passes C.S.toPair C.H)
    (met : ∀ x m l, V x ∧ admits m l ∨ x = blank ∧ l = [] → C.Met x m l) (wide : w + n + 2 ≤ trees)
    (le : C.S.toPair.sizes.start ≤ start ∧ (Spun.atLink C.S).toPair.sizes.start ≤ start) :
    LinkedBy (C.dressed first blank V trees) (C.later' L first blank V trees) C.tells admits ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩
      ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ L.opens (Spun.linkPlaces C.S) (Spun.lawOfLinks C.S C.H L ((C.atLink L K).laidAll first)) := by
  obtain ⟨⟨h, e⟩, form⟩ := r.laidHides first blank trees met wide le.1
  obtain ⟨⟨h', e'⟩, form'⟩ := Steady.laidHides (C := C.atLink L K) first blank trees (V := V) (admits := admits) r' met wide le.2
  exact ⟨h, form, fun count => ⟨r.hidesLinksBy first blank trees r' links rfl h h' (e'.trans e.symm).le count,
    C.formLinks L K first blank V trees r.one.base.1.passes r'.one.base.1.passes _ (r.cladWithin first blank wide) (r'.cladWithin first blank wide) le.2 form'⟩⟩

set_option maxHeartbeats 1000000 in
theorem troupe_linked (C₀ : Troupe p I) (W tables verdict) (first : C₀.Mode) (blank₀ blank : C₀.Secrets) (V₀ V : C₀.Secrets → Prop)
    {admits : C₀.Mode → List ClientRequest → Prop} :
    let C : Troupe p I := { C₀ with W, tables, verdict }
    C₀.Steady w b n g ε → (C₀.atLink L K).Steady w b n g ε → C.Steady w b n g ε → (C.atLink L K).Steady w b n g ε → L.passes C₀.S.toPair C₀.H →
    (∀ m, C₀.Met blank₀ m []) → (∀ x m l, V x ∧ admits m l ∨ x = blank ∧ l = [] → C.Met x m l) → w + n + 2 ≤ trees →
    C₀.S.toPair.sizes.start ≤ start ∧ (Spun.atLink C₀.S).toPair.sizes.start ≤ start →
    Linked (join (C₀.dressed first blank₀ V₀ trees) (C.dressed first blank V trees))
      (joinLater (C₀.dressed first blank₀ V₀ trees) (C₀.later' L first blank₀ V₀ trees) (C.later' L first blank V trees).provers (C.later' L first blank V trees).strategy)
      (fun x => x.elim (C₀.tells (C₀.dressed first blank₀ V₀ trees).blank) C.tells) admits ⟨C₀.H.opens, C₀.H.serves, C₀.H.spare, ε, g⟩
      ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ L.opens := by
  intro C r₀ r₀' r r' links idle met wide le
  have met₀ : ∀ x m (l : List ClientRequest), V₀ x ∧ False ∨ x = blank₀ ∧ l = [] → C₀.Met x m l := by rintro y m l (⟨-, ⟨⟩⟩ | ⟨rfl, rfl⟩); exact idle m
  refine join_linked (L' := C.later' L first blank V trees) rfl rfl (troupe_linkedBy (admits := fun _ _ => False) first blank₀ r₀ r₀' links met₀ wide le) (troupe_linkedBy (C := C) first blank r r' links met wide le)
    (troupe_joint C₀ W tables verdict first blank₀ blank V₀ V r₀ r met₀ met wide) fun k => ⟨C.linkedSide L first blank V trees k, HEq.rfl, ?_⟩
  have j := troupe_joint (C₀.atLink L K) (Spun.Witnesses.atLink C₀.S W) tables verdict first blank₀ blank V₀ V (admits' := fun _ _ => False) (admits := admits) r₀' r' met₀ met wide
  have j₂ := Joint.relink (T := C₀.dressedTypes) (protocol := C₀.onceAt L K) (B := C₀.asOnce L K first blank₀ V₀ trees) (A := C.asOnce L K first blank V trees)
    (Y := C.side₂ L K first blank V trees k) (c' := (C.side₂ L K first blank V trees k).committers) j
    (C₀.linked_eq L K first blank₀ V₀ trees k) (C.linked_eq L K first blank V trees k) (C₀.both_law L K first blank₀ V₀ trees k)
    (C₀.held_relink L K first blank₀ V₀ trees k) (C.held_relink L K first blank V trees k) (fun _ => Eq.trans (b := 1) rfl rfl) fun _ _ => rfl
  have j₁ : Joint (C₀.side₁ L first blank₀ V₀ trees k) (C.side₁ L first blank V trees k) C₀.tells C.tells admits ⟨C₀.H.opens, C₀.H.serves, 0, ε, g⟩ fun _ => ε := j₂
  exact j₁
end

end Proofs.Blind
