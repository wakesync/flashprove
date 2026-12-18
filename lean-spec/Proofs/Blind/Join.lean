-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Graft

/-! The graft for compiled provers, and for their renewals. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Blind
open FlashProve FlashProve.Compiler VerifiableInference

section
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {Tape : T.Mode → Type} (B A : Honest protocol Secrets Tape Report) (L : LinkStrategies protocol Secrets Tape)
  (P : ∀ mode, Secrets → T.Randomness → ℕ → L.Fresh → LinkProver (protocol mode).Name × LinkProver (protocol mode).Name)
  (Q : ∀ mode, Secrets → T.Randomness → L.Fresh → Tape mode → List (List Token × List Token) → (protocol mode).Prover)

/-- The provers of `A`, with the tapes and masks of `B`. -/
abbrev akin : Honest protocol Secrets Tape Report :=
  { B with committers := A.committers, strategy := A.strategy, relation := A.relation, reports := A.reports, Valid := A.Valid, blank := A.blank }
abbrev akinLater : LinkStrategies protocol Secrets Tape := { L with provers := P, strategy := Q }

/-- The provers of `A` at all its secrets, and as the blank those of `B` at its blank. -/
def join : Honest protocol (Option Secrets) Tape Report where
  committers m x := x.elim (B.committers m B.blank) (A.committers m)
  strategy m x := x.elim (B.strategy m B.blank) (A.strategy m)
  slot := B.slot
  seededTape := B.seededTape
  sample := B.sample
  first := B.first
  relation x := x.elim (B.relation B.blank) A.relation
  reports x := x.elim (B.reports B.blank) A.reports
  verdictOf := B.verdictOf
  Valid x := x.elim False A.Valid
  blank := none
  masks := B.masks
  verdictMasks := B.verdictMasks
abbrev joinLater : LinkStrategies protocol (Option Secrets) Tape :=
  ⟨L.links, L.Fresh, L.draw, fun m x => x.elim (L.provers m B.blank) (P m), fun m x => x.elim (L.strategy m B.blank) (Q m)⟩

theorem join_linkingSimulator (table) : (join B A).linkingSimulator (joinLater B L P Q) table = B.linkingSimulator L table := rfl
theorem join_linkingService (x) : (join B A).linkingService (joinLater B L P Q) (some x) = (akin B A).linkingService (akinLater L P Q) x := rfl

theorem honest_ext {X Y : Honest protocol Secrets Tape Report} (c : ∀ m x, X.committers m x = Y.committers m x) (s : ∀ m x, X.strategy m x = Y.strategy m x)
    (rest : { X with committers := Y.committers, strategy := Y.strategy } = Y) : X = Y := by
  rw [← funext₂ c, ← funext₂ s] at rest; exact rest

theorem join_atLink (n) : (join B A).atLink (joinLater B L P Q) n = join (B.atLink L n) ((akin B A).atLink (akinLater L P Q) n) :=
  honest_ext (by rintro m (_ | x) <;> rfl) (by rintro m (_ | x) <;> rfl) rfl

/-- The two provers hide with the same laws. -/
def Joint (leak' leak : Secrets → Batch T.Mode → PMF (BatchLeak Report)) (admits : T.Mode → List ClientRequest → Prop) (bounds : HidingBounds)
    (abort : List Bytes → ℝ≥0∞) : Prop :=
  ∃ h : (join B A).Hides (fun x => x.elim (leak' B.blank) leak) admits bounds, h.abort = abort

variable {B A L P Q} {admits admits' : T.Mode → List ClientRequest → Prop} {leak leak' : Secrets → Batch T.Mode → PMF (BatchLeak Report)}

theorem join_form {sizes} (hb : B.Form admits' sizes) (ha : (akin B A).Form admits sizes) : (join B A).Form admits sizes := by
  refine ⟨⟨hb.draws, ?_, hb.slots, ?_, ?_⟩, ?_, ?_⟩
  · rintro m (_ | x)
    exacts [hb.oneRelease m B.blank, ha.oneRelease m x]
  · rintro (_ | x) s c h
    exacts [hb.offline B.blank s c ⟨.inr rfl, h.2⟩, ha.offline x s c ⟨.inl (h.1.resolve_right nofun), h.2⟩]
  · rintro ⟨_ | x, s, l, c, r⟩ h
    exacts [hb.online ⟨B.blank, s, l, c, r⟩ ⟨.inr ⟨rfl, (h.1.resolve_left fun k => k.1).2⟩, h.2⟩,
      ha.online ⟨x, s, l, c, r⟩ ⟨.inl (h.1.resolve_right fun k => nomatch k.1), h.2⟩]
  · rintro (_ | x)
    exacts [hb.saltsOffline B.blank, ha.saltsOffline x]
  · rintro m (_ | x)
    exacts [hb.saltsOnline m B.blank, ha.saltsOnline m x]

theorem join_formLinks {sizes links} (hb : B.FormLinks L links admits' sizes) (ha : (akin B A).FormLinks (akinLater L P Q) links admits sizes) :
    (join B A).FormLinks (joinLater B L P Q) links admits sizes := by
  refine ⟨fun n h => ?_, ?_, ?_⟩
  · rw [join_atLink]; exact join_form (hb.after n h) (ha.after n h)
  · rintro (_ | x)
    exacts [hb.saltsBefore B.blank, ha.saltsBefore x]
  · rintro n h (_ | x)
    exacts [hb.saltsOfLink n h B.blank, ha.saltsOfLink n h x]

theorem join_hidesLinks {bounds links opens} {hb : B.Hides leak' admits' bounds} {ha : (akin B A).Hides leak admits bounds}
    (h : (join B A).Hides (fun x => x.elim (leak' B.blank) leak) admits bounds)
    (after : ∀ n, Joint (B.atLink L n) ((akin B A).atLink (akinLater L P Q) n) leak' leak admits { bounds with spare := 0 } h.abort)
    (qb : B.HidesLinks L hb links opens) (qa : (akin B A).HidesLinks (akinLater L P Q) ha links opens)
    (places : qa.places = qb.places) (law : qa.law = qb.law) : Nonempty ((join B A).HidesLinks (joinLater B L P Q) h links opens) := by
  have after (n) : ∃ k : ((join B A).atLink (joinLater B L P Q) n).Hides (fun x => x.elim (leak' B.blank) leak) admits { bounds with spare := 0 },
      k.abort = h.abort := by rw [join_atLink]; exact after n
  choose after same using after
  obtain ⟨_, _, p, _, l, link, leaves⟩ := qa
  obtain rfl : p = qb.places := places
  obtain rfl : l = qb.law := law
  refine ⟨fun n _ => after n, fun n _ => (same n).le, qb.places, qb.few, qb.law, ?_, ?_⟩
  · rintro n i (_ | x) s u c r shown k
    exacts [qb.link n i B.blank s u c r shown ⟨⟨.inr rfl, k.1.2⟩, k.2, k.3, k.4⟩, link n i x s u c r shown ⟨⟨.inl (k.1.1.resolve_right nofun), k.1.2⟩, k.2, k.3, k.4⟩]
  · rintro n i (_ | x) s u c r k
    exacts [qb.leaves n i B.blank s u c r ⟨⟨.inr rfl, k.1.2⟩, k.2, k.3, k.4⟩, leaves n i x s u c r ⟨⟨.inl (k.1.1.resolve_right nofun), k.1.2⟩, k.2, k.3, k.4⟩]

/-- All that the implementation's theorems on renewals ask. -/
def Linked (X : Honest protocol Secrets Tape Report) (L : LinkStrategies protocol Secrets Tape) (leak : Secrets → Batch T.Mode → PMF (BatchLeak Report))
    (admits : T.Mode → List ClientRequest → Prop) (bounds : HidingBounds) (sizes : ProverSizes) (opens : ℕ) : Prop :=
  ∃ h : X.Hides leak admits bounds, h.abort = (fun _ => bounds.abort) ∧ X.Form admits sizes ∧
    ∀ links, Nonempty (X.HidesLinks L h links opens) ∧ X.FormLinks L links admits sizes

/-- The same, with the given laws for links. -/
def LinkedBy (X : Honest protocol Secrets Tape Report) (L : LinkStrategies protocol Secrets Tape) (leak : Secrets → Batch T.Mode → PMF (BatchLeak Report))
    (admits : T.Mode → List ClientRequest → Prop) (bounds : HidingBounds) (sizes : ProverSizes) (opens : ℕ)
    (places : ℕ → List Bytes → (ℕ → SetupCoins) → ℕ → Finset ℕ) {α : Type} (law : α) : Prop :=
  ∃ h : X.Hides leak admits bounds, X.Form admits sizes ∧
    ∀ links, (∃ q : X.HidesLinks L h links opens, q.places = places ∧ HEq q.law law) ∧ X.FormLinks L links admits sizes

theorem join_linked {L' bounds sizes opens places} {α : Type} {law : α} (alike : akin B A = A) (later : akinLater L P Q = L')
    (hb : LinkedBy B L leak' admits' bounds sizes opens places law) (ha : LinkedBy A L' leak admits bounds sizes opens places law)
    (joint : Joint B A leak' leak admits bounds fun _ => bounds.abort)
    (after : ∀ n, ∃ A', HEq A' (A.atLink L' n) ∧ Joint (B.atLink L n) A' leak' leak admits { bounds with spare := 0 } fun _ => bounds.abort) :
    Linked (join B A) (joinLater B L P Q) (fun x => x.elim (leak' B.blank) leak) admits bounds sizes opens := by
  obtain ⟨C, rfl⟩ : ∃ C, akin B C = A := ⟨A, alike⟩
  subst later
  obtain ⟨h, e⟩ := joint
  obtain ⟨hb, fb, lb⟩ := hb
  obtain ⟨ha, fa, la⟩ := ha
  refine ⟨h, e, join_form fb fa, fun links => ⟨?_, join_formLinks (lb links).2 (la links).2⟩⟩
  obtain ⟨qb, b1, b2⟩ := (lb links).1
  obtain ⟨qa, a1, a2⟩ := (la links).1
  refine join_hidesLinks h (fun n => ?_) qb qa (a1.trans b1.symm) (eq_of_heq (a2.trans b2.symm))
  obtain ⟨A', same, j⟩ := after n
  obtain rfl := eq_of_heq same
  rw [e]; exact j

/-- The simulator of `B` simulates the service of `A` with renewals, with the implementation's error. -/
theorem Linked.cross {L' bounds sizes opens} (h : Linked (join B A) (joinLater B L P Q) (fun x => x.elim (leak' B.blank) leak) admits bounds sizes opens)
    (alike : akin B A = A) (later : akinLater L P Q = L') (guarded : (protocol B.first).safeguard.isSome)
    (budget : LinkBudget) (room : budget.links * opens ≤ bounds.spare) (k q parts x) (valid : A.Valid x) :
    ZeroKnowledgeBy ((B.linkingSimulator L fun _ => none).within budget) ((A.linkingService L' x).within budget) (leakWithLinks (leak x))
      (Limits.withLinks ⟨admits, k, q, parts⟩) (hidingErrorWithLinks bounds sizes (protocol B.first).model.copies budget k q) := by
  obtain ⟨h, -, form, l⟩ := h
  obtain ⟨⟨l⟩, forms⟩ := l budget.links
  have z := Twin2.atAllL (join B A) (joinLater B L P Q) ⟨admits, k, q, parts⟩ budget h form l forms room (.inr guarded) (some x) valid
  rw [join_linkingSimulator, join_linkingService, alike, later] at z
  exact z

theorem Joint.relink {R : Type} {a : ∀ mode, Committed (protocol mode).Name T.Weights × Option (Committed (protocol mode).Name Safeguard)}
    {sample : RandomizedOracleAlgorithm R} {c c' : ∀ mode, Secrets → R → (KL.upon a mode).Committers} {φ : R → T.Randomness} {bounds abort}
    {X Y : Honest (T := { T with Randomness := R }) (KL.upon a) Secrets Tape Report} (joint : Joint B A leak' leak admits bounds abort)
    (eX : X = KL.relink B a sample c φ) (eY : Y = KL.relink A a sample c' φ) (law : (lawOf sample).map φ = lawOf B.sample)
    (held : ∀ mode s string coins r, (KL.relink B a sample c φ).held mode s string coins r = (B.held mode s string coins (φ r)).map KL.markHeld)
    (held' : ∀ mode s string coins r, (KL.relink A a sample c' φ).held mode s string coins r = (A.held mode s string coins (φ r)).map KL.markHeld)
    (copies : ∀ mode, (a mode).1.copies = (protocol mode).model.copies) (guards : ∀ mode, (a mode).2.isSome → (protocol mode).safeguard.isSome) :
    Joint (T := { T with Randomness := R }) X Y leak' leak admits bounds abort := by
  subst eX eY
  obtain ⟨h, rfl⟩ := joint
  have e : join (T := { T with Randomness := R }) (KL.relink B a sample c φ) (KL.relink A a sample c' φ) = KL.relink (join B A) a sample (fun m x => x.elim (c m B.blank) (c' m)) φ :=
    honest_ext (T := { T with Randomness := R }) (fun _ _ => rfl) (by rintro m (_ | x) <;> rfl) rfl
  unfold Joint; rw [e]
  refine KL.relink_hides (B := join B A) law ?_ copies h guards
  rintro m (_ | x)
  exacts [held m B.blank, held' m x]
end

theorem joint_laidOut {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {family : T.Mode → Iop.Protocol T.Weights Safeguard Verdict}
    {Tape : T.Mode → Type} {b a : Iop.Honest family Secrets Tape Report} {layouts admits admits' leak leak'}
    {db : b.Draws} {da : a.Draws} {bounds : HidingBounds} {sizes trees leaves}
    (hb : b.Hides leak' admits' bounds.opens bounds.serves bounds.spare bounds.abort)
    (ha : a.Hides leak admits bounds.opens bounds.serves bounds.spare bounds.abort)
    (fb : Fit b layouts db admits' bounds.guess sizes trees leaves) (fa : Fit a layouts da admits bounds.guess sizes trees leaves)
    (alike : like b a = a) (draws : da.sample = db.sample ∧ da.tape = db.tape) (same : SameLaws hb ha) :
    Joint (b.laidOut layouts db trees leaves) (a.laidOut layouts da trees leaves) leak' leak admits bounds hb.abort := by
  obtain ⟨c, rfl⟩ : ∃ c, like b c = a := ⟨a, alike⟩
  obtain rfl : da = likeDraws db := by
    obtain ⟨s, t, _⟩ := da
    obtain ⟨rfl, rfl⟩ : s = db.sample ∧ t = db.tape := draws
    rfl
  obtain ⟨h⟩ := graft_hides hb ha same
  have ab := same.abort
  let h' : (graft b c).Hides (fun x => x.elim (leak' b.blank) leak) admits bounds.opens bounds.serves bounds.spare bounds.abort := { h with
    abort := hb.abort, rare := hb.rare
    abortOffline := by
      rintro (_ | x) s c k
      exacts [hb.abortOffline _ s c (starts_none k), ab ▸ ha.abortOffline x s c (starts_some k)]
    abortOnline := by
      rintro ⟨_ | x, s, l, c, r⟩ k
      exacts [hb.abortOnline ⟨b.blank, s, l, c, r⟩ (runs_none k), ab ▸ ha.abortOnline ⟨x, s, l, c, r⟩ (runs_some k)] }
  have e : join (b.laidOut layouts db trees leaves) ((like b c).laidOut layouts (likeDraws db) trees leaves) =
      (graft b c).laidOut layouts (graftDraws db) trees leaves :=
    honest_ext (by rintro m (_ | x) <;> rfl) (by rintro m (_ | x) <;> rfl) rfl
  unfold Joint; rw [e]
  exact (Iop.Proof.laidOutHidesAndForm h' (graft_noGuess fb.noGuess fa.noGuess) (graft_apart fb.apart fa.apart)
    (graft_small fb.small fa.small) (graft_within fb.within fa.within)).1

end Proofs.Blind
