-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.SealedSpun
import Proofs.Prover.Source

/-! The implementation's simulator runs the provider's own provers on blank secrets. Here it may run any other provers with the same laws:
put their blank secrets beside the provider's secrets, and apply the implementation's theorem on the compiler to the union. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Blind
open FlashProve VerifiableInference

variable {T : ServiceTypes} {Safeguard Verdict Secrets Report : Type} {family : T.Mode → Iop.Protocol T.Weights Safeguard Verdict}
  {Tape : T.Mode → Type} (b a : Iop.Honest family Secrets Tape Report)

/-- The provers of `a`, with the tapes and masks of `b`. -/
abbrev like : Iop.Honest family Secrets Tape Report :=
  { b with committers := a.committers, prover := a.prover, relation := a.relation, reports := a.reports, Valid := a.Valid, blank := a.blank }

/-- The provers of `a` at all its secrets, and as the blank those of `b` at its blank. -/
def graft : Iop.Honest family (Option Secrets) Tape Report :=
  { b with
    committers := fun m x => x.elim (b.committers m b.blank) (a.committers m)
    prover := fun m x => x.elim (b.prover m b.blank) (a.prover m)
    relation := fun x => x.elim (b.relation b.blank) a.relation
    reports := fun x => x.elim (b.reports b.blank) a.reports
    Valid := fun x => x.elim False a.Valid
    blank := none }

variable {b a} {layouts : ∀ mode, Iop.ProtocolLayout (family mode).Name} {admits admits' : T.Mode → List ClientRequest → Prop}
  {leak leak' : Secrets → Batch T.Mode → PMF (Compiler.BatchLeak Report)}

theorem starts_none {s} (h : (graft b a).Starts none s) : b.Starts b.blank s := ⟨.inr rfl, h.2⟩
theorem starts_some {x s} (h : (graft b a).Starts (some x) s) : (like b a).Starts x s := ⟨.inl (h.1.resolve_right nofun), h.2⟩
theorem runs_none {s l c r} (h : (graft b a).Runs ⟨none, s, l, c, r⟩ admits) : b.Runs ⟨b.blank, s, l, c, r⟩ admits' :=
  ⟨.inr ⟨rfl, (h.1.resolve_left fun k => k.1).2⟩, h.2⟩
theorem runs_some {x s l c r} (h : (graft b a).Runs ⟨some x, s, l, c, r⟩ admits) : (like b a).Runs ⟨x, s, l, c, r⟩ admits :=
  ⟨.inl (h.1.resolve_right fun k => nomatch k.1), h.2⟩

/-- Two proofs of hiding give the same laws. -/
structure SameLaws {a : Iop.Honest family Secrets Tape Report} {o s p ε} (hb : b.Hides leak' admits' o s p ε) (ha : a.Hides leak admits o s p ε) : Prop where
  offline : HEq ha.offline hb.offline
  places : ha.places = hb.places
  online : ha.online = hb.online
  abort : ha.abort = hb.abort

theorem graft_hides {o s p ε} (hb : b.Hides leak' admits' o s p ε) (ha : (like b a).Hides leak admits o s p ε) (same : SameLaws hb ha) :
    ∃ h : (graft b a).Hides (fun x => x.elim (leak' b.blank) leak) admits o s p ε, h.abort = hb.abort := by
  obtain ⟨offline, places, online, abort, a1, a2, a3, a4, a5, a6, a7⟩ := ha
  obtain ⟨e1, e2, e3, e4⟩ := same
  obtain rfl : offline = hb.offline := eq_of_heq e1
  obtain rfl : places = hb.places := e2
  obtain rfl : online = hb.online := e3
  obtain rfl : abort = hb.abort := e4
  refine ⟨⟨hb.offline, hb.places, hb.online, hb.abort, ?_, ?_, hb.few, ?_, hb.rare, ?_, ?_⟩, rfl⟩
  · rintro (_ | x) s c p h
    exacts [hb.commitments _ s c p (starts_none h), a1 x s c p (starts_some h)]
  · rintro ⟨_ | x, s, l, c, r⟩ t h
    exacts [hb.batch ⟨b.blank, s, l, c, r⟩ t (runs_none h), a2 ⟨x, s, l, c, r⟩ t (runs_some h)]
  · rintro ⟨_ | x, s, l, c, r⟩ t h v
    exacts [v.elim, a4 ⟨x, s, l, c, r⟩ t (runs_some h) v]
  · rintro (_ | x) s c h
    exacts [hb.abortOffline _ s c (starts_none h), a6 x s c (starts_some h)]
  · rintro ⟨_ | x, s, l, c, r⟩ h
    exacts [hb.abortOnline ⟨b.blank, s, l, c, r⟩ (runs_none h), a7 ⟨x, s, l, c, r⟩ (runs_some h)]

theorem graft_noGuess {g} (hb : b.LeavesUnguessable layouts admits' g) (ha : (like b a).LeavesUnguessable layouts admits g) :
    (graft b a).LeavesUnguessable layouts admits g := by
  constructor
  · rintro (_ | x) s c h
    exacts [hb.offline _ s c (starts_none h), ha.offline x s c (starts_some h)]
  · rintro ⟨_ | x, s, l, c, r⟩ t h
    exacts [hb.online ⟨b.blank, s, l, c, r⟩ t (runs_none h), ha.online ⟨x, s, l, c, r⟩ t (runs_some h)]

theorem graft_apart (hb : b.Apart layouts) (ha : (like b a).Apart layouts) : (graft b a).Apart layouts := by
  refine ⟨hb.pieces, hb.cells, hb.names, ?_⟩
  rintro m (_ | x)
  exacts [hb.seals m b.blank, ha.seals m x]

abbrev likeDraws (d : b.Draws) : (like b a).Draws := ⟨d.sample, d.tape, d.laws⟩
abbrev graftDraws (d : b.Draws) : (graft b a).Draws := ⟨d.sample, d.tape, d.laws⟩

theorem graft_small {d : b.Draws} {sizes} (hb : (b.dress layouts d).Small admits' sizes) (ha : ((like b a).dress layouts (likeDraws d)).Small admits sizes) :
    ((graft b a).dress layouts (graftDraws d)).Small admits sizes := by
  refine ⟨hb.draws, ?_, hb.slots, ?_, ?_⟩
  · rintro m (_ | x)
    exacts [hb.oneRelease m b.blank, ha.oneRelease m x]
  · rintro (_ | x) s c h
    exacts [hb.offline b.blank s c ⟨.inr rfl, h.2⟩, ha.offline x s c ⟨.inl (h.1.resolve_right nofun), h.2⟩]
  · rintro ⟨_ | x, s, l, c, r⟩ h
    exacts [hb.online ⟨b.blank, s, l, c, r⟩ ⟨.inr ⟨rfl, (h.1.resolve_left fun k => k.1).2⟩, h.2⟩,
      ha.online ⟨x, s, l, c, r⟩ ⟨.inl (h.1.resolve_right fun k => nomatch k.1), h.2⟩]

theorem graft_within {d : b.Draws} {trees leaves} (hb : (b.dress layouts d).Within trees leaves) (ha : ((like b a).dress layouts (likeDraws d)).Within trees leaves) :
    ((graft b a).dress layouts (graftDraws d)).Within trees leaves := by
  refine ⟨hb.two, ?_, ?_⟩
  · rintro (_ | x)
    exacts [hb.offline b.blank, ha.offline x]
  · rintro m (_ | x)
    exacts [hb.online m b.blank, ha.online m x]

/-- What the compiler asks of provers beside hiding. -/
structure Fit (a : Iop.Honest family Secrets Tape Report) (layouts : ∀ mode, Iop.ProtocolLayout (family mode).Name) (d : a.Draws)
    (admits : T.Mode → List ClientRequest → Prop) (guess : ℝ≥0∞) (sizes : Compiler.ProverSizes) (trees leaves : ℕ) : Prop where
  noGuess : a.LeavesUnguessable layouts admits guess
  apart : a.Apart layouts
  small : (a.dress layouts d).Small admits sizes
  within : (a.dress layouts d).Within trees leaves

/-- The simulator of `b` simulates the service of `a`, with the implementation's error, also after earlier queries. -/
theorem crossHides {db : b.Draws} {da : a.Draws} {bounds : Compiler.HidingBounds} {sizes trees leaves}
    (hb : b.Hides leak' admits' bounds.opens bounds.serves bounds.spare bounds.abort)
    (ha : a.Hides leak admits bounds.opens bounds.serves bounds.spare bounds.abort)
    (fb : Fit b layouts db admits' bounds.guess sizes trees leaves) (fa : Fit a layouts da admits bounds.guess sizes trees leaves)
    (alike : like b a = a) (draws : da.sample = db.sample ∧ da.tape = db.tape) (same : SameLaws hb ha) (even : hb.abort = fun _ => bounds.abort)
    (guarded : (((family b.first).dress (layouts b.first)).salted).safeguard.isSome) (x) (valid : a.Valid x) (k q parts n) :
    Sealed.FromTables n ((b.laidOut layouts db trees leaves).simulator ·) ((a.laidOut layouts da trees leaves).service x) (leak x) ⟨admits, k, q, parts⟩
      (Compiler.hidingError bounds sizes (((family b.first).dress (layouts b.first)).salted).model.copies k (q + n)) := by
  obtain ⟨c, rfl⟩ : ∃ c, like b c = a := ⟨a, alike⟩
  obtain rfl : da = likeDraws db := by
    obtain ⟨s, t, _⟩ := da
    obtain ⟨rfl, rfl⟩ : s = db.sample ∧ t = db.tape := draws
    rfl
  obtain ⟨h, e'⟩ := graft_hides hb ha same
  obtain ⟨⟨z, e⟩, form⟩ := Iop.Proof.laidOutHidesAndForm h (graft_noGuess fb.noGuess fa.noGuess) (graft_apart fb.apart fa.apart)
    (graft_small fb.small fa.small) (graft_within fb.within fa.within)
  exact Sealed.core (honest := (graft b c).laidOut layouts (graftDraws db) trees leaves) (limits := ⟨admits, k, q, parts⟩) (x := some x) z (e.trans (e'.trans even)) form guarded valid n

end Proofs.Blind
