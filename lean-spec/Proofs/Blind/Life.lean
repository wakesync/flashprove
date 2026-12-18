-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Graft

/-! The graft for one copy of a site: the provers of one choice of tables, with those of another as the blank. -/

set_option backward.do.legacy true
set_option maxHeartbeats 1000000
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits.Life
open VerifiableInference Ride Star
variable {R Tail X : Type}

/-- What a life does with its secrets. -/
structure Side (A : Life R Tail) (X : Type) where
  bare : Honest (fun m => on (A.Q m) (A.rounds m) A.pieces A.model A.guard) X A.Tape R
  told : X → VerifiableInference.Batch A.T.Mode → BatchLeak R
  admits : A.T.Mode → List ClientRequest → Prop
  word : Bool → X → Tail → List Bytes → ℕ → Bytes
  answer : Bool → X → Tail → List Bytes → Bytes → Bytes
  copy : Bool → X → A.T.Randomness → List Bytes → ℕ → Bytes
  tries : Bool → X → Tail → A.T.Randomness → List Bytes → Bytes → Attempts ℕ (Bytes × (ℕ → Bytes))

variable (A : Life R Tail) (s : A.Side X)

abbrev wear : Life R Tail :=
  { A with
    Secrets := X, told := s.told, admits := s.admits, word := s.word, answer := s.answer, copy := s.copy, tries := s.tries
    bare := { A.bare with
      committers := s.bare.committers, strategy := s.bare.strategy, relation := s.bare.relation, reports := s.bare.reports, Valid := s.bare.Valid, blank := s.bare.blank } }

abbrev graft : Life R Tail :=
  { A with
    Secrets := Option X, admits := s.admits
    told := fun x => x.elim (A.told A.bare.blank) s.told
    word := fun c x => x.elim (A.word c A.bare.blank) (s.word c)
    answer := fun c x => x.elim (A.answer c A.bare.blank) (s.answer c)
    copy := fun c x => x.elim (A.copy c A.bare.blank) (s.copy c)
    tries := fun c x => x.elim (A.tries c A.bare.blank) (s.tries c)
    bare := { A.bare with
      committers := fun m x => x.elim (A.bare.committers m A.bare.blank) (s.bare.committers m)
      strategy := fun m x => x.elim (A.bare.strategy m A.bare.blank) (s.bare.strategy m)
      relation := fun x => x.elim (A.bare.relation A.bare.blank) s.bare.relation
      reports := fun x => x.elim (A.bare.reports A.bare.blank) s.bare.reports
      Valid := fun x => x.elim False s.bare.Valid
      blank := none } }

def Beside (law : List Bytes → (Bool → SetupCoins) → (Bool → ℕ → Bytes) → (Bool → Bytes) → PMF (Bool → Offline ℕ)) (n : ℕ) : Prop :=
  ∀ x (t : Bool → Tail) s (z : Bool → SetupCoins) (places : Bool → Finset ℕ), (∀ c, (places c).card ≤ n) → let cut (f : Bool → Offline ℕ) c := (f c).at (Rider.only (places c))
    Dominated (lawOf A.bare.sample) (fun o => ∀ c, ((A.held c x (t c) o s (z c)).play (z c).tosses).result.2) (fun o => cut fun c => (A.held c x (t c) o s (z c)).offline (z c).tosses)
      ((law s z (fun c => A.seen c x (t c) s (z c).tosses) fun c => A.answer c x (t c) s (digestBytes (z c).point)).map cut)

variable {A s}

theorem graft_good [Fintype Tail] [Nonempty Tail] {bounds sizes moves once asks V a law} (b : (A.narrow V a).Good bounds sizes moves once asks) (g : (A.wear s).Good bounds sizes moves once asks)
    (hides : ∃ h : (A.graft s).bare.Hides (fun x b => PMF.pure ((A.graft s).told x b)) s.admits bounds, ∀ s, h.abort s ≤ bounds.abort)
    (lb : A.Beside law (bounds.opens * bounds.serves)) (lg : (A.wear s).Beside law (bounds.opens * bounds.serves)) :
    Nonempty ((A.graft s).Good bounds sizes moves once asks) := by
  obtain ⟨hides, rare⟩ := hides
  refine ⟨hides, rare, ⟨b.small.draws, ?_, b.small.slots, ?_, ?_⟩, ⟨b.within.two, ?_, ?_⟩, ?_, fun t o => ⟨?_, (b.blind t o).2⟩, b.plain, ?_, ?_, ?_, b.inner, ?_, law, ?_, ?_⟩
  · rintro m (_ | x); exacts [b.small.oneRelease m A.bare.blank, g.small.oneRelease m x]
  · rintro (_ | x) s c h
    exacts [b.small.offline A.bare.blank s c ⟨.inr rfl, h.2⟩, g.small.offline x s c ⟨.inl (h.1.resolve_right nofun), h.2⟩]
  · rintro ⟨_ | x, s, l, c, r⟩ h
    exacts [b.small.online ⟨A.bare.blank, s, l, c, r⟩ ⟨.inr ⟨rfl, (h.1.resolve_left fun k => k.1).2⟩, h.2⟩,
      g.small.online ⟨x, s, l, c, r⟩ ⟨.inl (h.1.resolve_right fun k => nomatch k.1), h.2⟩]
  · rintro (_ | x); exacts [b.within.offline A.bare.blank, g.within.offline x]
  · rintro m (_ | x); exacts [b.within.online m A.bare.blank, g.within.online m x]
  · rintro m (_ | x); exacts [b.same m A.bare.blank, g.same m x]
  · rintro m (_ | x); exacts [(b.blind t o).1 m A.bare.blank, (g.blind t o).1 m x]
  · rintro c (_ | x); exacts [b.neat c A.bare.blank, g.neat c x]
  · rintro m (_ | x); exacts [b.turn m A.bare.blank, g.turn m x]
  · rintro c (_ | x); exacts [b.long c A.bare.blank, g.long c x]
  · rintro c (_ | x); exacts [b.opened c A.bare.blank, g.opened c x]
  · rintro (_ | x) t s z places -; exacts [lb A.bare.blank t s z places, lg x t s z places]
  · rintro c (_ | x) s z h
    exacts [b.drops c A.bare.blank s z ⟨.inr rfl, h.2⟩, g.drops c x s z ⟨.inl (h.1.resolve_right nofun), h.2⟩]

/-- A life is one copy of a node: the first, or after a link. -/
def IsCopy (B : Life R Tail) (A : Node R) (x : A.Secrets) (y : B.Secrets) (link : Bool) (mode : A.T.Mode → B.T.Mode) (first : B.types.Randomness → A.T.Randomness)
    (fresh : B.types.Randomness → A.later.Fresh) (write : (Bool → Master Tail) → A.T.Randomness → A.T.Randomness) : Prop :=
  B.batches = A.budget.batches ∧ (∀ m l, A.told x ⟨m, l⟩ = B.told y ⟨mode m, l⟩) ∧ ∀ h,
    (A.honest.sample.run h = (B.honest.sample.run h).map first ∧ A.later.draw.run h = (B.honest.sample.run h).map fresh) ∧ ∀ μ r, let kept := (B.made y μ r).evaluate h
    (¬link → let ρ := write μ (first r); (A.honest.release A.honest.first x ρ).evaluate h = (kept.2.1.commitment, kept.files) ∧
      ∀ m l, (Kits.once A x none ρ m l).run h = (B.once y (r, kept) (mode m) l).run h) ∧
    (link → ∀ k ρ, let ρ := write μ ρ; ((renewal A x ρ k (fresh r)).evaluate h).2 = kept.files ∧
      ∀ m l, (Kits.once A x (some (k, fresh r)) ρ m l).run h = (B.once y (r, kept) (mode m) l).run h)

theorem IsCopy.graft {N x y link mode first fresh write} (k : (A.wear s).IsCopy N x y link mode first fresh write) :
    (A.graft s).IsCopy N x (some y) link mode first fresh write := k

end FlashProve.Compiler.Kits.Life

namespace KL.Troupe
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted FlashProve.Compiler.Kits
open _root_.KL.Guarded (sides)
variable {p : ℕ} [Big p] {I : Type} (C : Troupe p I)

/-- The part of a troupe that the provider needn't publish. -/
structure Filling where
  W : Spun.Witnesses C.S
  tables : List Bytes → C.Mode → C.Secrets → Texts → KL.Leaves (ZMod p)
  verdict : C.Mode → C.Secrets → Texts → ℕ → ℕ

abbrev refilled (f : C.Filling) : Troupe p I := { C with W := f.W, tables := f.tables, verdict := f.verdict }

variable (f : C.Filling) (N : ℕ) (first : C.Mode) (blank blank' : C.Secrets) (V : C.Secrets → Prop) (admits : C.Mode → List ClientRequest → Prop) (trees batches : ℕ) (link : Bool)

abbrev lifeSide : (C.life N first blank (fun _ => True) (fun _ _ => True) trees batches link).Side C.Secrets :=
  let A := (C.refilled f).life N first blank' V admits trees batches link
  ⟨A.bare, A.told, admits, A.word, A.answer, A.copy, A.tries⟩

def lifeLaw (s : List Bytes) (z : Bool → SetupCoins) (seen : Bool → ℕ → Bytes) (answer : Bool → Bytes) : PMF (Bool → Offline ℕ) :=
  (C.S.model.lawOnce (C.S.plansOf C.H false) link.toUInt8 (z false) (seen false) (answer false)).bind fun u =>
    ((C.S.at s).safe.lawOnce (C.S.plansOf C.H true) link.toUInt8 (z true) (seen true) (answer true)).map fun v c => bif c then v else u

variable {C f N first blank blank' V admits trees batches link} {w b n : ℕ} {g ε : ℝ≥0∞} (k : C.Steady w b n g ε)
include k

theorem Steady.lifeBeside (only : ∀ c, ∀ q ∈ (C.S.plansOf C.H c).viewOnce.answers, q.2.1 = KL.given → q.1 = givenAns) :
    (C.life N first blank V admits trees batches link).Beside (C.lifeLaw link) (C.H.opens * C.H.serves) := by
  intro x t s z places small
  have one := sides (show C.S.passes from k.one.base.1.passes); have plans := k.one.sides
  have law : lawOf (C.life N first blank V admits trees batches link).bare.sample = PMF.uniformOfFintype (C.S.Both C.H) := law_uniform (C.S.Both C.H)
  obtain ⟨u, eu, hu⟩ := System.besideOnce C.W.model one.1 plans.1 KL.given "" "" "" link.toUInt8 x.1 (t false).tape s (k.one.once.1 _).1 (only false) (z false) (small false)
  obtain ⟨v, ev, hv⟩ := System.besideOnce (S := (C.S.at s).safe) (C.W.safe s) one.2 plans.2 guardWord "" "" "" link.toUInt8 (C.W.load s x).2 (t true).tape s ((k.1 s x).once.2 _).1 (only true) (z true) (small true)
  refine dominated_seeds (seeds := fun (o : C.S.Both C.H) c => bif c then v o.2 else u o.1) ?_ fun o kept => funext fun | false => hu o.1 (kept false) | true => hv o.2 (kept true)
  refine Eq.trans ?_ (congrArg₂ (fun a b : PMF (Offline ℕ) => a.bind fun u => b.map fun v c => bif c then v else u) eu ev).symm
  rw [law]; simp only [uniform_pair, PMF.bind_map, PMF.map_bind, PMF.map_comp]; rfl

omit k in
open Proofs.Blind in
theorem dressed_graft {T : ServiceTypes} {G Vd X R : Type} {family : T.Mode → Iop.Protocol T.Weights G Vd} {Tape} {b a : Iop.Honest family X Tape R} {layouts} (d : b.Draws)
    {told told' : X → _ → _} {admits admits'} {bounds : HidingBounds}
    (hb : b.Hides (fun x l => PMF.pure (told' x l)) admits' bounds.opens bounds.serves bounds.spare bounds.abort)
    (ha : (like b a).Hides (fun x l => PMF.pure (told x l)) admits bounds.opens bounds.serves bounds.spare bounds.abort) (same : SameLaws hb ha)
    (ub : b.LeavesUnguessable layouts admits' bounds.guess) (ua : (like b a).LeavesUnguessable layouts admits bounds.guess) (pb : b.Apart layouts) (pa : (like b a).Apart layouts) :
    let B := b.dress layouts d; let A := (like b a).dress layouts (likeDraws d)
    ∃ h : Honest.Hides (Secrets := Option X) { B with
      committers := fun m x => x.elim (B.committers m B.blank) (A.committers m)
      strategy := fun m x => x.elim (B.strategy m B.blank) (A.strategy m)
      relation := fun x => x.elim (B.relation B.blank) A.relation
      reports := fun x => x.elim (B.reports B.blank) A.reports
      Valid := fun x => x.elim False A.Valid
      blank := none } (fun x l => PMF.pure (x.elim (told' b.blank) told l)) admits bounds, h.abort = hb.abort := by
  intro B A
  obtain ⟨h⟩ := graft_hides hb ha same
  have h' := Iop.Proof.laidOutHides (honest := graft b a) (leak := fun x => x.elim (fun l => PMF.pure (told' b.blank l)) fun x l => PMF.pure (told x l)) (admits := admits) (draws := graftDraws d) (bounds := bounds) { h with
    abort := hb.abort, rare := hb.rare
    abortOffline := by rintro (_ | x) s c h; exacts [hb.abortOffline _ s c (starts_none h), (ha.abortOffline x s c (starts_some h)).trans_eq (congrFun same.abort s)]
    abortOnline := by
      rintro ⟨_ | x, s, l, c, r⟩ h
      exacts [hb.abortOnline ⟨b.blank, s, l, c, r⟩ (runs_none h), (ha.abortOnline ⟨x, s, l, c, r⟩ (runs_some h)).trans_eq (congrFun same.abort s)] }
    (graft_noGuess ub ua) (graft_apart pb pa)
  have via {H H' : Honest (T := T) (fun m => (family m).dress (layouts m)) (Option X) Tape R} {leak leak'} (k : ∃ h : H.Hides leak admits bounds, h.abort = hb.abort)
    (a : H.committers = H'.committers) (b : H.strategy = H'.strategy) (c : H' = { H with committers := H'.committers, strategy := H'.strategy }) (e : leak = leak') :
    ∃ h : H'.Hides leak' admits bounds, h.abort = hb.abort := by rw [c, ← a, ← b, ← e]; exact k
  exact via h' (by funext m x; cases x <;> rfl) (by funext m x; cases x <;> rfl) rfl (by funext x; cases x <;> rfl)

theorem Steady.graftGood {once asks moves : ℕ} (k' : (C.refilled f).Steady w b n g ε) (idle : ∀ m, C.Met blank m [])
    (met : ∀ x m requests, V x ∧ admits m requests ∨ x = blank' ∧ requests = [] → (C.refilled f).Met x m requests) (room : w + n + 2 ≤ trees) (long : 2 * w + 1 ≤ moves)
    (few : ∀ i second, effort ((C.room i).online second) ≤ asks) (le : C.S.toPair.sizes.start ≤ once) (serves : batches ≤ C.H.serves) (size : ∀ c, (C.S.plansOf C.H c).size ≤ N)
    (only : ∀ c, ∀ q ∈ (C.S.plansOf C.H c).viewOnce.answers, q.2.1 = KL.given → q.1 = givenAns) :
    Nonempty ((Life.graft _ (C.lifeSide f N first blank blank' V admits trees batches link)).Good
      ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, once, b⟩ moves once asks) := by
  have met₀ : ∀ x m (requests : List ClientRequest), False ∧ False ∨ x = blank ∧ requests = [] → C.Met x m requests := by
    rintro x m l (⟨⟨⟩, -⟩ | ⟨rfl, rfl⟩); exact idle m
  obtain ⟨u⟩ := k.lifeGood (N := N) (first := first) (link := link) (V := fun _ => False) (admits := fun _ _ => False) met₀ room long few le serves size only
  obtain ⟨v⟩ := Steady.lifeGood (C := C.refilled f) (N := N) (first := first) (link := link) k' met room long few le serves size only
  obtain ⟨h, e⟩ := dressed_graft (T := C.kinds (C.S.Both C.H)) (family := C.strings.at (T := C.kinds (C.S.Both C.H))) (layouts := C.laidAll)
    (b := (C.customs first blank fun _ => False).honest) (a := ((C.refilled f).customs first blank' V).honest) (C.even first blank _)
    (told' := (C.life N first blank V admits trees batches link).told) (told := ((C.refilled f).life N first blank' V admits trees batches link).told)
    (admits' := fun _ _ => False) (admits := admits) (bounds := ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩)
    (k.hides first blank met₀) (k'.hides (C := C.refilled f) first blank' met) ⟨HEq.rfl, rfl, rfl, rfl⟩
    (k.noGuess first blank) (k'.noGuess (C := C.refilled f) first blank') (k.setApart first blank) (k'.setApart (C := C.refilled f) first blank')
  exact Life.graft_good (s := C.lifeSide f N first blank blank' V admits trees batches link) (V := fun _ => False) (a := fun _ _ => False) (law := C.lifeLaw link) u v ⟨h, fun s => (congrFun e s).le⟩
    (k.lifeBeside only) (Steady.lifeBeside (C := C.refilled f) (first := first) (blank := blank') (V := V) (admits := admits) (trees := trees) (batches := batches) k' only)

end KL.Troupe
