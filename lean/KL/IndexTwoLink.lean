-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/IndexTwoLink.lean: links renew both copies under all programs: zero knowledge and completeness. As KL/IndexLink. -/
import KL.IndexTwoZk
import KL.IndexLink
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Troupe
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal NNRat Classical
open _root_.KL.Guarded (sides planSides tries both renewBoth_uniform)
variable {p : ℕ} [Big p] {I : Type} (C : Troupe p I) (L : PairLinks) (K : I → PairLinks) (first : C.Mode) (blank : C.Secrets) (V : C.Secrets → Prop) (trees number : ℕ)
/-- The links in the place of the one-time proofs. L gives their provers; K only fills the place in each program's plans. -/
abbrev atLink : Troupe p I := ⟨⟨Spun.atLink C.S, C.shift⟩, C.S.after C.H L, C.W.atLink C.S, fun i => (C.plans i).atLink (C.room i).toPair (K i), C.tables, C.verdict, C.seats⟩
/-- The compiled honest side, with tables of salts for so many trees. -/
abbrev dressed := (C.customs first blank V).honest.laidOut C.laidAll (C.even first blank V) trees (2 ^ 35)
abbrev dressedTypes : ServiceTypes := { C.kinds (C.S.Both C.H) with Randomness := C.S.Both C.H × Salts }
abbrev linkTypes : ServiceTypes := { C.dressedTypes with Randomness := (C.S.Both C.H × Salts) × C.S.Both C.H × Salts }
abbrev firstAt (mode : C.Mode) := ((C.strings.at (T := C.kinds (C.S.Both C.H)) mode).dress (C.laidAll mode)).salted
def laterIn (layout layout' : Iop.SchemeLayout ℕ) : LinkStrategies (T := C.dressedTypes) (C.firstAt) C.Secrets fun _ => C.S.Reel C.H × Salts where
  links mode := (C.strings.at (T := C.kinds (C.S.Both C.H)) mode).links (C.laidAll mode)
  Fresh := C.S.Both C.H × Salts
  draw := withSalts (CodeToy.uniform (C.S.Both C.H)) trees (2 ^ 35) 32
  provers _ x r _ fresh := let l := Spun.linkers C.S C.H C.W L x r.1 fresh.1
    (l.1.laidOut (C.S.model.scheme.dress C.S.model.schemeLayout).copy.2 layout fresh.2, l.2.laidOut (C.S.indexScheme.dress C.S.guardLayout).copy.2 layout' (upper fresh.2))
  strategy mode x r fresh := (C.dressed first blank V trees).strategy mode x (C.S.renewBoth C.H r.1 fresh.1, r.2)
/-- **The links**: fresh tapes and salts, the provers of the links in the layouts, and batches on the new copies. -/
abbrev later := C.laterIn L first blank V trees C.S.model.schemeLayout C.S.guardLayout
abbrev later' := C.laterIn L first blank V trees (Spun.atLink C.S).model.schemeLayout (Spun.atLink C.S).guardLayout
theorem later_eq : C.later L first blank V trees = C.later' L first blank V trees := by
  have a : C.S.model.schemeLayout.proof true = (Spun.atLink C.S).model.schemeLayout.proof true := funext fun s => by
    show C.S.model.layoutOf false _ = (Spun.atLink C.S).model.layoutOf false _
    unfold System.layoutOf; erw [C.S.side_layout false s]; rfl
  have b : C.S.guardLayout.proof true = (Spun.atLink C.S).guardLayout.proof true := funext fun s => by
    show C.S.safe.layoutOf false _ = (Spun.atLink C.S).safe.layoutOf false _
    unfold System.layoutOf; erw [C.S.side_layout true s]; rfl
  simp only [later, later', laterIn, Iop.LinkProver.laidOut, a, b]; rfl
abbrev asOnce := (C.atLink L K).dressed first blank V trees
abbrev linkedSide := (C.dressed first blank V trees).atLink (C.later' L first blank V trees) number

theorem both_law : (lawOf (C.linkedSide L first blank V trees number).sample).map (C.S.both C.H) = lawOf (C.asOnce L K first blank V trees).sample := by
  change (lawOf (do pure (← withSalts (CodeToy.uniform (C.S.Both C.H)) trees (2 ^ 35) 32, ← withSalts (CodeToy.uniform (C.S.Both C.H)) trees (2 ^ 35) 32))).map _ =
    lawOf (withSalts (CodeToy.uniform (C.S.Both C.H)) trees (2 ^ 35) 32)
  simp only [drawn_bind, drawn_pure, drawn_withSalts, show lawOf (CodeToy.uniform (C.S.Both C.H)) = _ from CodeToy.map_uniform _]
  conv_rhs => rw [← renewBoth_uniform, saltLaw, ← mergeBoth_table, ← saltLaw]
  simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, both]
  exact congrArg _ (funext fun a => PMF.bind_comm _ _ _)

section
variable (mode : C.Mode) (x : C.Secrets) (string : List Bytes) (coins : ℕ → SetupCoins)
theorem held_once (r) : @Eq (List (Held ℕ)) ((C.asOnce L K first blank V trees).held mode x string coins r)
    [(Spun.naked C.S C.H C.W L string x coins r.1).1.salted r.2, (Spun.naked C.S C.H C.W L string x coins r.1).2.salted (upper r.2)] := rfl
theorem held_linked (r) : @Eq (List (Held ℕ)) ((C.linkedSide L first blank V trees number).held mode x string coins r) (let b := Spun.naked C.S C.H C.W L string x coins (C.S.both C.H r).1
    [markHeld (b.1.salted (mergeSalts r.1.2 r.2.2)), markHeld (b.2.salted (mergeSalts (upper r.1.2) (upper r.2.2)))]) :=
  congrArg₂ (fun u v => [u, v]) (congrArg (Held.mk _ _ _ _) (funext fun second => by cases second <;> rfl)) (congrArg (Held.mk _ _ _ _) (funext fun second => by cases second <;> rfl))
theorem held_both (r) : @Eq (List (Held ℕ)) ((C.linkedSide L first blank V trees number).held mode x string coins r) (((C.asOnce L K first blank V trees).held mode x string coins (C.S.both C.H r)).map markHeld) := by
  rw [held_linked, held_once]
  exact congrArg₂ (fun u v => [markHeld u, markHeld v]) (mergeBoth_low ..).1.symm (mergeBoth_low ..).2.symm
end
abbrev onceAt (mode : C.Mode) := (C.atLink L K).firstAt mode
abbrev linkPart (mode : C.Mode) : Committed ℕ C.S.model.Weights × Option (Committed ℕ C.S.Bare) := let P := (C.later' L first blank V trees).after mode; (P.model, P.safeguard)
def side₁ : Honest (T := C.linkTypes) (upon (T := C.dressedTypes) (Q := C.firstAt) (C.linkPart L first blank V trees)) C.Secrets (fun _ => C.S.Reel C.H × Salts) ℕ :=
  C.linkedSide L first blank V trees number
def side₂ : Honest (T := C.linkTypes) (upon (T := C.dressedTypes) (Q := C.onceAt L K) (C.linkPart L first blank V trees)) C.Secrets (fun _ => C.S.Reel C.H × Salts) ℕ :=
  C.side₁ L first blank V trees number
theorem both_atLink {S : Guarded p} {H L W mode x drawn tape texts a b second} : S.attemptBoth H W false mode x drawn tape texts a b second = S.atLink.attemptBoth (S.after H L) (W.atLink S) false mode x drawn tape texts a b second := rfl
theorem layout_atLink {S : Guarded p} : S.batchLayout = S.atLink.batchLayout := rfl
theorem attempt_atLink (m : C.Mode) (s : C.Secrets) (d : C.S.Both C.H) (t : C.S.Reel C.H) (q) : let D := C.atLink L K
    (fun string => ((C.crew string s).at m.1).attemptBoth (C.plan m.1) ((C.crew string s).wit m.1) false m.2 (C.W.load string s) d t q) =
      fun string => ((D.crew string s).at m.1).attemptBoth (D.plan m.1) ((D.crew string s).wit m.1) false m.2 (D.W.load string s) d t q :=
  funext fun _ => funext₃ fun _ _ _ => (both_atLink (L := K m.1)).trans rfl
theorem room_atLink (i) : (C.room i).batchLayout = ((C.atLink L K).room i).batchLayout := layout_atLink.trans rfl
/-- A batch's attempts in the compiled form. -/
def clothed (salts : Salts) (lay : Bool → Iop.Layout) (att : List Bytes → Bytes → Bytes → Bool → Iop.Prover ℕ (System.Outcome p)) (string : List Bytes) (data data' : Bytes × Bytes) : Attempts ℕ (System.Outcome p) :=
  Attempts.salted (fun second => (([0, second.toUInt8] : Bytes), (att string data.1 data'.1 second).dress (lay (Iop.isSecond [0, second.toUInt8])) 0 0 0 true)) salts
theorem dressed_attempts (m s r t q) : ((C.dressed first blank V trees).strategy m s r t q).attempts = clothed t.2 (C.room m.1).batchLayout
    fun string => ((C.crew string s).at m.1).attemptBoth (C.plan m.1) ((C.crew string s).wit m.1) false m.2 (C.W.load string s) r.1 t.1 q := rfl
theorem entry_atLink (m : C.Mode) (s : C.Secrets) (t : C.S.Reel C.H) (q) : C.entry m s t q = (C.atLink L K).entry m s t q :=
  have e {S : Guarded p} {H L W mode x t q} : S.entry H W mode x t q = S.atLink.entry (S.after H L) (W.atLink S) mode x t q := rfl
  (e (L := K m.1)).trans rfl
def seatOf (salts : Salts) (entry : ℕ → Sealed) (slot : ℕ) : Seat := let e := entry slot; ⟨e.prompt, e.output, salts (0, slot, 0), e.masks, salts (0, slot, 1), e.replyMask, salts (1, slot, 0), e.verdictMasks, salts (1, slot, 1)⟩
theorem dressed_seat (m s r t q) : ((C.dressed first blank V trees).strategy m s r t q).seat = seatOf t.2 (C.entry m s t.1 q) := rfl
theorem linked_strategy (m s r t q) : (C.side₂ L K first blank V trees number).strategy m s r t q = carry (T := C.dressedTypes) (Q := C.onceAt L K) (C.linkPart L first blank V trees) ((C.asOnce L K first blank V trees).strategy m s (C.S.both C.H r) t q) := by
  have e {x y : (upon (T := C.dressedTypes) (Q := C.onceAt L K) (C.linkPart L first blank V trees) m).Prover} (a : x.copy = y.copy) (b : x.free = y.free) (c : x.seat = y.seat) (d : x.attempts = y.attempts) : x = y := by
    cases x; cases y; simp_all
  refine e (Eq.trans (b := 1) rfl rfl) (Eq.trans (b := littleEndian 32 0) rfl rfl) ((C.dressed_seat first blank V trees m s (C.S.renewBoth C.H r.1.1 r.2.1, r.1.2) t q).trans
    ((congrArg (seatOf t.2) (C.entry_atLink L K m s t.1 q)).trans ((C.atLink L K).dressed_seat first blank V trees m s (C.S.both C.H r) t q).symm)) ?_
  exact (C.dressed_attempts first blank V trees m s (C.S.renewBoth C.H r.1.1 r.2.1, r.1.2) t q).trans ((congrArg₂ (clothed t.2) (C.room_atLink L K m.1) (C.attempt_atLink L K m s _ t.1 q)).trans
    ((C.atLink L K).dressed_attempts first blank V trees m s (C.S.both C.H r) t q).symm)
theorem linked_eq : C.side₂ L K first blank V trees number = relink (T := C.dressedTypes) (C.asOnce L K first blank V trees) (C.linkPart L first blank V trees)
    (C.side₂ L K first blank V trees number).sample (C.side₂ L K first blank V trees number).committers (C.S.both C.H) :=
  relink_of (T := C.dressedTypes) (Q := C.onceAt L K) (B := C.asOnce L K first blank V trees) (C.side₂ L K first blank V trees number) (C.S.both C.H) rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) rfl
    fun m s r t q => by exact C.linked_strategy L K first blank V trees number m s r t q
theorem held₁ (mode w string coins r) : @Eq (List (Held ℕ)) ((C.side₁ L first blank V trees number).held mode w string coins r) ((C.linkedSide L first blank V trees number).held mode w string coins r) := rfl
theorem held₂ (mode w string coins r) : @Eq (List (Held ℕ)) ((C.side₂ L K first blank V trees number).held mode w string coins r) ((C.side₁ L first blank V trees number).held mode w string coins r) := rfl
theorem held_relink (mode w string coins r) : (relink (T := C.dressedTypes) (C.asOnce L K first blank V trees) (C.linkPart L first blank V trees)
    (C.side₂ L K first blank V trees number).sample (C.side₂ L K first blank V trees number).committers (C.S.both C.H)).held mode w string coins r =
    ((C.asOnce L K first blank V trees).held mode w string coins (C.S.both C.H r)).map markHeld :=
  (congrArg (Honest.held · mode w string coins r) (C.linked_eq L K first blank V trees number)).symm.trans
    ((C.held₂ L K first blank V trees number mode w string coins r).trans ((C.held₁ L first blank V trees number mode w string coins r).trans (C.held_both L K first blank V trees number mode w string coins r)))
theorem free_of_salts (w string drawn s s' fresh coins) :
    ((C.linkedSide L first blank V trees number).held first w string coins ((drawn, s), fresh)).map (fun held => (held.trim.copy, held.attempts)) =
    ((C.linkedSide L first blank V trees number).held first w string coins ((drawn, s'), fresh)).map fun held => (held.trim.copy, held.attempts) := by
  rw [held_linked, held_linked]
  dsimp only [both]
  generalize Spun.naked C.S C.H C.W L string w coins _ = x
  exact congrArg₂ (fun u v => [u, v]) (Prod.ext rfl (funext fun second => by cases second <;> rfl)) (Prod.ext rfl (funext fun second => by cases second <;> rfl))
theorem offline_linked (mode w string coins r) : @Eq (List (Offline ℕ)) ((C.linkedSide L first blank V trees number).offline mode w string coins r)
    (((C.asOnce L K first blank V trees).offline mode w string coins (C.S.both C.H r)).map markOffline) := by
  unfold Honest.offline
  rw [C.held_both L K, held_once]
  generalize Held.salted _ (C.S.both C.H r).2 = x, Held.salted _ (upper _) = y
  rfl
theorem kept_linked (mode w string coins r) (h : (C.linkedSide L first blank V trees number).KeptOffline mode w string coins r) : (C.asOnce L K first blank V trees).KeptOffline mode w string coins (C.S.both C.H r) := by
  unfold Honest.KeptOffline at h ⊢
  rw [C.held_both L K] at h
  rw [held_once] at h ⊢
  generalize Held.salted _ (C.S.both C.H r).2 = x, Held.salted _ (upper _) = y at h ⊢
  exact List.forall_mem_cons.2 ⟨h (markHeld x, 0) (.head _), List.forall_mem_singleton.2 (h (markHeld y, 1) (.tail _ (.head _)))⟩

theorem formLinks (yes : C.S.passes) (yes' : (Spun.atLink C.S).passes) {sizes : ProverSizes} {admits} (links) (within : (C.clad first blank V).Within trees (2 ^ 35)) (within' : ((C.atLink L K).clad first blank V).Within trees (2 ^ 35))
    (le : (Spun.atLink C.S).toPair.sizes.start ≤ sizes.start)
    (form : (C.asOnce L K first blank V trees).Form admits sizes) : (C.dressed first blank V trees).FormLinks (C.later' L first blank V trees) links admits sizes where
  after n _ := by
    refine (show (C.side₁ L first blank V trees n).Form admits sizes from show (C.side₂ L K first blank V trees n).Form admits sizes from ?_)
    rw [linked_eq]
    refine relink_form (C.both_law L K first blank V trees n) (C.held_relink L K first blank V trees n) (fun _ => Eq.trans (b := 1) rfl rfl) form ?_ (fun _ _ _ => rfl) fun w r => ?_
    · have free : (withSalts (CodeToy.uniform (C.S.Both C.H)) trees (2 ^ 35) 32).QueryBound 0 := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
      exact noQuery_bind (fun _ => noQuery_bind (fun _ => by trivial) _ free) _ free
    · refine QueryBound.mono' _ le (FewAlg.queryBound (Q := Any) (Counted.step (m := DeterministicOracleAlgorithm) (a := (Spun.atLink C.S).toPair.sizes.start) (P := Any)
        (Counted.step (Spun.few_string C.S yes) (fun string _ => ?_) (Nat.le_add_left _ _)) (fun _ _ => done trivial) le_rfl))
      have runs (R : System p) (P V) (y : R.accepts) (w t point second) := (((R.once_follows P V y w t second point).runs
        (work := (R.layoutOf false (R.offline second).moves).work) (i := 0) (j := 0) (k := 0) (found := true) fun x => by rw [Nat.zero_add]; rfl).answer (names := [dom]) (places := [0])).salted
      exact Counted.step (Spun.few_release _ (small_salted (C.S.model.sizes (sides yes).1).1) (small_salted (C.S.model.sizes (sides yes).1 true).1) ⟨rfl, rfl, rfl, rfl⟩ _ _ fun _ point => ⟨runs _ _ _ (sides yes').1 _ _ point false _, runs _ _ _ (sides yes').1 _ _ point true _⟩)
        (fun _ _ => Counted.step (Spun.few_release _ (small_salted (C.S.safe.sizes (sides yes).2).1) (small_salted (C.S.safe.sizes (sides yes).2 true).1) ⟨rfl, rfl, rfl, rfl⟩ _ _ fun _ point =>
          ⟨runs ((Spun.atLink C.S).at string).safe _ _ (sides yes').2 _ _ point false _, runs ((Spun.atLink C.S).at string).safe _ _ (sides yes').2 _ _ point true _⟩)
          (fun _ _ => done trivial) Spun.shares.2) Spun.shares.1
  saltsBefore w string coins i replace resalts := freshIn_withSalts fun drawn =>
    writes_beside resalts (((C.dressed first blank V trees).strategy · w (drawn, default)), ((C.later' L first blank V trees).strategy · w (drawn, default)), fun number fresh coins =>
      (((C.dressed first blank V trees).afterLink (C.later' L first blank V trees) number fresh).held first w string coins (drawn, default)).map fun held : Held ℕ => (held.trim.copy, held.attempts))
      (writes_list within.two resalts (length_held ..) (within.offline w string coins drawn) i) fun s =>
      Prod.ext (congrArg (List.map Held.trim) (held_ofUnsalted _ trees _ first w string coins drawn s)) (Prod.ext rfl (Prod.ext rfl
        (funext fun n => funext fun fresh => funext (C.free_of_salts L first blank V trees n w string drawn s default fresh))))
  saltsOfLink n _ w string coins r i replace resalts keeps := freshIn_withSalts fun fresh =>
    have within := within'
    let b := Spun.naked C.S C.H C.W L string w coins (C.S.renewBoth C.H r.1 fresh)
    writes_beside resalts ((C.later' L first blank V trees).strategy · w r (fresh, default))
      (writes_links (a := markHeld b.1) (b := markHeld b.2) within.two (List.forall_mem_cons.2 ⟨by have := within.offline w string coins (C.S.renewBoth C.H r.1 fresh) _ (.head _); exact this,
        List.forall_mem_singleton.2 (by have := within.offline w string coins (C.S.renewBoth C.H r.1 fresh) _ (.tail _ (.head _)); exact this)⟩) resalts keeps r.2 i)
      fun s => Prod.ext (congrArg (List.map Held.trim) ((C.held_linked L first blank V trees n first w string coins (r, fresh, s)).trans (congrArg₂ (fun u v => [u, v])
        ((show markHeld (b.1.salted _) = (markHeld b.1).salted _ from congrArg (Held.mk _ _ _ _) (funext fun second => by cases second <;> rfl)).trans
          (Held.salted_congr _ fun n lt _ => by interval_cases n <;> simp [mergeBoth, mergeSalts]))
        ((show markHeld (b.2.salted _) = (markHeld b.2).salted _ from congrArg (Held.mk _ _ _ _) (funext fun second => by cases second <;> rfl)).trans
          (Held.salted_congr _ fun n lt _ => by interval_cases n <;> simp [upper, mergeBoth, mergeSalts]))))) rfl

variable {C L K V} {w b n : ℕ} {g ε : ℝ≥0∞} {admits : C.Mode → List ClientRequest → Prop} (k : C.Steady w b n g ε)
include k in
theorem Steady.laidHides (met : ∀ x m requests, V x ∧ admits m requests ∨ x = blank ∧ requests = [] → C.Met x m requests) (wide : w + n + 2 ≤ trees) {start} (le : C.S.toPair.sizes.start ≤ start) :
    (∃ h : (C.dressed first blank V trees).Hides C.tells admits ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩, h.abort = fun _ => ε) ∧ (C.dressed first blank V trees).Form admits ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ :=
  Iop.Proof.laidOutHidesAndForm (bounds := ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩) (k.hides first blank met) (k.noGuess first blank) (k.setApart first blank)
    (small_mono (k.cladSmall first blank) ⟨le_rfl, le_rfl, le_rfl, le_rfl, le, le_rfl⟩) (k.cladWithin first blank wide)
variable (r' : (C.atLink L K).Steady w b n g ε) (links : L.passes C.S.toPair C.H)
include k r'
include links in
set_option maxHeartbeats 800000 in
theorem Steady.hidesLinks {bounds} (e : bounds = ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩) (h : (C.dressed first blank V trees).Hides (C.tells) admits bounds)
    (h' : (C.asOnce L K first blank V trees).Hides (C.tells) admits { bounds with spare := 0 }) (le : h'.abort ≤ h.abort) (count) :
    Nonempty ((C.dressed first blank V trees).HidesLinks (C.later' L first blank V trees) h count L.opens) := by
  have yes' : (Spun.atLink C.S).passes := r'.one.base.1.passes
  obtain ⟨plans', each⟩ := of_decide_eq_true links
  have apart := k.setApart first blank (Valid := V)
  have apart' := r'.setApart first blank (Valid := V)
  have after (n) : ∃ k : (C.linkedSide L first blank V trees n).Hides (C.tells) admits { bounds with spare := 0 }, k.abort = h'.abort := by
    refine (show ∃ k : (C.side₁ L first blank V trees n).Hides (C.tells) admits _, k.abort = h'.abort from
      show ∃ k : (C.side₂ L K first blank V trees n).Hides (C.tells) admits _, k.abort = h'.abort from ?_)
    rw [linked_eq]
    exact relink_hides (C.both_law L K first blank V trees n) (C.held_relink L K first blank V trees n) (fun _ => Eq.trans (b := 1) rfl rfl) h' fun _ _ => rfl
  choose after same using after
  subst e
  let opened (coins : ℕ → SetupCoins) (i : ℕ) := if i = 0 then (Spun.atLink C.S).model.openedOnce (coins 0).tosses else (Spun.atLink C.S).safe.openedOnce (coins 1).tosses
  let g coins := List.map markOffline ∘ Iop.Proof.dressAll ((C.atLink L K).laidAll first) coins
  refine ⟨{
    after := fun n _ => after n
    abort := fun n _ => (same n).le.trans le
    places := fun _ _ => opened
    few := fun _ _ coins i => by unfold opened; split; exacts [((Spun.atLink C.S).model.openedOnce_le _).trans (each false).1, ((Spun.atLink C.S).safe.openedOnce_le _).trans (each true).1]
    law := fun _ string coins known => ((C.S.at string).simulateLinks C.H L (Iop.Proof.bareCoins coins) known).map (g coins)
    link := fun n _ w string setup coins r shown before small => ?_
    leaves := fun n _ w string setup coins r before => unguessable_none fun fresh (i, position) => ?_ }⟩
  · intro cut known
    have k : known = _ := congrArg (cut fun i copy => if copy = 0 then opened coins i else ∅)
      ((offline_ofUnsalted (C.clad first blank V) trees (2 ^ 35) first w string setup r).trans (Iop.Proof.offline_dress apart first w string setup r.1))
    have answer : System.answerIn known = C.S.model.scheme.answer string w.1 (C.S.model.tailOf _ r.1.1 0) (digestBytes (coins 0).point) := by
      rw [k, (before.same 0).2]
      exact (congrArg (List.drop 64) (by simp; rfl)).trans (Iop.Proof.seal_point (length_digestBytes (setup 0).root) (length_digestBytes (setup 0).point)).2
    have answer' : System.answerIn known.tail = (C.S.at string).safe.scheme.answer string (C.W.load string w).2 (C.S.safe.tailOf _ r.1.2 0) (digestBytes (coins 1).point) := by
      rw [k, (before.same 1).2]
      exact (congrArg (List.drop 64) (by simp; rfl)).trans (Iop.Proof.seal_point (length_digestBytes (setup 1).root) (length_digestBytes (setup 1).point)).2
    obtain ⟨a, ea, ha⟩ := (Spun.atLink C.S).model.link_view ((Spun.atLink C.S).plansOf (C.S.after C.H L) false) (C.W.atLink C.S).model (sides yes').1 (planSides (S := (Spun.atLink C.S)) plans').1 (each false).2 w.1 (r'.one.once.1 _).1 given string (Iop.Proof.bareCoins coins 0) r.1.1
      (System.tableIn known) (shown 0) (small 0) fun place mem => by
        rw [k]
        change (if place ∈ (Spun.atLink C.S).model.openedOnce (coins 0).tosses then if 0 ≤ 1 ∧ place < C.S.code.n then _ else [] else []) = _
        erw [if_pos mem]
        exact ite_congr (by simp; rfl) (fun _ => rfl) fun _ => rfl
    obtain ⟨b, eb, hb⟩ := ((Spun.atLink C.S).at string).safe.link_view ((Spun.atLink C.S).plansOf (C.S.after C.H L) true) ((C.W.atLink C.S).safe string) (sides yes').2 (planSides (S := (Spun.atLink C.S)) plans').2 (each true).2 (C.W.load string w).2 ((r'.1 string w).once.2 _).1 guardWord string (Iop.Proof.bareCoins coins 1) r.1.2
      (System.tableIn known.tail) (shown 1) (small 1) fun place mem => by
        rw [k]
        change (if place ∈ (Spun.atLink C.S).safe.openedOnce (coins 1).tosses then if 0 ≤ 1 ∧ place < C.S.guard.code.n then _ else [] else []) = _
        erw [if_pos mem]
        exact ite_congr (by simp; rfl) (fun _ => rfl) fun _ => rfl
    have law : (C.S.at string).simulateLinks C.H L (Iop.Proof.bareCoins coins) known = (PMF.uniformOfFintype (C.S.Both C.H)).map fun t => [a t.1, b t.2] := by
      refine (congrArg₂ (fun u v : PMF (List (Iop.Offline ℕ)) => u.bind fun a => v.map (a ++ ·)) (answer ▸ ea) (answer' ▸ eb)).trans ?_
      simp only [uniform_pair, PMF.bind_map, PMF.map_bind, PMF.map_comp]
      rfl
    let honest := ((C.atLink L K).customs first blank V).honest
    let cut₀ (l : List (Iop.Offline ℕ)) := l.zipIdx.map fun (one, i) => one.at (shown i)
    have base : Dominated (PMF.uniformOfFintype (C.S.Both C.H)) (fun t => honest.KeptOffline first w string (Iop.Proof.bareCoins coins) (C.S.renewBoth C.H r.1 t))
        (fun t => cut₀ (honest.offline first w string (Iop.Proof.bareCoins coins) (C.S.renewBoth C.H r.1 t))) (((C.S.at string).simulateLinks C.H L (Iop.Proof.bareCoins coins) known).map cut₀) :=
      dominated_seeds law.symm fun t kept => congrArg₂ (fun u v => [u, v]) (ha t.1 (kept (_, 0) (.head _))) (hb t.2 (kept (_, 1) (.tail _ (.head _))))
    have comm (x) : cut shown (g coins x) = g coins (cut₀ x) := (cut_mark shown _).trans (congrArg _ (Iop.Proof.cut_dressAll ..))
    have := System.dominated_comm (law' := lawOf (CodeToy.uniform (C.S.Both C.H))) (CodeToy.map_uniform _) base comm
    refine fun seen => le_trans (Iop.Proof.event_mono fun f _ m => ?_) ((dominated_withSalts (trees := trees) (leaves := 2 ^ 35) (first := 32) (fun _ => rfl) fun _ => rfl).2 this seen)
    have kept := C.kept_linked L K first blank V trees n first w string coins (r, f) m.1
    rw [kept_ofUnsalted] at kept
    refine ⟨(Iop.Proof.kept_dress apart' ..).1 kept, .trans ?_ m.2⟩
    exact (comm _).symm.trans (congrArg (cut shown) ((C.offline_linked L K first blank V trees n first w string coins (r, f)).trans (congrArg (List.map markOffline)
      ((offline_ofUnsalted ((C.atLink L K).clad first blank V) trees (2 ^ 35) first w string coins (C.S.both C.H (r, f))).trans (Iop.Proof.offline_dress apart' first w string coins _)))).symm)
  · refine (congrArg (fun l : List (Held ℕ) => (l[i]?.map (Held.play · (coins i).tosses)).bind (Play.part · position)) (C.held_linked L first blank V trees n first w string coins (r, fresh))).trans ?_
    have key (R : System p) (P V w t c answer s) (x : Held ℕ) (y : R.accepts) (e : x.attempts = tries R P V w c t) (a : x.anchor.1 = given) (b : x.sealed.1 = dom)
        (d : (x.sealed.2.2 0).2 = digestBytes c.root ++ digestBytes c.point ++ answer) : ((markHeld (Held.salted x s)).play c.tosses).part position = none :=
      have d : Iop.Proof.Dressed R.schemeLayout c x ⟨Iop.Proof.bareWord x.anchor, fun n => Iop.Proof.bareWord (x.copy n), x.copies, answer, R.attemptOnce P V false w t false (digestBytes c.point)⟩ :=
        ⟨rfl, fun _ => rfl, rfl, b, d, ⟨_, by rw [e]; rfl, .self⟩, fun k => absurd (k.trans a) (show dom ≠ given by decide),
          (R.once_follows P V y w t false _).avoids ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩, fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj⟩
      (congrFun (Held.play_salted x s c.tosses).leaves.1 position).trans ((congrFun (Iop.Proof.leaves_alike (d.play _)).1 position).trans (part_salted R _ _ _ _))
    rcases i with _ | _ | i
    exacts [key (Spun.atLink C.S).model _ _ _ _ _ _ _ _ (sides yes').1 rfl rfl rfl rfl, key ((Spun.atLink C.S).at string).safe _ _ _ _ _ _ _ _ (sides yes').2 rfl rfl rfl rfl, rfl]

include links in
/-- **Zero knowledge with links**, towards clients, with bit checks, by one simulator, while the links fit the spare places of the words. -/
theorem Steady.hidesWithLinks (met : ∀ x m requests, V x ∧ admits m requests ∨ x = blank ∧ requests = [] → C.Met x m requests) (wide : w + n + 2 ≤ trees) {start} (le : C.S.toPair.sizes.start ≤ start ∧ (Spun.atLink C.S).toPair.sizes.start ≤ start)
    (budget : LinkBudget) (room : budget.links * L.opens ≤ C.H.spare) (turns queries bitChecks : ℕ) (x) (valid : V x) :
    let honest := C.dressed first blank V trees; let later := C.later L first blank V trees
    ZeroKnowledgeBy ((honest.linkingSimulator later fun _ => none).within budget) ((honest.linkingService later x).within budget) (leakWithLinks (C.tells x))
      (Limits.withLinks ⟨admits, turns, queries, bitChecks⟩) (hidingErrorWithLinks ⟨C.H.opens, C.H.serves, C.H.spare, ε, g⟩ ⟨2 * w + 1, 4 * w + 2, w, n, start, b⟩ 1 budget turns queries) := by
  obtain ⟨⟨h, e⟩, form⟩ := k.laidHides first blank trees met wide le.1
  obtain ⟨⟨h', e'⟩, form'⟩ := Steady.laidHides (C := C.atLink L K) first blank trees (V := V) (admits := admits) r' met wide le.2
  obtain ⟨q⟩ := k.hidesLinks first blank trees r' links rfl h h' (e'.trans e.symm).le budget.links
  rw [later_eq]
  exact Twin2.atAllL (C.dressed first blank V trees) (C.later' L first blank V trees) ⟨admits, turns, queries, bitChecks⟩ budget h form q
    (C.formLinks L K first blank V trees k.one.base.1.passes r'.one.base.1.passes _ (k.cladWithin first blank wide) (r'.cladWithin first blank wide) le.2 form') room (.inr rfl) x valid
set_option maxHeartbeats 1000000 in
/-- **Completeness with links**, with proofs of work of up to 32 bits, where searches find: a request in the relation passes its client's check, and the bit check reads a verdict off every slot,
the right one at such a request. -/
theorem Steady.servesWithLinks (hash : Hash) (finds : SearchesFind hash) (x) (mode : C.Mode) (r fresh : C.S.Both C.H × Salts) (tape : C.S.Reel C.H × Salts)
    (full : r.2.Full 32 ∧ fresh.2.Full 32 ∧ tape.2.Full 40) (requests) (met : C.Met x mode requests) (names : ℕ → Bytes) :
    let honest := C.dressed first blank V trees; let later := C.later L first blank V trees
    let protocol : LinkedProtocol C.S.model.Weights C.S.Bare ℕ := ⟨C.firstAt mode, later.links mode⟩
    let committers := honest.committers mode x r; let prover := later.strategy mode x r fresh tape (System.texts requests)
    let made := (protocol.proveAfter committers ((later.provers mode x r number fresh).map some some) prover names).evaluate hash
    let c := protocol.commitment hash committers
    (∀ i request, requests[i]? = some request → C.relation x.1 mode request.prompt request.output → (protocol.check false c request.prompt request.output (made i).1).run.evaluate hash = some ()) ∧
    ∃ verdicts : ℕ → ℕ, Check.at hash (protocol.bitCheckLinked protocol.links (c, (made 0).1.1.safeguardCommitment)
        { (made 0).1.1 with client := [] } (made 0).1.2 ((List.range (C.room mode.1).slots).map fun slot => (made slot).2) (none, none) (none, none)) = some ((List.range (C.room mode.1).slots).map fun i => (i, verdicts i)) ∧
      ∀ i request, requests[i]? = some request → C.relation x.1 mode request.prompt request.output → (C.shift mode.1).IsRight mode.2 x.1.1 x.2.1 request.prompt request.output (verdicts i) := by
  intro honest later protocol committers prover made c
  have yes' : (Spun.atLink C.S).passes := r'.one.base.1.passes
  have yes : C.S.passes := k.one.base.1.passes
  obtain ⟨_, _, begun, -⟩ := r'.one.base.2; have light' : ∀ second, (Spun.atLink C.S).toils second 32 := begun.light
  let iop := C.strings.at (T := C.kinds (C.S.Both C.H)) mode; let workers := (C.customs first blank V).honest
  let bare := workers.prover mode x (C.S.renewBoth C.H r.1 fresh.1) tape.1 (System.texts requests); let l := Spun.linkers C.S C.H C.W L x r.1 fresh.1
  have fit := k.fitsBare mode x (C.S.renewBoth C.H r.1 fresh.1) tape.1 (System.texts requests) 0 (Nat.zero_le _)
  have all := r'.complete ⟨fun m l => (C.atLink L K).Met x m l, 0, 0, 0⟩ x.2 x.1 (fun _ _ => id) mode requests met (C.S.renewBoth C.H r.1 fresh.1, default) (tape.1, default)
  dsimp only at all
  rw [show requests.map (((C.atLink L K).terms ⟨fun m l => (C.atLink L K).Met x m l, 0, 0, 0⟩).claimed (((C.atLink L K).terms ⟨fun m l => (C.atLink L K).Met x m l, 0, 0, 0⟩).claimChoice x.2) x.1 mode) = requests from List.map_id _] at all
  obtain ⟨batch, seated⟩ := all
  replace seated i request entry := (seated i request entry).2
  have start (g) : (C.S.toPair.atLink.side g).start false = (C.S.toPair.side g).start false := (congrArg (·.start false) (C.S.toPair.side_atLink g)).trans (Programs.atLink_start _ _)
  have e₁ : (Spun.atLink C.S).model.proofOnce = C.S.model.proofOnce := by funext t a b; unfold System.proofOnce; erw [start false]; rfl
  have e₂ (s) : ((Spun.atLink C.S).at s).safe.proofOnce = (C.S.at s).safe.proofOnce := by funext t a b; unfold System.proofOnce; erw [start true]; rfl
  have found {property} (a : Iop.Protocol.AcceptsBatch _ (((C.atLink L K).customs first blank V).honest.committers mode x (C.S.renewBoth C.H r.1 fresh.1))
      (((C.atLink L K).customs first blank V).honest.prover mode x (C.S.renewBoth C.H r.1 fresh.1) tape.1 (System.texts requests)) property) :
      (iop.after (some l.1, some l.2)).AcceptsBatch ⟨(workers.committers mode x r.1).model.via (some l.1), Iop.viaIfAny (some l.2) _ (workers.committers mode x r.1).safeguard⟩
        ⟨bare.copy, bare.entry, bare.attempt⟩ property := fun string coins => by
      obtain ⟨u, v, w⟩ := a string coins
      refine ⟨u, v, fun point second h => ⟨(w point second h).1, ?_⟩⟩
      have := (w point second h).2
      change Iop.Verifier.Accepts _ _ ((Spun.atLink C.S).model.proofOnce _ _ _) _ _ at this
      rw [e₁] at this
      refine Iop.Proof.Found.accepts_more (Name := ℕ) (fun _ _ k => ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, nofun, ?_⟩) _ this
      rintro _ ⟨⟩
      obtain ⟨u, v, w⟩ := k.2.2.2.2.2 _ rfl
      refine ⟨u, v, fun point second h => ⟨(w point second h).1, ?_⟩⟩
      have := (w point second h).2
      change Iop.Verifier.Accepts _ _ (((Spun.atLink C.S).at string).safe.proofOnce _ _ _) _ _ at this
      rw [e₂] at this
      exact this
  obtain ⟨checks, bitChecks⟩ := Iop.Proof.both_served (iop := iop) (committers := workers.committers mode x r.1) (a := l.1) (b := l.2) (own := fresh.2) (own' := upper fresh.2) finds fit
    ⟨full.1, full.2.2, full.2.1, fun _ => (full.2.1 _).trans (Iop.Proof.length_zero32 _)⟩ rfl (fun second j => ⟨by
      have := ((Spun.atLink C.S).model.low' false _ j).2 _ ((of_decide_eq_true (light' second)).1 false)
      erw [C.S.side_layout false] at this; exact this, by
      have := ((Spun.atLink C.S).safe.low' false _ j).2 _ ((of_decide_eq_true (light' second)).1 true)
      erw [C.S.side_layout true] at this; exact this⟩) (k.one.slots mode.1) (fun string =>
    ⟨System.once_accepts (next := fun _ _ => True) (sides yes).1 k.one.sides.1 ⟨k.one.base.1.settled.1.1, nofun⟩ k.one.once.1 given string x.1 r.1.1 fun _ _ => trivial, by
      rintro _ ⟨⟩; exact k.accepts (next := fun _ _ => True) x r.1.2 string fun _ _ => trivial⟩) names
  refine ⟨fun i request entry rel => ?_, ?_⟩
  · obtain ⟨a, b, lt, d⟩ := seated i request entry rel
    have := checks i rfl ⟨lt, found d⟩
    erw [a, b] at this
    exact this
  · obtain ⟨outcome, holds, reads⟩ := bitChecks _ (found batch) fun _ _ => writeLeaf_length _ _
    choose! v hv using fun slot lt => (holds slot lt).2
    refine ⟨v, Eq.trans (by exact reads) ?_, fun i request entry rel => ?_⟩
    · have (l : List ℕ) (f : ℕ → Option ℕ) (h : ∀ i ∈ l, f i = some (v i)) : (l.mapM fun i => (f i).map (i, ·)) = some (l.map fun i => (i, v i)) := by induction l <;> simp_all
      exact this _ _ fun i m => (hv i (List.mem_range.1 m)).1
    · obtain ⟨a, b, lt, -⟩ := seated i request entry rel
      exact a ▸ b ▸ (hv i lt).2 (a.symm ▸ b.symm ▸ rel)
end KL.Troupe
