-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LinkForm.lean: the provers of links have the form that the compiler asks. -/
import KL.LinkRe
import KL.GuardCompile
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal NNRat Classical

section
variable {N : Type} {replace : Bytes → Held N → Held N} {trees leaves : ℕ}
theorem writes_link {held : Held N} (two : 2 ≤ trees ∧ 2 ≤ leaves) (within : held.anchor.2.1.leaves ≤ leaves ∧ (∀ copy, (held.copy copy).2.1.leaves ≤ leaves) ∧ held.copies < trees ∧
    ∃ shapes, FitTable shapes trees leaves ∧ (held.attempts false).2.Sends shapes) (resalts : Held.Resalts replace)
    (keeps : ∀ salt held, (replace salt held).anchor = held.anchor ∧ (replace salt held).sealed = held.sealed) (s i) :
    WritesSalt trees leaves 32 32 (fun s' => [held.salted (mergeSalts s s')]) fun salt list => list.modify i (replace salt) := by
  have ext {a b : Held N} (h1 : a.anchor = b.anchor) (h2 : a.sealed = b.sealed) (h3 : a.copy = b.copy) (h4 : a.copies = b.copies) (h5 : a.attempts = b.attempts) : a = b := by
    cases a; cases b; simp_all
  rcases i with _ | i
  · rcases Held.writes (held := held) two resalts within with ⟨group, g, tree, t, place, p, same⟩ | same
    · by_cases zero : group = 0
      · subst zero
        refine .inr fun s' salt => congrArg ([·]) (ext (keeps _ _).1 (keeps _ _).2 ?_ ?_ ?_) <;> rw [← same] <;>
          simp [Held.salted, update_tree, Attempts.salted_other]
      · exact .inl ⟨group, by omega, tree, t, place, p, (ite_self _).symm, fun s' salt => congrArg ([·]) (by rw [merge_right _ _ zero, same])⟩
    · exact .inr fun s' salt => congrArg ([·]) (same _ salt)
  · exact .inr fun _ _ => List.modify_eq_self (by simp)
theorem writes_beside {γ : Type} {value : Salts → List (Held N)} {i} (resalts : Held.Resalts replace) (c : γ)
    (h : WritesSalt trees leaves 32 32 value fun salt list => list.modify i (replace salt)) {value' : Salts → List (Held N) × γ} (e : ∀ s, value' s = ((value s).map Held.trim, c)) :
    WritesSalt trees leaves 32 32 value' fun salt both => (both.1.modify i (replace salt), both.2) := by
  rcases h with ⟨group, g, tree, t, place, p, long, same⟩ | same
  · exact .inl ⟨group, g, tree, t, place, p, long, fun s salt => by rw [e, e, same, trim_modify resalts]⟩
  · exact .inr fun s salt => by rw [e]; exact Prod.ext ((trim_modify resalts _ _ _).symm.trans (congrArg _ (same s salt))) rfl
end
theorem few_of_same {α β : Type} {R : α → β → Prop} {x y} (h : SameQueries R x y) : ∀ {n}, FewAlg y n Any → FewAlg x n Any := by
  induction h with
  | done => exact fun _ => trivial
  | query _ ih => exact fun h => ⟨h.1, fun d => ih d (h.2 d)⟩
theorem Runs.salted {α : Type} {s : Strategy ℕ α} {n} (h : Runs s n) (salts) : Runs (s.salted salts) n := fun t trees file => few_of_same (SameQueries.run s salts t trees trees file file) (h t trees file)

section
variable {T : ServiceTypes} {Sg V Secrets Report : Type} {Q : T.Mode → Protocol T.Weights Sg V} {Tape : T.Mode → Type} {B : Honest Q Secrets Tape Report}
theorem relink_of {R : Type} {a} (A : Honest (T := { T with Randomness := R }) (upon (Q := Q) a) Secrets Tape Report) (φ) (h1 : A.first = B.first) (h2 : A.relation = B.relation) (h3 : A.reports = B.reports)
    (h4 : A.verdictOf = B.verdictOf) (h5 : A.Valid = B.Valid) (h6 : A.blank = B.blank) (h7 : A.masks = B.masks) (h8 : A.verdictMasks = B.verdictMasks) (h9 : ∀ m (t : Tape m), A.slot t = B.slot t)
    (h10 : A.seededTape = B.seededTape) (h11 : ∀ m s r t q, A.strategy m s r t q = carry a (B.strategy m s (φ r) t q)) : A = relink B a A.sample A.committers φ := by
  obtain ⟨⟨_, strategy, slot, _⟩, _, _, _, _, _, _, _, _, _⟩ := A
  dsimp only at *
  obtain rfl : strategy = _ := funext fun m => funext fun s => funext fun r => funext fun t => funext (h11 m s r t)
  obtain rfl : @slot = @B.slot := funext fun m => funext (h9 m)
  subst h1 h2 h3 h4 h5 h6 h7 h8 h10
  rfl
def sup (a b : ProverSizes) : ProverSizes := ⟨max a.1 b.1, max a.2 b.2, max a.3 b.3, max a.4 b.4, max a.5 b.5, max a.6 b.6⟩
def SizesBelow (a b : ProverSizes) : Prop := a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ a.3 ≤ b.3 ∧ a.4 ≤ b.4 ∧ a.5 ≤ b.5 ∧ a.6 ≤ b.6
theorem below_left (a b) : SizesBelow a (sup a b) := by simp [SizesBelow, sup]
theorem below_right (a b) : SizesBelow b (sup a b) := by simp [SizesBelow, sup]
theorem small_mono {admits a b} (h : B.Small admits a) (le : SizesBelow a b) : B.Small admits b :=
  have key {N α : Type} [DecidableEq N] {x : Attempts N α} {o} (h : x.Small o a) : x.Small o b :=
    ⟨h.1, h.2.1, fun t => ⟨(h.2.2 t).1.trans le.1, (h.2.2 t).2.1.trans le.2.1, (h.2.2 t).2.2.trans le.2.2.1⟩⟩
  ⟨h.draws, h.oneRelease, fun m => ⟨(h.slots m).1, (h.slots m).2.trans le.2.2.2.1⟩,
    fun s string coins st r mem => ⟨QueryBound.mono' _ le.2.2.2.2.1 (h.offline s string coins st r mem).1, fun x hx => ((h.offline s string coins st r mem).2 x hx).imp_left key⟩,
    fun b run tape mem => ⟨key (h.online b run tape mem).1, fun x y => QueryBound.mono' _ le.2.2.2.2.2 ((h.online b run tape mem).2 x y)⟩⟩
theorem within_mono {a b leaves} (h : B.Within a leaves) (le : a ≤ b) : B.Within b leaves :=
  ⟨⟨h.two.1.trans le, h.two.2⟩, fun s string coins r x hx => let ⟨u, v, w, shapes, fit, z⟩ := h.offline s string coins r x hx; ⟨u, v, w.trans_le le, shapes, ⟨fit.1.trans le, fit.2⟩, z⟩,
    fun m s r t q => let ⟨u, shapes, fit, z⟩ := h.online m s r t q; ⟨u.trans le, shapes, ⟨fit.1.trans le, fit.2⟩, z⟩⟩
end

namespace System
variable {p : ℕ} [Big p] (S : System p) (H : Plans) (W : Witness S) (L : Links) (first : S.Mode) (trees number : ℕ)
abbrev onceAt (mode : S.Mode) := ((S.atLink.family.at (T := S.atLink.honestTypes (S.after H L) unit id) mode).dress (S.atLink.layouts (S.after H L) unit id mode)).salted
abbrev firstAt (mode : S.Mode) := ((S.family.at (T := S.honestTypes H unit id) mode).dress (S.layouts H unit id mode)).salted
abbrev linkPart (mode : S.Mode) : Committed ℕ S.Weights × Option (Committed ℕ Unit) := ((S.firstAt H mode).model.via ((S.later' H W L first trees).links mode).model, none)
abbrev linkTypes : ServiceTypes := { S.laidTypes H with Randomness := (S.Drawn H × Salts) × S.Drawn H × Salts }
def side₁ : Honest (T := S.linkTypes H) (upon (T := S.laidTypes H) (Q := S.firstAt H) (S.linkPart H W L first trees)) S.Weights (fun _ => S.Drawn H × Salts) Unit :=
  S.linkedSide H W L first trees number
def side₂ : Honest (T := S.linkTypes H) (upon (T := S.laidTypes H) (Q := S.onceAt H L) (S.linkPart H W L first trees)) S.Weights (fun _ => S.Drawn H × Salts) Unit :=
  S.side₁ H W L first trees number
theorem linked_eq : S.side₂ H W L first trees number = relink (T := S.laidTypes H) (S.asOnce H W L first trees) (S.linkPart H W L first trees)
    (S.side₂ H W L first trees number).sample (S.side₂ H W L first trees number).committers (S.both H) :=
  relink_of (T := S.laidTypes H) (Q := S.onceAt H L) (B := S.asOnce H W L first trees) (S.side₂ H W L first trees number) (S.both H) rfl rfl rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) rfl fun m s r t q => by
    have e {x y : (upon (T := S.laidTypes H) (Q := S.onceAt H L) (S.linkPart H W L first trees) m).Prover} (a : x.copy = y.copy) (b : x.free = y.free) (c : x.seat = y.seat) (d : x.attempts = y.attempts) : x = y := by
      cases x; cases y; simp_all
    exact e (Eq.trans (b := 1) rfl rfl) (Eq.trans (b := littleEndian 32 0) rfl rfl) rfl rfl
theorem held₁ (mode w string coins r) : @Eq (List (Held ℕ)) ((S.side₁ H W L first trees number).held mode w string coins r) ((S.linkedSide H W L first trees number).held mode w string coins r) := rfl
theorem held₂ (mode w string coins r) : @Eq (List (Held ℕ)) ((S.side₂ H W L first trees number).held mode w string coins r) ((S.side₁ H W L first trees number).held mode w string coins r) := rfl
theorem held_both (mode w string coins r) : @Eq (List (Held ℕ)) ((S.side₂ H W L first trees number).held mode w string coins r)
    (((S.asOnce H W L first trees).held mode w string coins (S.both H r)).map markHeld) :=
  (S.held₂ H W L first trees number mode w string coins r).trans ((S.held₁ H W L first trees number mode w string coins r).trans (Eq.trans (α := List (Held ℕ))
    (S.held_linked H W L first trees number mode w string coins r) (congrArg (List.map markHeld) (S.held_once H W L first trees mode w string coins _).symm)))
theorem free_of_salts (w string drawn s s' fresh coins) :
    ((S.linkedSide H W L first trees number).held first w string coins ((drawn, s), fresh)).map (fun held => (held.trim.copy, held.attempts)) =
    ((S.linkedSide H W L first trees number).held first w string coins ((drawn, s'), fresh)).map fun held => (held.trim.copy, held.attempts) := by
  rw [held_linked, held_linked]
  dsimp only [both]
  generalize S.bareHeld H w (coins 0) _ _ = x
  exact congrArg ([·]) (Prod.ext rfl (funext fun second => by cases second <;> rfl))
theorem held_relink (mode w string coins r) : (relink (T := S.laidTypes H) (S.asOnce H W L first trees) (S.linkPart H W L first trees)
    (S.side₂ H W L first trees number).sample (S.side₂ H W L first trees number).committers (S.both H)).held mode w string coins r =
    ((S.asOnce H W L first trees).held mode w string coins (S.both H r)).map markHeld :=
  (congrArg (Honest.held · mode w string coins r) (S.linked_eq H W L first trees number)).symm.trans (S.held_both H W L first trees number mode w string coins r)

theorem few_link (name x y z) (yes : S.accepts) (link) (prover : (((S.renamed name).dress (S.labelled x y z)).salted.via link).Prover) {a b}
    (h : ∀ root point, Runs (prover.attempts [] root point false).2 (1 + a) ∧ Runs (prover.attempts [] root point true).2 (1 + b)) :
    Few ((((S.renamed name).dress (S.labelled x y z)).salted.via link).release [] prover) (41 * ((S.codeAt false).n + (S.codeAt true).n) + a + b + 64) Any := by
  unfold Committed.release
  refine Counted.step (build_few (small_salted (S.sizes yes).1) rfl _) (fun _ _ => Counted.step (few_mapM (c := (S.codeAt true).n * 41) fun _ _ => build_few (small_salted (S.sizes yes true).1) rfl _)
    (fun copies long => Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ long' => Counted.step (CodeToy.few_levelsAbove (n := 1) _ _ (long'.trans long).le)
    (fun _ _ => Counted.step (few_point _ _) (fun _ _ => Counted.step (build_few (small_seal _ _) rfl _) (fun _ _ => Counted.step (a := 3) (P := Any)
      (Counted.step (few_files _ (Nat.zero_le _)) (fun _ _ => few_digest _) (by omega)) (fun _ _ =>
    Counted.step (few_files _ (Nat.zero_le _)) (fun _ _ => Counted.step (few_write (h _ _).1 (h _ _).2 _ _ _ _)
      (fun _ _ => done trivial) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) (show (S.codeAt false).n * 41 ≤ _ by omega)
  all_goals simp only [*, Committed.via, Iop.Scheme.dress, System.scheme, Iop.Size.tree, Committed.sealShape, List.length_range, Nat.clog_one_right]; omega

theorem formLinks (yes : S.accepts) (yes' : S.atLink.accepts) {sizes} (links) (big : S.trees ≤ trees) (big' : S.atLink.trees ≤ trees) (le : SizesBelow S.atLink.proverSizes sizes)
    (form : (S.asOnce H W L first trees).Form W.admits sizes) : (S.laid H W first trees).FormLinks (S.later' H W L first trees) links W.admits sizes where
  after n _ := by
    refine (show (S.side₁ H W L first trees n).Form W.admits sizes from show (S.side₂ H W L first trees n).Form W.admits sizes from ?_)
    rw [linked_eq]
    refine relink_form (S.both_law H W L first trees n) (S.held_relink H W L first trees n) (fun _ => Eq.trans (b := 1) rfl rfl) form ?_ (fun _ _ _ => rfl) fun w r => ?_
    · have free : (withSalts (CodeToy.uniform (S.Drawn H)) trees (2 ^ 35) 32).QueryBound 0 := withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _
      exact noQuery_bind (fun _ => noQuery_bind (fun _ => by trivial) _ free) _ free
    · refine QueryBound.mono' _ le.2.2.2.2.1 (FewAlg.queryBound (Q := Any) (Counted.step (m := DeterministicOracleAlgorithm) (a := S.atLink.proverSizes.start) (P := Any)
        (Counted.step (a := 0) (P := (· = [])) (done rfl) ?_ (Nat.zero_le _)) (fun _ _ => done trivial) le_rfl))
      rintro _ rfl
      have runs (point second) := (((S.atLink.once_follows (S.after H L) (W.atLink S) yes' w (renew r.1.1 r.2.1) second point).runs
        (work := (S.atLink.layoutOf false (S.link second).moves).work) (i := 0) (j := 0) (k := 0) (found := true) fun x => by rw [Nat.zero_add]; rfl).answer (names := [dom]) (places := [0])).salted
      exact Counted.step (S.few_link given _ _ _ yes _ _ fun _ point => ⟨runs point false _, runs point true _⟩) (fun _ _ => done trivial) le_rfl
  saltsBefore w string coins i replace resalts := freshIn_withSalts fun drawn =>
    have within := within_mono (S.formWithin H W unit id first yes) big
    writes_beside resalts (((S.laid H W first trees).strategy · w (drawn, default)), ((S.later' H W L first trees).strategy · w (drawn, default)), fun number fresh coins =>
      (((S.laid H W first trees).afterLink (S.later' H W L first trees) number fresh).held first w string coins (drawn, default)).map fun held : Held ℕ => (held.trim.copy, held.attempts))
      (writes_list within.two resalts (length_held ..) (within.offline w string coins drawn) i) fun s =>
      Prod.ext (congrArg (List.map Held.trim) (held_ofUnsalted _ trees _ first w string coins drawn s)) (Prod.ext rfl (Prod.ext rfl
        (funext fun n => funext fun fresh => funext (S.free_of_salts H W L first trees n w string drawn s default fresh))))
  saltsOfLink n _ w string coins r i replace resalts keeps := freshIn_withSalts fun fresh =>
    have within := within_mono (S.atLink.formWithin (S.after H L) (W.atLink S) unit id first yes') big'
    writes_beside resalts ((S.later' H W L first trees).strategy · w r (fresh, default))
      (writes_link (held := markHeld (S.bareHeld H w (coins 0) (renew r.1 fresh) (S.linkAttempts H W L w (coins 0) (renew r.1 fresh)))) within.two
        (by have := within.offline w string coins (renew r.1 fresh) _ List.mem_cons_self; exact this) resalts keeps r.2 i)
      fun s => Prod.ext (congrArg (List.map Held.trim) (S.held_linked H W L first trees n first w string coins (r, fresh, s))) rfl
end System
end KL
