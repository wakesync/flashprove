-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/LinkSalts.lean: all salts of the setup and of all links drawn afresh at once.
- graft, relink: a link's Held over the setup's anchor and seal. salt_join: the joined salts are the setup's on anchor and seal, then the link's.
- family_salted: at coins by life, the law of all that setup and links hold (trimmed, with the provers) is that of the same with drawn salts.
-/
import Hide.Twin2.LinkHits
import Hide.Twin2.FamilyL

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 FlashProve.Compiler.Twin

/-! ## 1. One Held -/

section one
variable {Name B : Type}

/-- The Held with the anchor and the seal of another. -/
def graft (setup held : Held Name) : Held Name := { held with anchor := setup.anchor, sealed := setup.sealed }

/-- Only the keys of copies and proofs act. -/
def ownReplace (key : HeldKey) (salt : Bytes) (held : Held Name) : Held Name := if linkOwnS key then key.replace salt held else held

theorem putAll_own (σ : HeldKey → Bytes) (held : Held Name) : ∀ l : List HeldKey, putAll ownReplace l σ held = putAll HeldKey.replace (l.filter fun k => linkOwnS k) σ held
  | [] => rfl
  | k :: l => by
    show ownReplace k (σ k) (putAll ownReplace l σ held) = _
    rw [putAll_own σ held l, List.filter_cons, ownReplace]
    by_cases o : linkOwnS k
    · rw [if_pos o, if_pos (decide_eq_true o)]; rfl
    · rw [if_neg o, if_neg (by simpa using o)]

theorem graft_own (setup : Held Name) (key : HeldKey) (salt : Bytes) (held : Held Name) : graft setup (ownReplace key salt held) = ownReplace key salt (graft setup held) := by
  unfold ownReplace
  split_ifs with o
  · cases key with
    | anchor => exact o.elim
    | sealed => exact o.elim
    | copy c p => simp only [HeldKey.replace, graft]; split_ifs <;> rfl
    | proof k p => rfl
  · rfl

/-- **The joined salts**: the setup's on anchor and seal, the link's on copies and proof. -/
theorem salt_join (keys : List HeldKey) (σ₀ σ : HeldKey → Bytes) {setup held : Held Name} (anchor : held.anchor = setup.anchor) (sealed : held.sealed = setup.sealed) :
    saltHeld keys (fun k => if linkOwnS k then σ k else σ₀ k) held = saltHeld (keys.filter fun k => linkOwnS k) σ (graft (saltHeld keys σ₀ setup) held) := by
  have proofs : proofKeys (keys.filter fun k => linkOwnS k) = proofKeys keys := by
    induction keys with
    | nil => rfl
    | cons k l ih => cases k <;> simp [linkOwnS, proofKeys] at ih ⊢ <;> exact ih
  simp only [saltHeld, proofs]
  simp only [graft, anchor, sealed, List.mem_filter, linkOwnS, decide_false, decide_true, Bool.false_eq_true, and_false, and_true, if_false, if_true, saltedAt, false_and]

/-- All salts of copies and proof of entry i at once. -/
theorem own_stable {p : PMF (List (Held Name) × B)} (i : ℕ) {l : List HeldKey} (nodup : l.Nodup)
    (each : ∀ replace, Held.Resalts replace → (∀ salt held, (replace salt held).anchor = held.anchor ∧ (replace salt held).sealed = held.sealed) →
      Stable p (resalt 32 fun salt both => (both.1.modify i (replace salt), both.2))) :
    Stable p fun both => (draws (lawOf (drawBytes 32)) l).map fun σ => (both.1.modify i (putAll ownReplace l σ), both.2) := by
  have put : ∀ (σ : HeldKey → Bytes) (both : List (Held Name) × B) (l : List HeldKey),
      putAll (fun key salt (both : List (Held Name) × B) => (both.1.modify i (ownReplace key salt), both.2)) l σ both = (both.1.modify i (putAll ownReplace l σ), both.2) := fun σ both l => by
    induction l with
    | nil => exact Prod.ext (List.modify_id ..).symm rfl
    | cons key l ih =>
      refine (congrArg (fun b : List (Held Name) × B => (b.1.modify i (ownReplace key (σ key)), b.2)) ih).trans ?_
      simp only [List.modify_modify_eq]; rfl
  have := Stable.all (q := lawOf (drawBytes 32)) (replace := fun key salt (both : List (Held Name) × B) => (both.1.modify i (ownReplace key salt), both.2)) nodup fun key _ => by
    by_cases o : linkOwnS key
    · have e : ownReplace (Name := Name) key = key.replace := funext₂ fun _ _ => if_pos o
      rw [e]
      refine each _ key.resalts fun salt held => ?_
      cases key with
      | anchor => exact o.elim
      | sealed => exact o.elim
      | copy c p => simp only [HeldKey.replace]; split_ifs <;> exact ⟨rfl, rfl⟩
      | proof k p => exact ⟨rfl, rfl⟩
    · have e : ∀ salt, ownReplace (Name := Name) key salt = id := fun _ => funext fun _ => if_neg o
      refine stable_of_bind ?_
      simp only [e, List.modify_id]
      exact (congrArg _ (funext fun g => PMF.map_const _ g)).trans (PMF.bind_pure _)
  simpa only [put] using this

end one

/-! ## 2. Draws, each redrawn -/

section many
variable {K X Y Z : Type} [Inhabited X] [Inhabited Z]

/-- If each object's law is kept by a kernel, the family's law is kept by all kernels at once. -/
theorem draws_kernel (p : PMF X) (q : PMF Z) (F : K → X → Y) (G : K → Z → Y → Y) : ∀ {l : List K}, l.Nodup → (∀ n ∈ l, (p.map (F n)).bind (fun y => q.map (G n · y)) = p.map (F n)) →
    (draws p l).map (fun g n => if n ∈ l then some (F n (g n)) else none) =
      (draws p l).bind fun g => (draws q l).map fun z n => if n ∈ l then some (G n (z n) (F n (g n))) else none
  | [], _, _ => by simp only [draws, PMF.pure_map, PMF.pure_bind, List.not_mem_nil, if_false]
  | a :: l, nodup, keeps => by
    obtain ⟨new, nodup⟩ := List.nodup_cons.1 nodup
    have ih := draws_kernel p q F G nodup fun n m => keeps n (List.mem_cons_of_mem _ m)
    have left : ∀ (g : K → X) x n, (if n ∈ a :: l then some (F n (Function.update g a x n)) else none) =
        Function.update (fun n => if n ∈ l then some (F n (g n)) else none) a (some (F a x)) n := fun g x n => by
      by_cases e : n = a
      · subst e; simp
      · simp [e]
    have right : ∀ (g : K → X) x (z : K → Z) w n, (if n ∈ a :: l then some (G n (Function.update z a w n) (F n (Function.update g a x n))) else none) =
        Function.update (fun n => if n ∈ l then some (G n (z n) (F n (g n))) else none) a (some (G a w (F a x))) n := fun g x z w n => by
      by_cases e : n = a
      · subst e; simp
      · simp [e]
    have one : ∀ f : K → Option Y, p.map (fun x => Function.update f a (some (F a x))) = p.bind fun x => q.map fun w => Function.update f a (some (G a w (F a x))) := fun f => by
      have := congrArg (PMF.map fun y => Function.update f a (some y)) (keeps a List.mem_cons_self)
      simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def] at this
      exact this.symm
    simp only [draws, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, left, right]
    calc ((draws p l).bind fun g => p.map fun x => Function.update (fun n => if n ∈ l then some (F n (g n)) else none) a (some (F a x)))
        = ((draws p l).map fun g n => if n ∈ l then some (F n (g n)) else none).bind fun f => p.map fun x => Function.update f a (some (F a x)) := by
          rw [PMF.bind_map]; rfl
      _ = (draws p l).bind fun g => (draws q l).bind fun z => p.bind fun x => q.map fun w =>
            Function.update (fun n => if n ∈ l then some (G n (z n) (F n (g n))) else none) a (some (G a w (F a x))) := by
          rw [ih, PMF.bind_bind]; simp only [PMF.bind_map, Function.comp_def, one]
      _ = _ := congrArg _ (funext fun g => PMF.bind_comm ..)

end many

/-! ## 3. Lists -/

section lists
variable {Name : Type}

def relink (setup : Held Name) (x : (ℕ → Name × TreeShape × Leaves) × Attempts Name (Bytes × (ℕ → Bytes))) : Held Name := { setup with copy := x.1, attempts := x.2 }

/-- Anchors, seals and numbers of copies agree. -/
def SameBase (a b : List (Held Name)) : Prop := List.Forall₂ (fun s h => h.anchor = s.anchor ∧ h.sealed = s.sealed ∧ h.copies = s.copies) a b

theorem graft_self {a b : List (Held Name)} (same : SameBase a b) : List.zipWith graft a b = b := by
  induction same with
  | nil => rfl
  | @cons s h _ _ e _ ih => rw [List.zipWith_cons_cons, ih, graft, ← e.1, ← e.2.1]

theorem relink_graft : ∀ {S a b : List (Held Name)}, SameBase a b → S.map (·.copies) = a.map (·.copies) →
    List.zipWith relink S (b.map fun h => (h.copy, h.attempts)) = List.zipWith graft S b
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, e => nomatch e
  | s :: S, _ :: _, _ :: _, .cons e rest, c => by
    simp only [List.map_cons, List.cons.injEq] at c
    simp only [List.map_cons, List.zipWith_cons_cons, relink_graft rest c.2, relink, graft, e.2.2, c.1]

theorem graft_modify {f : Held Name → Held Name} (comm : ∀ s h, graft s (f h) = f (graft s h)) : ∀ (S l : List (Held Name)) (i : ℕ),
    List.zipWith graft S (l.modify i f) = (List.zipWith graft S l).modify i f
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp
  | s :: S, h :: l, 0 => by simp [comm]
  | s :: S, h :: l, i + 1 => by simp [graft_modify comm S l i]

theorem graft_putAll (keys : List HeldKey) (σ : HeldKey → Bytes) (s h : Held Name) : graft s (putAll ownReplace keys σ h) = putAll ownReplace keys σ (graft s h) := by
  induction keys with
  | nil => rfl
  | cons k l ih => exact (graft_own s k _ _).trans (congrArg _ ih)

theorem join_lists (keys : List HeldKey) (σ₀ σ : Salts2) {a b : List (Held Name)} (same : SameBase a b) :
    ((List.zipWith graft ((a.modify 0 (saltHeld keys σ₀.1)).modify 1 (saltHeld keys σ₀.2)) b).modify 0 (putAll ownReplace keys σ.1)).modify 1 (putAll ownReplace keys σ.2) =
      (b.modify 0 (saltHeld keys (joinS linkOwnS σ₀ σ).1)).modify 1 (saltHeld keys (joinS linkOwnS σ₀ σ).2) := by
  have one : ∀ (x y : HeldKey → Bytes) {s h : Held Name}, h.anchor = s.anchor → h.sealed = s.sealed →
      putAll ownReplace keys y (graft (saltHeld keys x s) h) = saltHeld keys (fun k => if linkOwnS k then y k else x k) h := fun x y _ _ e e' => by
    rw [putAll_own, putAll_held, salt_join keys x y e e']
  rcases same with _ | ⟨e, _ | ⟨e', rest⟩⟩
  · rfl
  · simp [one _ _ e.1 e.2.1, joinS]
  · simp [one _ _ e.1 e.2.1, one _ _ e'.1 e'.2.1, joinS, graft_self rest]

end lists

/-! ## 4. The family -/

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  (honest : Honest protocol Secrets Tape Report) (later : LinkStrategies protocol Secrets Tape) (secrets : Secrets) (string : List Bytes)

/-- What the setup holds at given coins, and what a link holds, with the provers of the batches after it. -/
def setupHolds (coins : ℕ → SetupCoins) (r : T.Randomness) : Holds' honest := ((honest.held honest.first secrets string coins r).map Held.trim, (honest.strategy · secrets r))
def linkHolds (n : ℕ) (fresh : later.Fresh) (coins : ℕ → SetupCoins) (r : T.Randomness) : Holds' honest :=
  (((honest.afterLink later n fresh).held honest.first secrets string coins r).map Held.trim, (later.strategy · secrets r fresh))

theorem via_base {Name Secret : Type} {part : Committed Name Secret} (prover : part.Prover) (link : LinkProof Name) (p : LinkProver Name) (string : List Bytes) {setup coins : SetupCoins}
    (same : coins.root = setup.root ∧ coins.point = setup.point) : let h := ((prover.via link (some p)).held string coins).trim; let s := (prover.held string setup).trim
    h.anchor = s.anchor ∧ h.sealed = s.sealed ∧ h.copies = s.copies := by
  obtain ⟨a, b, c⟩ := setup
  obtain ⟨a', b', c'⟩ := coins
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨rfl, rfl, rfl⟩

theorem after_base {Weights : Type} (P : LinkedProtocol Weights Safeguard Verdict) (c : P.Committers) (p : LinkProver P.Name × LinkProver P.Name) {setup coins : ℕ → SetupCoins}
    (same : ∀ i, (coins i).root = (setup i).root ∧ (coins i).point = (setup i).point) :
    SameBase ((c.held string setup).map Held.trim) (((P.committersAfter c (p.map some some)).held string coins).map Held.trim) := by
  obtain ⟨P, links⟩ := P
  obtain ⟨model, safeguard⟩ := c
  refine .cons (via_base model links.model p.1 string (same 0)) ?_
  dsimp only [LinkedProtocol.committersAfter, Protocol.via, Prod.map]
  revert safeguard
  generalize links.safeguard = link
  generalize P.safeguard = guard
  intro safeguard
  cases guard with
  | none => exact .nil
  | some part => exact .cons (via_base (safeguard part rfl) link p.2 string (same 1)) .nil

theorem link_base (n : ℕ) (fresh : later.Fresh) {setup coins : ℕ → SetupCoins} (same : ∀ i, (coins i).root = (setup i).root ∧ (coins i).point = (setup i).point) (r : T.Randomness) :
    SameBase (setupHolds honest secrets string setup r).1 (linkHolds honest later secrets string n fresh coins r).1 :=
  after_base string ⟨protocol honest.first, later.links honest.first⟩ (honest.committers honest.first secrets r) (later.provers honest.first secrets r n fresh) same

variable (links : ℕ) (coins : ℕ → ℕ → SetupCoins) (keys : List HeldKey)

/-- All that setup and links hold. -/
def familyHolds (x : T.Randomness × (ℕ → later.Fresh)) : Holds' honest × (ℕ → Option (Holds' honest)) :=
  (setupHolds honest secrets string (coins 0) x.1, fun n => if n ∈ List.range' 1 links then some (linkHolds honest later secrets string n (x.2 n) (coins n) x.1) else none)

/-- The same with drawn salts. -/
def familySalted (x : T.Randomness × (ℕ → later.Fresh)) (σ₀ : Salts2) (σ : ℕ → Salts2) : Holds' honest × (ℕ → Option (Holds' honest)) :=
  (saltBoth honest keys σ₀ (setupHolds honest secrets string (coins 0) x.1),
    fun n => if n ∈ List.range' 1 links then some (saltBoth honest keys (joinS linkOwnS σ₀ (σ n)) (linkHolds honest later secrets string n (x.2 n) (coins n) x.1)) else none)

theorem saltsLaw_stable {p : PMF (Holds' honest)} {f : HeldKey → Bytes → Held (protocol honest.first).Name → Held (protocol honest.first).Name}
    (each : ∀ i, Stable p fun both => (draws (lawOf (drawBytes 32)) keys).map fun σ => (both.1.modify i (putAll f keys σ), both.2)) :
    (p.bind fun y => (saltsLaw keys).map fun σ => ((y.1.modify 0 (putAll f keys σ.1)).modify 1 (putAll f keys σ.2), y.2)) = p := by
  refine Eq.trans (congrArg (PMF.bind _) (funext fun x => ?_)) ((each 0).then (each 1)).law
  simp only [saltsLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp]; rfl

/-- **All salts of setup and links at once.** -/
theorem family_salted {admits sizes} (form : honest.FormLinks later links admits sizes) (nodup : keys.Nodup)
    (same : ∀ n i, (coins n i).root = (coins 0 i).root ∧ (coins n i).point = (coins 0 i).point) :
    (aheadLaw honest later links).map (familyHolds honest later secrets string links coins) =
      (aheadLaw honest later links).bind fun x => (saltsLaw keys).bind fun σ₀ => (draws (saltsLaw keys) (List.range' 1 links)).map (familySalted honest later secrets string links coins keys x σ₀) := by
  let X₀ (r : T.Randomness) := ((honest.held honest.first secrets string (coins 0) r).map Held.trim, (honest.strategy · secrets r), (later.strategy · secrets r), fun number fresh coins =>
    ((honest.afterLink later number fresh).held honest.first secrets string coins r).map fun held => (held.trim.copy, held.attempts))
  let Φ (X : type_of% (X₀ (lawOf honest.sample).support_nonempty.choose)) (g : ℕ → later.Fresh) : Holds' honest × (ℕ → Option (Holds' honest)) :=
    ((X.1, X.2.1), fun n => if n ∈ List.range' 1 links then some (List.zipWith relink X.1 (X.2.2.2 n (g n) (coins n)), fun mode => X.2.2.1 mode (g n)) else none)
  have base := fun n fresh r => link_base honest later secrets string n fresh (same n) r
  have copies : ∀ (σ₀ : Salts2) (l : List (Held (protocol honest.first).Name)), ((l.modify 0 (saltHeld keys σ₀.1)).modify 1 (saltHeld keys σ₀.2)).map (·.copies) = l.map (·.copies) := fun σ₀ l => by
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl
  have linkOf : ∀ r n fresh (S : List (Held (protocol honest.first).Name)), S.map (·.copies) = (setupHolds honest secrets string (coins 0) r).1.map (·.copies) →
      List.zipWith relink S ((X₀ r).2.2.2 n fresh (coins n)) = List.zipWith graft S (linkHolds honest later secrets string n fresh (coins n) r).1 := fun r n fresh S c => by
    rw [← relink_graft (base n fresh r) c]
    simp only [X₀, linkHolds, List.map_map]; rfl
  have first : ∀ r g, familyHolds honest later secrets string links coins (r, g) = Φ (X₀ r) g := fun r g =>
    Prod.ext rfl (funext fun n => if_congr Iff.rfl (congrArg some (Prod.ext ((linkOf r n (g n) _ rfl).trans (graft_self (base n (g n) r))).symm rfl)) rfl)
  have A : ((lawOf honest.sample).map X₀).bind (fun X => (saltsLaw keys).map fun σ => ((X.1.modify 0 (saltHeld keys σ.1)).modify 1 (saltHeld keys σ.2), X.2)) = (lawOf honest.sample).map X₀ := by
    have each := fun i => held_stable (p := (lawOf honest.sample).map X₀) i nodup fun replace r => FreshIn.stable (form.saltsBefore secrets string (coins 0) i replace r)
    refine Eq.trans (congrArg (PMF.bind _) (funext fun x => ?_)) ((each 0).then (each 1)).law
    simp only [saltsLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp]; rfl
  have B : ∀ r (σ₀ : Salts2), (draws (lawOf later.draw) (List.range' 1 links)).map (Φ (((X₀ r).1.modify 0 (saltHeld keys σ₀.1)).modify 1 (saltHeld keys σ₀.2), (X₀ r).2)) =
      (draws (lawOf later.draw) (List.range' 1 links)).bind fun g => (draws (saltsLaw keys) (List.range' 1 links)).map (familySalted honest later secrets string links coins keys (r, g) σ₀) := fun r σ₀ => by
    let S := ((X₀ r).1.modify 0 (saltHeld keys σ₀.1)).modify 1 (saltHeld keys σ₀.2)
    have kernel := draws_kernel (lawOf later.draw) (saltsLaw keys)
      (fun n fresh => ((List.zipWith graft S (linkHolds honest later secrets string n fresh (coins n) r).1, (linkHolds honest later secrets string n fresh (coins n) r).2) : Holds' honest))
      (fun _ σ y => ((y.1.modify 0 (putAll ownReplace keys σ.1)).modify 1 (putAll ownReplace keys σ.2), y.2)) (List.nodup_range' (s := 1) (n := links)) fun n m => by
        refine saltsLaw_stable honest keys fun i => ?_
        have inside : n ∈ Set.Icc 1 links := by have := List.mem_range'_1.1 m; exact ⟨this.1, by omega⟩
        have own := own_stable (p := (lawOf later.draw).map fun fresh => linkHolds honest later secrets string n fresh (coins n) r) i nodup fun replace re keeps =>
          FreshIn.stable (form.saltsOfLink n inside secrets string (coins n) r i replace re keeps)
        have := stable_map own (fun y : Holds' honest => ((List.zipWith graft S y.1, y.2) : Holds' honest))
          (r' := fun both => (draws (lawOf (drawBytes 32)) keys).map fun σ => (both.1.modify i (putAll ownReplace keys σ), both.2)) fun y => by
            rw [PMF.map_comp]
            exact congrArg (PMF.map · _) (funext fun σ => Prod.ext (graft_modify (graft_putAll keys σ) S y.1 i) rfl)
        rwa [PMF.map_comp] at this
    have := congrArg (PMF.map fun f => ((S, (X₀ r).2.1), f)) kernel
    simp only [PMF.map_bind, PMF.map_comp] at this
    refine Eq.trans ?_ (this.trans ?_)
    on_goal 1 => refine congrArg (PMF.map · _) (funext fun g => Prod.ext rfl (funext fun n => ?_))
    on_goal 2 => refine congrArg _ (funext fun g => congrArg (PMF.map · _) (funext fun σ => Prod.ext rfl (funext fun n => ?_)))
    · simp only [Φ, Function.comp]
      by_cases m : n ∈ List.range' 1 links
      · rw [if_pos m, if_pos m, linkOf r n (g n) S (copies σ₀ _)]; rfl
      · rw [if_neg m, if_neg m]
    · simp only [familySalted, Function.comp]
      by_cases m : n ∈ List.range' 1 links
      · rw [if_pos m, if_pos m]
        exact congrArg some (Prod.ext (join_lists keys σ₀ (σ n) (base n (g n) r)) rfl)
      · rw [if_neg m, if_neg m]
  calc (aheadLaw honest later links).map (familyHolds honest later secrets string links coins)
      = ((lawOf honest.sample).map X₀).bind fun X => (draws (lawOf later.draw) (List.range' 1 links)).map (Φ X) := by
        simp only [aheadLaw, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, first]
    _ = (lawOf honest.sample).bind fun r => (saltsLaw keys).bind fun σ₀ => (draws (lawOf later.draw) (List.range' 1 links)).bind fun g =>
          (draws (saltsLaw keys) (List.range' 1 links)).map (familySalted honest later secrets string links coins keys (r, g) σ₀) := by
        rw [← A]; simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, B]
    _ = _ := by
        simp only [aheadLaw, PMF.bind_bind, PMF.bind_map, Function.comp_def]
        exact congrArg _ (funext fun r => PMF.bind_comm ..)

end FlashProve.Compiler.Twin2
