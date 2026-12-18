-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/UnsaltedForm.lean: drawing the salts keeps the sizes, the numbers of queries and the one release.
-/
import FaceProof.Unsalted
import FaceProof.UnsaltedHides

set_option autoImplicit false
noncomputable section

namespace FlashProve.Compiler
open VerifiableInference

variable {Name α β γ δ Secret Weights Safeguard Verdict : Type} [DecidableEq Name]

/-- At the same answers, two programs make as many queries and end in related results. -/
inductive SameQueries (Related : α → β → Prop) : DeterministicOracleAlgorithm α → DeterministicOracleAlgorithm β → Prop
  | done {a b} : Related a b → SameQueries Related (.done a) (.done b)
  | query {input input' next next'} : (∀ answer, SameQueries Related (next answer) (next' answer)) → SameQueries Related (.query input next) (.query input' next')

theorem SameQueries.refl : ∀ x : DeterministicOracleAlgorithm α, SameQueries Eq x x
  | .done _ => .done rfl
  | .query _ next => .query fun answer => refl (next answer)

theorem SameQueries.bind {R : α → β → Prop} {S : γ → δ → Prop} {x y f g} (first : SameQueries R x y) (rest : ∀ a b, R a b → SameQueries S (f a) (g b)) :
    SameQueries S (x >>= f) (y >>= g) := by
  induction first with
  | done h => exact rest _ _ h
  | query _ ih => exact .query ih

theorem SameQueries.same {S : γ → δ → Prop} {x : DeterministicOracleAlgorithm α} {f g} (rest : ∀ a, SameQueries S (f a) (g a)) :
    SameQueries S (x >>= f) (x >>= g) := (refl x).bind fun a _ e => e ▸ rest a

theorem SameQueries.bound {R : α → β → Prop} {x y} (h : SameQueries R x y) : ∀ {n}, y.asExperimentStep.QueryBound n → x.asExperimentStep.QueryBound n := by
  induction h with
  | done => exact fun {n} _ => by cases n <;> trivial
  | query _ ih => exact fun {n} h => by cases n; exacts [h.elim, fun answer => ih answer (h answer)]

theorem SameQueries.hash (a b : Bytes) : SameQueries Eq (hash a) (hash b) := .query fun _ => .done rfl

theorem SameQueries.mapM {Q : γ → δ → Prop} {R : α → β → Prop} {f g} (each : ∀ a b, Q a b → SameQueries R (f a) (g b)) {l l'} (h : List.Forall₂ Q l l') :
    SameQueries (List.Forall₂ R) (l.mapM f) (l'.mapM g) := by
  suffices ∀ acc acc', List.Forall₂ R acc acc' → SameQueries (List.Forall₂ R) (List.mapM.loop f l acc) (List.mapM.loop g l' acc') from this _ _ .nil
  induction h with
  | nil => exact fun _ _ h => .done (List.forall₂_reverse_iff.2 h)
  | cons head _ ih => exact fun _ _ h => (each _ _ head).bind fun _ _ r => ih _ _ (.cons r h)

theorem SameQueries.build (shape : TreeShape) {leaves leaves' : Leaves} (same : ∀ place, (leaves place).2 = (leaves' place).2) :
    SameQueries (·.root = ·.root) (shape.build leaves) (shape.build leaves') := by
  refine (mapM (Q := Eq) (R := Eq) (fun place _ e => ?_) (List.forall₂_refl _)).bind fun digests _ e => ?_
  · rw [← e, same]
    cases shape.rule
    exacts [hash _ _, refl _, refl _]
  · obtain rfl := List.forall₂_eq_eq_eq ▸ e
    dsimp only
    split
    exacts [.same fun _ => .same fun _ => .done rfl, .same fun _ => .done rfl]

theorem SameQueries.run : ∀ (strategy : Strategy Name α) salts transcript trees trees' file file',
    SameQueries (·.2 = ·.2) ((strategy.salted salts).run transcript trees file) (strategy.run transcript trees' file')
  | .done _, _, _, _, _, _, _ => .done rfl
  | .message _ next, _, _, _, _, _, _ => run next _ _ _ _ _ _
  | .oracle _ shape _ next, _, _, _, _, _, _ => by
    refine (build shape fun _ => by rfl).bind fun _ _ e => ?_
    rw [show Tree.root _ = _ from e]; exact .same fun _ => run next _ _ _ _ _ _
  | .coins _ next, _, _, _, _, _, _ => .same fun _ => .same fun _ => run (next _) _ _ _ _ _ _
  | .draw _ next, _, _, _, _, _, _ | .work _ next, _, _, _, _, _, _ => .same fun _ => .same fun _ => .same fun _ => run (next _) _ _ _ _ _ _
  | .answer _ _ _ next, _, _, _, _, _, _ => .same fun _ => run next _ _ _ _ _ _

theorem SameQueries.write (attempts : Attempts Name α) (salts retry label statement trees trees') :
    SameQueries (·.2.2 = ·.2.2) ((attempts.salted salts).write retry label statement trees) (attempts.write retry label statement trees') := by
  refine bind (R := (·.2.2 = ·.2.2)) (.same fun _ => (run _ _ _ _ _ _ _).bind fun _ _ e => .done e) fun a b e => ?_
  rw [show a.2.2 = _ from e]
  split
  exacts [.same fun _ => (run _ _ _ _ _ _ _).bind fun _ _ e => .done e, .done e]

theorem SameQueries.release {part : Committed Name Secret} (prover : part.Prover) (salts string) :
    SameQueries (fun _ _ => True) (part.salted.release string (prover.salted salts)) (part.release string prover) := by
  refine (build _ fun _ => by rfl).bind fun anchor anchor' e => ?_
  refine (mapM (Q := Eq) (R := (·.root = ·.root)) (fun _ _ e => by subst e; exact build _ fun _ => rfl) (List.forall₂_refl _)).bind fun _ _ copies => ?_
  refine (mapM (fun _ _ _ => hash _ _) copies).bind fun _ _ e' => ?_
  obtain rfl := List.forall₂_eq_eq_eq ▸ e'
  rw [show anchor.root = _ from e]
  refine .same fun _ => .same fun _ => (build _ fun _ => by rfl).bind fun sealed _ e => ?_
  rw [show sealed.root = _ from e]
  exact .same fun _ => .same fun _ => (write _ _ _ _ _ _ _).bind fun _ _ _ => .done trivial

theorem SameQueries.releaseIfAny (salts string) : ∀ (old : Option (Committed Name Secret)) (provers : ∀ part, old = some part → part.Prover),
    SameQueries (fun _ _ => True) ((old.map Committed.salted).pelim (pure {}) fun part mem => part.release string (saltedIfAny salts old provers part mem))
      (old.pelim (pure {}) fun part mem => part.release string (provers part mem))
  | none, _ => .done trivial
  | some _, _ => release _ _ _

theorem Strategy.regular_salted : ∀ (strategy : Strategy Name α) salts trees taken, strategy.Regular trees taken → (strategy.salted salts).Regular trees taken
  | .done _, _, _, _, h => h
  | .message _ next, _, _, _, h => regular_salted next _ _ _ h
  | .oracle _ _ _ next, _, _, _, h => ⟨h.1, h.2.1, regular_salted next _ _ _ h.2.2⟩
  | .coins _ next, _, _, _, h => ⟨h.1, fun _ good => regular_salted (next _) _ _ _ (h.2 _ good)⟩
  | .draw _ next, _, _, _, h => ⟨h.1, h.2.1, fun _ good => regular_salted (next _) _ _ _ (h.2.2 _ good)⟩
  | .answer _ _ _ next, _, _, _, h => ⟨h.1, regular_salted next _ _ _ h.2⟩
  | .work _ next, _, _, _, h => ⟨h.1, regular_salted (next _) _ _ _ h.2⟩

theorem Attempts.small_salted {attempts : Attempts Name α} {oracles oracles' sizes} (salts) (same : bareOracles oracles' = bareOracles oracles)
    (h : attempts.Small oracles sizes) : (attempts.salted salts).Small oracles' sizes := by
  have shapes := congrArg (List.map fun oracle => (oracle.1, oracle.2.1)) same
  rw [bareOracles, bareOracles, List.map_map, List.map_map] at shapes
  refine ⟨h.1, (congrArg (Strategy.Regular _ · 0) shapes).mpr (Strategy.regular_salted _ _ _ _ h.2.1), fun tosses => ?_⟩
  obtain ⟨moves, -, sent⟩ := play_salted tosses same (attempts false).2 (salts ⟨2, ·⟩) [] (sent := []) rfl
  have count := congrArg List.length sent
  rw [bareOracles, bareOracles, List.length_map, List.length_map] at count
  exact ⟨(congrArg List.length moves).trans_le (h.2.2 tosses).1, (congrArg (states · false) moves).trans_le (h.2.2 tosses).2.1,
    count.trans_le (h.2.2 tosses).2.2⟩

variable {T : ServiceTypes} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} {Secrets Report : Type} {Tape : T.Mode → Type}
  {honest : Honest protocol Secrets Tape Report} {trees leaves : ℕ}

theorem FreshIn.map {Ω V : Type} {law : PMF Ω} {value : Ω → V} {length : ℕ} {replace : Bytes → V → V} (f : V → V)
    (fresh : FreshIn law value length replace) (comm : ∀ salt v, f (replace salt v) = replace salt (f v)) :
    FreshIn law (fun ω => f (value ω)) length replace := by
  unfold FreshIn at *
  rw [show (fun ω => f (value ω)) = f ∘ value from rfl, ← PMF.map_comp, fresh, PMF.map_bind]
  congr 1; funext ω
  rw [PMF.map_comp]; congr 1; funext salt; exact comm salt _

theorem Held.trim_resalts {replace : Bytes → Held Name → Held Name} (resalts : Held.Resalts replace) (salt : Bytes) (held : Held Name) :
    (replace salt held).trim = replace salt held.trim := by
  have cut (shape : TreeShape) (leaves : Leaves) (place : ℕ) :
      (fun q => if q < shape.leaves then shape.withSalt leaves place salt q else default) =
        shape.withSalt (fun q => if q < shape.leaves then leaves q else default) place salt := by
    funext q
    unfold TreeShape.withSalt
    by_cases h : shape.rule.saltLength ≠ 0 ∧ place < shape.leaves
    · rw [if_pos h, if_pos h]
      by_cases e : q = place
      · subst e; simp [h.2]
      · simp [Function.update_of_ne e]
    · rw [if_neg h, if_neg h]
  cases resalts with
  | anchor place => simp only [Held.trim, cut]
  | sealed => rfl
  | proof => rfl
  | copy copy place =>
    by_cases inside : 1 ≤ copy ∧ copy ≤ held.copies
    · simp only [Held.trim, inside, and_self, if_true]
      congr 1; funext other
      by_cases e : other = copy
      · subst e; simp only [inside, and_self, if_true, Function.update_self, cut]
      · simp only [Function.update_of_ne e]
    · simp only [Held.trim, inside, if_false]

theorem trim_modify {replace : Bytes → Held Name → Held Name} (resalts : Held.Resalts replace) (salt : Bytes) (i : ℕ) (list : List (Held Name)) :
    (list.modify i (replace salt)).map Held.trim = (list.map Held.trim).modify i (replace salt) := by
  induction list generalizing i with
  | nil => simp
  | cons held rest ih => cases i <;> simp [Held.trim_resalts resalts, ih]

theorem form_ofUnsalted {admits sizes} (small : honest.Small admits sizes) (within : honest.Within trees leaves) :
    (honest.ofUnsalted trees leaves).Form admits sizes where
  draws := ⟨withSalts_noQuery small.draws.1 _ _ _, fun mode => withSalts_noQuery (small.draws.2 mode) _ _ _⟩
  oneRelease mode secrets randomness :=
    congrArg (fun both => (⟨both.1.salted, both.2.salted randomness.2⟩ : Σ protocol : Protocol _ _ _, protocol.Committers))
      (small.oneRelease mode secrets randomness.1)
  saltsOffline secrets string coins i replace resalts :=
    (saltsOffline_ofUnsalted within secrets string coins i replace resalts).map (fun both => (both.1.map Held.trim, both.2))
      fun salt both => Prod.ext (trim_modify resalts salt i both.1) rfl
  saltsOnline := saltsOnline_ofUnsalted within
  slots := small.slots
  offline secrets string coins long randomness mem := by
    obtain ⟨count, each⟩ := small.offline secrets string coins long randomness.1 (mem_withSalts.1 mem).1
    refine ⟨SameQueries.bound (R := fun _ _ => True) (SameQueries.bind (R := fun _ _ => True) (.same fun _ => (SameQueries.release _ _ _).bind fun _ _ _ =>
      (SameQueries.releaseIfAny _ _ _ _).bind fun _ _ _ => .done trivial) fun _ _ _ => .done trivial) count, fun held mem => ?_⟩
    obtain ⟨old, inside, rfl⟩ := List.mem_map.1 (held_ofUnsalted honest trees leaves honest.first secrets string coins randomness.1 randomness.2 ▸ mem)
    obtain ⟨first, rest⟩ := each old.1 (List.fst_mem_of_mem_zipIdx inside)
    exact ⟨Attempts.small_salted _ (by rfl) first, rest⟩
  online after runs tape mem := by
    let before : Before T Secrets := { after with randomness := after.randomness.1 }
    obtain ⟨first, count⟩ := small.online before ((runs_ofUnsalted honest trees leaves before _ admits).1 runs).1 tape.1 (mem_withSalts.1 mem).1
    intro attempts
    rw [show attempts = _ from attempts_ofUnsalted honest trees leaves before after.randomness.2 tape]
    exact ⟨Attempts.small_salted _ (copies_ofUnsalted honest trees leaves before _ tape) first,
      fun statement given => (SameQueries.write _ _ _ _ _ _ _).bound (count statement given)⟩

end FlashProve.Compiler
