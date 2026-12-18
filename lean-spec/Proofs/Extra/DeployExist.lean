-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Extra.DeployRows
import Proofs.Extra.DeploySpec
import Proofs.Extra.LongFit
import Proofs.JointTests.Secrets

/-! Deployments have secrets with specified provers, and quiet ones. -/

set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical Proofs.Conditions
namespace Proofs.Extra.Deploy
open Statements Proofs.Front Proofs.Core Proofs.Sites Proofs.SiteChecks Reading
variable {z : Whole} {r : Reading z}

theorem some_fill (F) : ∃ f : r.Fill, f.Fits = F ∧ ∀ j s, (f.own j).HaveWitnesses s := by
  choose setup same all using fun j => (Proved.judgeWitnessesExist _ (r.setup j)).2.1
  refine ⟨⟨fun _ => ⟨0, 0, 0⟩, fun i _ => ⟨0, (served (r.V i) 0).choose⟩, F, setup, fun j => (Proved.judgeWitnessesExist _ (r.setup j)).1.some.2⟩, rfl, fun j => ?_⟩
  have a := all j; have b := (same j).trans (r.based j)
  dsimp only [Fill.own]; generalize setup j = X at a b ⊢
  obtain ⟨_, _, _, _, _⟩ := X; cases b; exact a

theorem near (i j) (ne : j ≠ i) (e : z.commitmentOf i true = z.commitmentOf j true) : Near ((r.V i).rooms.setup 0) ((r.V j).rooms.setup 0) (r.data i 0) (r.data j 0) :=
  have k := r.sharing.alike i j ne.symm e
  ⟨KL.Final.Proof.shaped_eq (congrArg Prod.fst k.1), k.2, congrArg Prod.snd k.1⟩

/-- From weights that are equal where they have to be. -/
theorem build_on (F) (w : ∀ i, (r.V i).iop.Weights) (same : ∀ i j, z.commitmentOf i false = z.commitmentOf j false → arrayOf (w i).1 = arrayOf (w j).1)
    (m : ∀ j, (r.E (z.committing j)).reference.Secret) (tied : ∀ e, (r.E e).Matches (w (z.batchProverOf e)) (arrayOf (m (z.referenceOf e))))
    (fits : ∀ j s p l, F j s p l → (z.batchProver j).isRestricted p.1 → Hush (r.V j) (arrayOf (w j).1)) (g : ∀ j, Option (r.V j).iop.Safeguard) (single : Set.InjOn (z.commitmentOf · true) {j | (g j).isSome})
    (held : ∀ j, (r.J j).iop.Secrets) : ∃ (f : r.Fill) (y : f.install.Secrets), (f.Fits = F ∧ y.judge = held ∧ (∀ j, (y.coServices.own j).1 = w j) ∧ ∀ j, ∀ x ∈ g j, (y.coServices.own j).2 = x) ∧ y.masters.master = m := by
  obtain ⟨f₀, rfl, all⟩ := some_fill (r := r) F
  have : ∃ T, ∃ x : (Fill.co { f₀ with tables := T }).Secrets, (∀ j, (x.own j).1 = w j) ∧ ∀ j, ∀ y ∈ g j, (x.own j).2 = y := by
    obtain none | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (Fin z.batchProvers)
    · exact ⟨none.elim, ⟨none.elim, none.elim, fun _ => none.elim, fun _ => none.elim⟩, none.elim, none.elim⟩
    exact shared_secrets f₀.co near w same (fun j s p _ k part => let ⟨_, k, _⟩ := k.2 part; .inl (fits j s p _ k part)) i g single
  obtain ⟨T, x, a, b⟩ := this
  let f : r.Fill := { f₀ with tables := T }
  refine ⟨f, ⟨x, ⟨m, fun e => (congrArg ((r.E e).Matches · _) (a _)).mpr (tied e), 0, 0⟩, held, fun c => ?_, fun _ j => all j _⟩, ⟨rfl, rfl, a, b⟩, rfl⟩
  rintro (i | i) (j | j) g k
  · exact x.tied c i j g ((Fin.castAddEmb _).injective k)
  · exact absurd k number_ne
  · exact absurd k.symm number_ne
  · obtain ⟨rfl, -⟩ := number_inj k; rfl

theorem some_weights (i) : Nonempty (r.V i).iop.Weights := by
  have planned := (Long.gives (r.chose i).is (z.batchProver i).proverPasses).1
  have := Formats.faithful_of_planned (.inr planned)
  exact ⟨(Existence.partial_exist (r.V i).full_outputsAgree (r.V i).full_verdictsAgree (Long.unfixed_or (z.batchProver i).toSeparatedParameters (r.chose i).is) planned).1.choose.1⟩

theorem lay {ι} (s : ι → Fin z.batchProvers) (u : ∀ e, (r.V (s e)).iop.Weights) (same : ∀ e e', z.commitmentOf (s e) false = z.commitmentOf (s e') false → arrayOf (u e).1 = arrayOf (u e').1) :
    ∃ w : ∀ i, (r.V i).iop.Weights, (∀ i j, z.commitmentOf i false = z.commitmentOf j false → arrayOf (w i).1 = arrayOf (w j).1) ∧ ∀ e, w (s e) = u e := by
  obtain ⟨f₀, -⟩ := some_fill (r := r) ⊤
  have faithful i : (r.V i).Faithful := (f₀.site i).faithful
  have onto {i} (x : (r.V i).iop.Weights) j (e : z.commitmentOf j false = z.commitmentOf i false) : ∃ w : (r.V j).iop.Weights, arrayOf w.1 = arrayOf x.1 := by
    obtain rfl | ne := eq_or_ne i j; · exact ⟨x, rfl⟩
    exact (spread (r.sharing.written i j e.symm) (r.sharing.unfixed i j ne e.symm) x).1
  have each k : ∃ b, (∀ j, z.commitmentOf j false = k → ∃ w : (r.V j).iop.Weights, arrayOf w.1 = b) ∧ ∀ e, z.commitmentOf (s e) false = k → arrayOf (u e).1 = b := by
    by_cases a : ∃ e, z.commitmentOf (s e) false = k
    · obtain ⟨e, rfl⟩ := a; exact ⟨_, onto (u e), fun e' => same e' e⟩
    by_cases c : ∃ i, z.commitmentOf i false = k
    · obtain ⟨i, rfl⟩ := c; exact ⟨_, onto (some_weights i).some, fun e k => absurd ⟨e, k⟩ a⟩
    exact ⟨0, fun j k => absurd ⟨j, k⟩ c, fun e k => absurd ⟨e, k⟩ a⟩
  choose b all given using each
  choose w e using fun j => all _ j rfl
  exact ⟨w, fun i j k => by rw [e, e, k], fun a => (r.V _).weightsEquiv.injective (Subtype.ext ((e _).trans (given _ a rfl).symm))⟩

section
variable (g : ∀ j, Option (r.V j).iop.Safeguard) (single : Set.InjOn (z.commitmentOf · true) {j | (g j).isSome}) (held : ∀ j, (r.J j).iop.Secrets)
  (v : ∀ j, Option (r.V j).iop.Weights) (one : Set.InjOn (z.commitmentOf · false) {j | (v j).isSome})
include one
theorem given_same (a b : Σ i, {x // x ∈ v i}) (k : z.commitmentOf a.1 false = z.commitmentOf b.1 false) : arrayOf a.2.1.1 = arrayOf b.2.1.1 := by
  obtain ⟨i, x, m⟩ := a; obtain ⟨j, y, m'⟩ := b
  cases one (Option.isSome_of_mem m) (Option.isSome_of_mem m') k; cases Option.mem_unique m m'; rfl
include single
/-- From given masters, with weights that match them. -/
theorem under_masters (m : ∀ j, (r.E (z.committing j)).reference.Secret) (u : ∀ e, (r.V (z.batchProverOf e)).iop.Weights) (tied : ∀ e, (r.E e).Matches (u e) (arrayOf (m (z.referenceOf e))))
    (same : ∀ e e', z.commitmentOf (z.batchProverOf e) false = z.commitmentOf (z.batchProverOf e') false → arrayOf (u e).1 = arrayOf (u e').1)
    (apart : ∀ i e, (v i).isSome → z.commitmentOf i false ≠ z.commitmentOf (z.batchProverOf e) false) :
    ∃ (f : r.Fill) (y : f.install.Secrets), f.Fits = ⊥ ∧ y.judge = held ∧ (∀ j, ∀ x ∈ g j, (y.coServices.own j).2 = x) ∧ y.masters.master = m ∧ (∀ j, ∀ x ∈ v j, (y.coServices.own j).1 = x) ∧
      ∀ e, (y.coServices.own (z.batchProverOf e)).1 = u e := by
  obtain ⟨w, a, b⟩ := lay (r := r) (ι := (Σ i, {x // x ∈ v i}) ⊕ Fin z.comparisons) (Sum.elim (·.1) z.batchProverOf) (fun | .inl a => a.2.1 | .inr e => u e) fun
    | .inl a, .inl b => given_same v one a b | .inr e, .inr e' => same e e'
    | .inl a, .inr e => fun k => absurd k (apart _ e (Option.isSome_of_mem a.2.2)) | .inr e, .inl a => fun k => absurd k.symm (apart _ e (Option.isSome_of_mem a.2.2))
  obtain ⟨f, y, ⟨p, t, own, guard⟩, q⟩ := build_on ⊥ w a m (fun e => (congrArg ((r.E e).Matches · _) (b (.inr e))).mpr (tied e)) (fun _ _ _ _ => False.elim) g single held
  exact ⟨f, y, p, t, guard, q, fun j x k => (own j).trans (b (.inl ⟨j, x, k⟩)), fun e => (own _).trans (b (.inr e))⟩

theorem single_ties (alone : z.referenceOf.Injective) :
    ∃ (f : r.Fill) (y : f.install.Secrets), f.Fits = ⊥ ∧ y.judge = held ∧ (∀ j, ∀ x ∈ g j, (y.coServices.own j).2 = x) ∧ ∀ j, ∀ x ∈ v j, (y.coServices.own j).1 = x := by
  obtain ⟨w, a, b⟩ := lay (r := r) (ι := Σ i, {x // x ∈ v i}) (·.1) (·.2.1) (given_same v one)
  choose m fine using fun j => (Proved.masterMatricesExist (r.tie (z.committing j))).1 (w _)
  obtain ⟨f, y, ⟨p, t, own, guard⟩, -⟩ := build_on ⊥ w a m (fun e => (congrArg (fun e' => (r.E e').Matches (w (z.batchProverOf e')) (arrayOf (m (z.referenceOf e)))) (alone (r.tying.1 (z.referenceOf e)))).mp (fine _))
    (fun _ _ _ _ => False.elim) g single held
  exact ⟨f, y, p, t, guard, fun j x k => (own j).trans (b ⟨j, x, k⟩)⟩
end

variable (L : r.Level)
include L
theorem build (F) (w : ∀ i, (r.V i).iop.Weights) (same : ∀ i j, z.commitmentOf i false = z.commitmentOf j false → arrayOf (w i).1 = arrayOf (w j).1)
    (level : ∀ e e', z.referenceOf e = z.referenceOf e' → arrayOf (w (z.batchProverOf e)).1 = arrayOf (w (z.batchProverOf e')).1)
    (fits : ∀ j s p l, F j s p l → (z.batchProver j).isRestricted p.1 → Hush (r.V j) (arrayOf (w j).1)) (g : ∀ j, Option (r.V j).iop.Safeguard) (single : Set.InjOn (z.commitmentOf · true) {j | (g j).isSome})
    (held : ∀ j, (r.J j).iop.Secrets) : ∃ (f : r.Fill) (y : f.install.Secrets), f.Fits = F ∧ y.judge = held ∧ (∀ j, (y.coServices.own j).1 = w j) ∧ ∀ j, ∀ x ∈ g j, (y.coServices.own j).2 = x := by
  choose m fine using fun j => (Proved.masterMatricesExist (r.tie (z.committing j))).1 (w _)
  refine (build_on F w same m (fun e => ?_) fits g single held).imp fun _ => .imp fun _ => And.left
  have k := (r.tying.1 (z.referenceOf e)).symm
  have fine := fine (z.referenceOf e)
  unfold SameWeightsVerifierDescription.Matches at fine ⊢
  rw [show (r.E e).pairs = (r.E (z.committing (z.referenceOf e))).pairs from (L.level _ _ k).2, level _ _ k]; exact fine

theorem arrays : ∃ a : Bytes → List ℕ → Scalar, ∀ i, let a := a (writtenForm ((r.V i).contents 0) false)
    (∃ w : (r.V i).iop.Weights, arrayOf w.1 = a) ∧ ∀ c : Fin ((r.V i).last + 1), (z.batchProver i).isRestricted c → Hush (r.V i) a := by
  obtain ⟨f, -⟩ := some_fill (r := r) ⊤
  have faithful i : (r.V i).Faithful := (f.site i).faithful
  have hush i := some_secrets (f.site i) ⟨(Existence.partial_exist (r.V i).full_outputsAgree (r.V i).full_verdictsAgree (.inl (L.unfixed i)) (f.site i).proverDescription.accepted).1.choose.1⟩
  suffices ∀ s, ∃ a, ∀ i, writtenForm ((r.V i).contents 0) false = s → (∃ w : (r.V i).iop.Weights, arrayOf w.1 = a) ∧ ∀ c : Fin ((r.V i).last + 1), (z.batchProver i).isRestricted c → Hush (r.V i) a by
    choose a k using this; exact ⟨a, fun i => k _ i rfl⟩
  intro s
  by_cases part : ∃ i, writtenForm ((r.V i).contents 0) false = s ∧ ∃ c : Fin ((r.V i).last + 1), (z.batchProver i).isRestricted c
  · obtain ⟨i, rfl, c, part⟩ := part
    obtain ⟨x, q⟩ := hush i
    exact ⟨_, fun j e => have k := spread e.symm (L.unfixed j) x.1; ⟨k.1, fun c' part' => k.2 (q c part) ⟨_, (hush j).choose_spec c' part'⟩⟩⟩
  by_cases named : ∃ i, writtenForm ((r.V i).contents 0) false = s
  · obtain ⟨i, rfl⟩ := named
    exact ⟨_, fun j e => ⟨(spread e.symm (L.unfixed j) (hush i).choose.1).1, fun c p => absurd ⟨j, e, c, p⟩ part⟩⟩
  exact ⟨0, fun i e => absurd ⟨i, e⟩ named⟩

theorem quiet_with (g : ∀ j, Option (r.V j).iop.Safeguard) (single : Set.InjOn (z.commitmentOf · true) {j | (g j).isSome}) (held : ∀ j, (r.J j).iop.Secrets) :
    ∃ (f : r.Fill) (y : f.install.Secrets), (f.Fits = ⊤ ∧ y.coServices.Quiet) ∧ y.judge = held ∧ ∀ j, ∀ x ∈ g j, (y.coServices.own j).2 = x := by
  obtain ⟨a, k⟩ := arrays L
  choose w e using fun i => (k i).1
  obtain ⟨f, y, u, v, own, guard⟩ := build L ⊤ w (fun i j s => by rw [e, e, r.sharing.written i j s]) (fun i j s => by rw [e, e, (L.level i j s).1]) (fun j _ p _ _ part => e j ▸ (k j).2 _ part) g single held
  refine ⟨f, y, ⟨u, (quiet_each _).2 fun i set part _ _ _ _ _ named => ?_⟩, v, guard⟩
  obtain ⟨_, _, _, _, _, named', q⟩ := (hushed_iff ..).1 ((k i).2 set part)
  cases named.symm.trans named'
  rw [own, e]; exact q

omit L in
theorem quiet_secrets {f : r.Fill} (y : f.install.Secrets) : ∃ (f : r.Fill) (y : f.install.Secrets), y.coServices.Quiet := by
  by_cases yes : z.uniform
  · exact let ⟨f, y, k, _⟩ := quiet_with (r.level yes) (fun _ => none) nofun y.judge; ⟨f, y, k.2⟩
  exact ⟨f, y, fun i c part => absurd part (z.unrestricted yes i c)⟩

omit L in
theorem quiet {f : r.Fill} (y : f.install.Secrets) : f.install.publicPart.HasQuietSecrets := let ⟨g, y, q⟩ := quiet_secrets y; ⟨_, y, g.public_eq f, q⟩

theorem any_secrets (g : ∀ j, Option (r.V j).iop.Safeguard) (single : Set.InjOn (z.commitmentOf · true) {j | (g j).isSome}) (held : ∀ j, (r.J j).iop.Secrets)
    (group : Fin z.batchProvers → ℕ) (v : ∀ j, Option (r.V j).iop.Weights) (same : ∀ i j, z.commitmentOf i false = z.commitmentOf j false → group i = group j)
    (level : ∀ e e', z.referenceOf e = z.referenceOf e' → group (z.batchProverOf e) = group (z.batchProverOf e')) (one : Set.InjOn group {j | (v j).isSome}) :
    ∃ (f : r.Fill) (y : f.install.Secrets), f.Fits = ⊥ ∧ y.judge = held ∧ (∀ j, ∀ x ∈ g j, (y.coServices.own j).2 = x) ∧ ∀ j, ∀ x ∈ v j, (y.coServices.own j).1 = x := by
  obtain ⟨a, k⟩ := arrays L
  obtain ⟨f₀, -⟩ := some_fill (r := r) ⊤
  have faithful i : (r.V i).Faithful := (f₀.site i).faithful
  let kind i := (group i, writtenForm ((r.V i).contents 0) false)
  have each s : ∃ b, ∀ j, kind j = s → (∃ w : (r.V j).iop.Weights, arrayOf w.1 = b) ∧ ∀ x ∈ v j, arrayOf x.1 = b := by
    by_cases some : ∃ i, kind i = s ∧ ∃ x, x ∈ v i
    · obtain ⟨i, rfl, x, m⟩ := some
      refine ⟨_, fun j e => ⟨(spread (congrArg Prod.snd e).symm (L.unfixed j) x).1, fun y m' => ?_⟩⟩
      obtain rfl := one (Option.isSome_of_mem m') (Option.isSome_of_mem m) (congrArg Prod.fst e)
      rw [Option.mem_unique m m']
    · exact ⟨a s.2, fun j e => ⟨e ▸ (k j).1, fun x m => absurd ⟨j, e, x, m⟩ some⟩⟩
  choose b all using each
  choose w e using fun j => (all _ j rfl).1
  obtain ⟨f, y, u, t, own, guard⟩ := build L ⊥ w (fun i j s => by rw [e, e, show kind i = kind j from Prod.ext (same i j s) (r.sharing.written i j s)])
    (fun i j s => by rw [e, e, show kind _ = kind _ from Prod.ext (level i j s) (L.level i j s).1]) (fun _ _ _ _ => False.elim) g single held
  exact ⟨f, y, u, t, guard, fun j x m => (own j).trans ((r.V j).weightsEquiv.injective (Subtype.ext ((e j).trans ((all _ j rfl).2 x m).symm)))⟩

omit L
set_option maxHeartbeats 1000000 in
/-- The provers of the installation are specified. -/
theorem member (f : r.Fill) (y : f.install.Secrets) (Fits) (same : ∀ i, Fits (.inl i) ≍ f.Fits i) :
    ∃ x : z.translated.Secrets, ((∀ i, x.own i ≍ y.own i) ∧ ∀ j, x.reference j ≍ (secretsOf f.more y ()).reference j) ∧ (flashProveSystemTranslator.provers z {x} Fits).Nonempty := by
  obtain ⟨H, -, p, a, b, u, e, c, d⟩ := move_provers f.server_eq.symm f.equality_eq.symm (proversOf f.more y 0)
  obtain ⟨x, o, o', -⟩ := move_one f.server_eq.symm f.equality_eq.symm (secretsOf f.more y ())
  refine ⟨x, ⟨o, o'⟩, H, r.V, r.J, r.tie, f.tables, f.alone, y.coServices.scoresToTry, f.own, f.place, y.masters.masterArrays, y.masters.tieArrays, fun e => ⟨(r.reads e).picked, rfl, rfl⟩,
    r.chose, fun j => ⟨(r.is j).judge, rfl⟩, ⟨x, rfl⟩, ?_, a, b.trans (heq_of_eq (congrArg (fun c => inOrder fun _ => drawShared c) (cells_eq f))), fun i => ⟨p _, u _⟩, fun j => ⟨p _, u _⟩, e, c, d⟩
  rintro _ rfl
  exact ⟨y.coServices.own, f.Fits, y.judge, fun j => ⟨y.masters.master j, trivial⟩, fun i => ⟨o _, same i, y.coServices.areWitnesses 0 i⟩, y.coServices.tied 0,
    fun j => ⟨o _, y.witnesses 0 j⟩, o', y.masters.tied⟩

end Proofs.Extra.Deploy
