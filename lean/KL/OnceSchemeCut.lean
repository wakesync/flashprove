-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceSchemeCut.lean: commit proofs, links and requests under commit keys, beside the checks that hold the indexes and beside the joined files. After KL/KeyedCut. -/
import KL.OnceScheme
noncomputable section
namespace KL.Keyed.Once.Proof
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted
open Keyed.Proof Keyed.Proof.Sound
open scoped ENNReal Classical
section
variable {M W S A B X : Type} {first : DeterministicOracleAlgorithm X} {provider : X → Provider M W S A B}
theorem starts (each : ∀ x, Starts (provider x)) : Starts (.behind first provider) := fun w s h => by
  have k := congrArg (PMF.map fun y => (y.1, y.2.1, (⟨first.evaluate h, y.2.2⟩ : Σ x, ((provider x).service w s).State))) (each (first.evaluate h) w s h)
  simp only [Provider.behind, LinkingService.behind, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.map_comp] at k ⊢
  simp only [PMF.map_bind, PMF.pure_map]; exact k
end
section
variable {N Secret Tag : Type} [DecidableEq N] {p : Committed N Secret} {h : Hash} {pieces : List Bytes} {c : Commitment} {K : Option (Paths.Once N)}
theorem under_iff {sealed : Sealed} {proof} : Check.at h (checkUnder p pieces K sealed proof) = some () ↔
    (sealed.2.head? = some 0 ∧ sealed.2.length = headLength p) ∧ ∃ r, Check.at h (Paths.Once.lone K p pieces sealed.1 (sealed.2 ++ proof)) = some r := by
  simp only [checkUnder, Check.at_bind, Check.at_guard, Check.at_pure]
  split <;> simp [*, Option.bind_eq_some_iff]
theorem loneFile {sealed : Sealed} {π} (yes : Check.at h (checkUnder p pieces K sealed π) = some ()) : Check.at h (Paths.Once.perhaps K p pieces sealed.1 (some (sealed.2 ++ π))) = some () := by
  obtain ⟨-, _, a⟩ := under_iff.1 yes
  simp only [Paths.Once.perhaps, Option.elim_some, Check.at_bind, a, Option.bind_some, Check.at_pure]
theorem under_none {sealed π} : Check.at h (checkUnder p pieces none sealed π) = some () ↔ Check.at h (checkOnce p pieces 0 sealed π) = some () := by
  simp only [under_iff, once_iff, Paths.Once.lone, Check.at_bind, Check.at_liftM, Option.bind_some, Option.elim_none]
/-- With its own digest kept, a file is read alike under all first bytes. -/
theorem check_own (D s w n) : Check.at h ((Direct.part D p).check s c w n (some (((Direct.part D p).keep c w).evaluate h))) = Check.at h (p.check s c w n (some ((p.keep c w).evaluate h))) := by
  simp only [Committed.check, Check.at_bind, Reading.at_whole, Reading.at_bind, reduceCtorEq, if_false, Reading.at_liftM, Option.bind_some, Reading.at_guard, if_true]; rfl
variable {D : Option (Direct N)} {made : Paths.Indexed Tag} (honest : Paths.Once.Honest p h ((drawString pieces).evaluate h) K D made.word made.tree)
include honest
theorem under_of_direct {sealed π} (yes : Check.at h (checkOnce (Direct.part D p) pieces 0 sealed π) = some ()) : Check.at h (checkUnder p pieces K sealed ((pasted p pieces (K, made) sealed π).evaluate h)) = some () := by
  obtain _ | K := K; · cases honest; exact under_none.2 yes
  obtain ⟨⟨zero, long⟩, q, yes⟩ := once_iff.1 yes
  obtain ⟨a, b⟩ := Paths.Once.paste_passes honest yes
  refine under_iff.2 ⟨⟨zero, long⟩, q, ?_⟩
  rw [List.take_left' (show sealed.2.length = 66 + p.indexLength from long)] at b
  simp only [pasted, Option.elim_some, evaluate_bind, evaluate_pure, Paths.Once.lone, Check.at_bind, Check.at_liftM, Option.bind_some]
  generalize (K.paste ..).evaluate h = out at a b ⊢
  rw [← List.take_append_drop (66 + p.indexLength) out, b] at a; exact a
theorem linked_of_direct (link) : checkOnce ((Direct.part D p).via (Direct.links D link)) pieces 1 = checkLinked p pieces link K := by
  obtain _ | K := K; · cases honest; rfl
  obtain ⟨d, ⟨⟩, ⟨a, b⟩, -⟩ := honest
  simp only [checkLinked, Direct.part, Direct.links, Option.elim_some, a, b]; rfl
omit honest
theorem resolved {link} {head proof : Bytes} {later : Option (Bytes × Bytes)} (once : Check.at h (checkUnder p pieces K (c, head) proof) = some ())
    (linked : ∀ l ∈ later, Check.at h (checkLinked p pieces link K (c, l.1) l.2) = some ()) : let s := (drawString pieces).evaluate h; let now := later.elim head (·.1)
    ∃ r, Check.at h (Paths.Once.resolve p link K s c (head ++ proof) (later.map fun l => l.1 ++ l.2)) = some r ∧
      ∀ names, Check.at h (p.check s c r.1 names r.2) = Check.at h (p.check s c now names (some ((p.keep c now).evaluate h))) := by
  obtain _ | K := K; · exact Keyed.Proof.resolved (under_none.1 once) linked
  have mark {a : Bytes} {m} (b) (e : a.head? = some m) : (a ++ b).head? = some m := by rw [List.head?_append, e]; rfl
  have tail {a : Bytes} (long : a.length = headLength p) (b names) : Check.at h (p.check ((drawString pieces).evaluate h) c (a ++ b) names (some ((p.keep c (a ++ b)).evaluate h))) =
      Check.at h (p.check ((drawString pieces).evaluate h) c a names (some ((p.keep c a).evaluate h))) := by rw [check_split, check_split, Check.at_bind, Check.at_bind, first_tail long, keep_head long]
  obtain ⟨⟨zero, long⟩, r, yes⟩ := under_iff.1 once
  simp only [Paths.Once.lone, Check.at_bind, Check.at_liftM, Option.bind_some, Option.elim_some] at yes
  rcases later with _ | ⟨head', proof'⟩
  · exact ⟨(head ++ proof, some ((p.keep c (head ++ proof)).evaluate h)), by simp only [Paths.Once.resolve, Paths.Once.under, Check.at_bind, Check.at_guard, mark proof zero, if_true, Option.bind_some, Option.map_none, yes, Check.at_liftM, Check.at_pure], tail long proof⟩
  obtain ⟨⟨one, long'⟩, r', yes'⟩ := once_iff.1 (linked _ rfl)
  replace yes' : Check.at h ((K.linked p link).first ((drawString pieces).evaluate h) c (head' ++ proof') none) = some r' := yes'
  exact ⟨(head' ++ proof', some ((p.keep c (head' ++ proof')).evaluate h)), by simp only [Paths.Once.resolve, Paths.Once.under, Check.at_bind, Check.at_guard, mark proof zero, mark proof' one, if_true, Option.bind_some, Option.map_some, yes, yes', Check.at_liftM, Check.at_pure], tail long' proof'⟩
theorem once_of_resolve {link setup later r names found} (yes : Check.at h (Paths.Once.resolve p link K ((drawString pieces).evaluate h) c setup later) = some r)
    (more : Check.at h (p.check ((drawString pieces).evaluate h) c r.1 names r.2) = some found) :
    (let made := cut (headLength p) (c, setup); Check.at h (checkUnder p pieces K made.1 made.2) = some ()) ∧
    ∀ file ∈ later, let l := cut (headLength p) (c, file); Check.at h (checkLinked p pieces link K l.1 l.2) = some () := by
  obtain _ | K := K; · exact (Keyed.Proof.once_of_resolve yes more).imp_left under_none.2
  simp only [Paths.Once.resolve, Paths.Once.under, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at yes
  obtain ⟨_, ⟨zero, -⟩, q, a, b⟩ := yes
  refine ⟨under_iff.2 ?_, ?_⟩
  · have a' := a; rw [Paths.Once.first, first_ahead] at a'
    obtain ⟨_, u, -⟩ := Option.bind_eq_some_iff.1 (show Option.bind _ _ = _ from a'); obtain ⟨⟨x, rest⟩, e, -⟩ := Option.bind_eq_some_iff.1 u
    obtain ⟨rfl, long, -⟩ := ahead_at e
    have t : (headOf x.1 ++ rest).take (headLength p) = headOf x.1 := List.take_left' long
    refine ⟨⟨by rw [← zero]; exact List.head?_take.trans (if_neg (by unfold headLength; omega)), by rw [cut, t]; exact long⟩, q, ?_⟩
    simp only [cut, List.take_append_drop, Paths.Once.lone, Check.at_bind, Check.at_liftM, Option.bind_some, Option.elim_some, a]
  rintro file rfl
  simp only [Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at b
  obtain ⟨_, ⟨one, -⟩, _, y, -⟩ := b
  exact once_of_first (p := K.linked p link) one y
end
variable {M Mode Tag Weights Safeguard : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop} (has : modes.safeguard = some part) {h : Hash}
section
variable {X : Sealing (Indexed.paired modes place)} (D : Bool → Option (Direct modes.Name))
include has
theorem by_held {β} (m) (go : Going ((Indexed.paired modes place).at m) β) (model safeguard proof) :
    let q := (Indexed.onHeads (modes := held modes D) (Direct.part (D true) part) model safeguard proof).evaluate h; let q' := (Indexed.onHeads part model safeguard proof).evaluate h
    Check.at h (batchBy ((Indexed.paired (held modes D) place).at m) go (model.1, safeguard.1) q.1 q.2) = Check.at h (batchBy ((Indexed.paired modes place).at m) go (model.1, safeguard.1) q'.1 q'.2) := by
  simp only [batchBy, Paths.front, Indexed.onHeads, evaluate_bind, evaluate_pure, Check.at_bind, Check.at_liftM, Option.bind_some, Modes.at, has, Option.map_some, check_own]; rfl
/-- Pasting and step 7 read the heads alone. -/
theorem pasted_held (mode made model safeguard proof) : (Indexed.pasted (modes := held modes D) (X.held D) (Direct.part (D true) part) mode made model safeguard proof).evaluate h = (Indexed.pasted X part mode made model safeguard proof).evaluate h := by
  simp only [Indexed.pasted, Key.paste, Key.rewrite, evaluate_bind, evaluate_pure]
  exact congrArg₂ (fun (x : Option (Bytes × Bytes × _ × Bytes)) y => ({ proof with batch := x.elim y fun r => r.1 ++ r.2.2.2 } : Keyed.Proof)) (by_held has D ..) (by simp only [Indexed.onHeads, evaluate_bind, evaluate_pure])
theorem request_held {mode sealed scoreClass model safeguard request proof} (yes : Check.at h (Indexed.checkRequest (modes := held modes D) (X.held D) (Direct.part (D true) part) Fits mode sealed scoreClass model safeguard request proof) = some ()) :
    Check.at h (Indexed.checkRequest X part Fits mode sealed scoreClass model safeguard request proof) = some () := by
  obtain ⟨a, found, b, c⟩ := Indexed.Proof.request_iff.1 yes
  exact Indexed.Proof.request_iff.2 ⟨a, found, (at_map ..).trans ((congrArg _ (by_held has D ..).symm).trans ((at_map ..).symm.trans b)), c⟩
end
variable {Y : Outer (Indexed.paired modes place)} {model safeguard : Sealed × Bytes} {link : Option Link}
theorem links_iff {keys} {model safeguard : Sealed} {l : Link} : Check.at h (checkLinks part keys model safeguard l.1 l.2) = some () ↔
    Check.at h (checkLinked modes.model modes.randomString modes.modelLink keys.1 (model.1, l.1.1) l.2.1) = some () ∧ Check.at h (checkLinked part modes.randomString modes.safeguardLink keys.2 (safeguard.1, l.1.2) l.2.2) = some () := by
  simp only [checkLinks, Check.at_bind, Option.bind_eq_some_iff]; exact ⟨fun ⟨_, k⟩ => k, fun k => ⟨(), k⟩⟩
include has
/-- Beside commit proofs, a link and seals that pass, the full check of the batch is that on the heads in use. -/
theorem batch_eq {mode sealed keys} (packs : Y.once mode.1 sealed = keys) (once : Check.at h (checkUnder modes.model modes.randomString keys.1 model.1 model.2) = some () ∧ Check.at h (checkUnder part modes.randomString keys.2 safeguard.1 safeguard.2) = some ())
    (linked : ∀ l ∈ link, Check.at h (checkLinks part keys model.1 safeguard.1 l.1 l.2) = some ()) (taken : Check.at h (Y.inner.take mode (Y.own mode.1 sealed)) = some () ∧ Check.at h (Y.take mode.1 sealed) = some ()) (proof : Keyed.Proof) (client) :
    let q := (Indexed.onHeads part (model.1.1, link.elim model.1.2 (·.1.1)) (safeguard.1.1, link.elim safeguard.1.2 (·.1.2)) proof).evaluate h
    Check.at h (Y.batch (model.1.1, safeguard.1.1) (mode, sealed, { whole model safeguard proof with client }, linkFiles link)) = Check.at h ((Y.inner.key mode (Y.own mode.1 sealed)).batch (model.1.1, safeguard.1.1) q.1 q.2) := by
  obtain ⟨⟨w, k⟩, a, a'⟩ := resolved (later := link.map fun l => (l.1.1, l.2.1)) once.1 fun _ m => by
    obtain ⟨l, m', rfl⟩ := Option.map_eq_some_iff.1 m; exact (links_iff.1 (linked l m')).1
  obtain ⟨⟨w', k'⟩, b, b'⟩ := resolved (later := link.map fun l => (l.1.2, l.2.2)) once.2 fun _ m => by
    obtain ⟨l, m', rfl⟩ := Option.map_eq_some_iff.1 m; exact (links_iff.1 (linked l m')).2
  simp only [Option.map_map, Function.comp_def, Option.elim_map] at a a' b b'
  simp only [Outer.batch, Outer.front, taken, packs, Paths.resolve, Check.at_bind, Check.at_liftM, Option.bind_some, whole, linkFiles, has, a, b, Check.at_pure, Key.batch, at_map, batchBy, Paths.front, a', b',
    Indexed.onHeads, evaluate_bind, evaluate_pure]
theorem once_of_batch {mode sealed c} {files : ProofFiles} {links : LinkFiles} {found} (yes : Check.at h (Y.batch (c, files.safeguardCommitment) (mode, sealed, files, links)) = some found) : let keys := Y.once mode.1 sealed
    (Check.at h (Y.inner.take mode (Y.own mode.1 sealed)) = some () ∧ Check.at h (Y.take mode.1 sealed) = some ()) ∧
    ((let made := cut (headLength modes.model) (c, files.weights); Check.at h (checkUnder modes.model modes.randomString keys.1 made.1 made.2) = some ()) ∧
      ∀ file ∈ links.1, let l := cut (headLength modes.model) (c, file); Check.at h (checkLinked modes.model modes.randomString modes.modelLink keys.1 l.1 l.2) = some ()) ∧
    (let made := cut (headLength part) (files.safeguardCommitment, files.safeguardWeights); Check.at h (checkUnder part modes.randomString keys.2 made.1 made.2) = some ()) ∧
      ∀ file ∈ links.2, let l := cut (headLength part) (files.safeguardCommitment, file); Check.at h (checkLinked part modes.randomString modes.safeguardLink keys.2 l.1 l.2) = some () := by
  simp only [Outer.batch, Outer.front, Paths.resolve, Key.batch, at_map, batchBy, Paths.front, has, Check.at_bind, Check.at_liftM, Check.at_pure, Option.bind_some] at yes
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at yes
  obtain ⟨_, ⟨_, u, _, v, r, a, r', b, rfl⟩, _, ⟨_, ⟨_, a', _, b', -⟩, -⟩, -⟩ := yes
  exact ⟨⟨u, v⟩, once_of_resolve a a', once_of_resolve b b'⟩
end KL.Keyed.Once.Proof
