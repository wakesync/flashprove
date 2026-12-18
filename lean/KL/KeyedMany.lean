-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedMany.lean: one working copy of the weights under the safeguards of several kits as a preprocessing commit-and-prove argument with links. A key names a kit, a room, places in it and a class. -/
import KL.KeyedManyServes
import KL.KeyedManySlot
import KL.FinalKeysLinked
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace FlashProve.Compiler.Keys
open VerifiableInference Ride
open RandomizedOracleAlgorithm (each)
variable {V Report : Type} (K : Keys V Report)
abbrev Drawn : Type := (K.model.Drawn × Salts) × ∀ k, (K.guard k).Drawn × Salts
def drawAll : RandomizedOracleAlgorithm K.Drawn := (withSalts K.model.draw K.trees K.leaves 32).bind fun a => (each fun k => withSalts (K.guard k).draw K.trees K.leaves 32).bind fun b => .done (a, b)
/-- What the start keeps, from the draws. -/
def remake (x : K.Secrets) (d : K.Drawn) : DeterministicOracleAlgorithm K.Kept := do
  let string ← drawString K.pieces
  let a ← K.model.release x.1 d.1
  let b ← (List.finRange K.n).mapM fun k => (K.guard k).release (x.2 k) (d.2 k)
  pure (string, (d.1, a), fun k => (d.2 k, b.getD k {}))
theorem remake_eq (x d h) : (K.remake x d).evaluate h = ((drawString K.pieces).evaluate h, (d.1, (K.model.release x.1 d.1).evaluate h), fun k => (d.2 k, ((K.guard k).release (x.2 k) (d.2 k)).evaluate h)) := by
  simp only [remake, evaluate_bind, evaluate_pure, evaluate_mapM]
  exact congrArg (_, _, ·) (funext fun k => congrArg _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by simp), List.getElem_finRange]; rfl))
theorem each_map (h : Hash) : ∀ {n} {α β : Fin n → Type} (a : ∀ i, RandomizedOracleAlgorithm (α i)) (b : ∀ i, RandomizedOracleAlgorithm (β i)) (f : ∀ i, α i → β i), (∀ i, (b i).run h = ((a i).run h).map (f i)) →
    (each b).run h = ((each a).run h).map fun v i => f i (v i)
  | 0, _, _, _, _, _, _ => (congrArg PMF.pure (funext (·.elim0))).trans (PMF.pure_map ..).symm
  | _ + 1, _, _, a, b, f, e => by
    simp only [each, Ride.run_bind, e 0, each_map h (fun i => a (Fin.succ i)) (fun i => b (Fin.succ i)) (fun i => f (Fin.succ i)) fun i => e _, RandomizedOracleAlgorithm.run, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
    exact congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg PMF.pure (funext (Fin.cases rfl fun _ => rfl))))
theorem begin_eq (x h) : (K.begin x).run h = (K.drawAll.run h).map fun d => (K.remake x d).evaluate h := by
  have one (A : Store) (z) : (A.make K.trees K.leaves z).run h = ((withSalts A.draw K.trees K.leaves 32).run h).map fun d => (d, (A.release z d).evaluate h) := by
    simp only [Store.make, Ride.run_bind, run_step, PMF.pure_bind]; rfl
  simp only [begin, drawAll, Ride.run_bind, run_step, PMF.pure_bind, one, each_map h _ _ _ fun k => one (K.guard k) (x.2 k), RandomizedOracleAlgorithm.run, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def, remake_eq]
end FlashProve.Compiler.Keys
namespace KL.Keyed.OneCopy
open KL.Klv KL.Final KL.Final.Sets FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Final.Rooms (kinds kit))
/-- The verifiers. Each kit has a safeguard of its own. -/
def kits : Kits := ⟨last, last + 1, id, id, (sets · |>.Places), (sets · |>.Weights), (sets · |>.Safeguard), (sets · |>.protocols), fun kit => ((sets kit).setup 0).safeguardPart,
  fun kit places => ((sets kit).setup places.1).WellFormed, Weights sets, Safeguards sets, (·.1), id⟩
def safeguardsExtractor (digest : Fin (last + 1) → Commitment) (log : QueryLog) : Option (Safeguards sets) :=
  if all : ∀ kit, ((sets kit).safeguardExtractor (digest kit) log).isSome then some fun kit => Option.get _ (all kit) else none
def Valid (place : Places sets) (weights : Weights sets) := ((sets place.1).setup place.2.1).ValidOutput ((weights.1 place.1).at place.2.1)
def IsVerdict (place : Places sets) (weights : Weights sets) (safeguards : Safeguards sets) := ((sets place.1).setup place.2.1).IsVerdict ((weights.1 place.1).at place.2.1) ((safeguards place.1).at place.2.1)
variable {sets} (keeper : Keeper sets)
/-- No request is asked in a first room, whose program may have no proof. -/
def Admits (place : Places sets) (requests : List ClientRequest) : Prop := ¬(keeper.staff place.1).first place.2.1 ∧ ((sets place.1).setup place.2.1).Admitted place.2.2 requests
def relation {Key : Type} (key : Key → Places sets × ℕ) : Relation Key (Weights sets) (Safeguards sets) Request Unit := Keyed.relation key (Valid sets) (IsVerdict sets) (Admits keeper)
abbrev real := keeper.band.real fun _ _ _ => True
abbrev links : (real keeper).Links := keeper.links.keys (fun _ _ _ => True) fun k => (keeper.band.C k).real
def posted (made : DeterministicOracleAlgorithm (Release ℕ)) : DeterministicOracleAlgorithm (Commitment × Bytes) := do let a ← made; pure (a.commitment, a.weightsFile)
theorem opened (kit) (w : Weights sets) (s : (sets kit).Safeguard) (d e) : let M := (sets kit).protocols; ∃ r r', ∀ h,
    (((real keeper).model.release w d).evaluate h).commitment = (M.model.commit M.randomString (w.1 kit) r).evaluate h ∧ ((((real keeper).guard kit).release s e).evaluate h).commitment = (((sets kit).setup 0).safeguardPart.commit M.randomString s r').evaluate h := by
  let B := keeper.band; let C := B.C kit; let m := (keeper.staff kit).somePlaces
  obtain ⟨c, -, secret, made⟩ := (Sets.Proof.lends keeper).hands kit (w, s) (d.1, e.1)
  let τ : Salts := fun i => if i.1 < 4 then d.2 i else e.2 (i.1 - 4, i.2)
  let c' : (C.firstAt m).Committers := (Iop.Protocol.Committers.dress (iop := C.strings.at (T := C.kinds (C.S.Both C.H)) m) (C.laidAll m) ⟨c.model, c.safeguard⟩).salted τ
  refine ⟨c'.model.randomness, (c'.safeguard _ rfl).randomness, fun h => ?_⟩
  have k : ((C.firstAt m).release c').evaluate h = ((B.model.store.release w d).evaluate h, ((B.guard kit).store.release s e).evaluate h) :=
    (Ride.release_at (P := C.firstAt m) rfl _ h).trans (congrArg₂ (fun u v : DeterministicOracleAlgorithm (Release ℕ) => (u.evaluate h, v.evaluate h))
      ((Ride.release_low (N := ℕ) (σ := τ) (σ' := d.2) _ (fun _ lt _ => if_pos lt) _).trans (made _ d.2).1) ((Ride.release_low (N := ℕ) (σ := upper τ) (σ' := e.2) _ (fun n _ _ => by simp [upper, τ]) _).trans (made _ e.2).2))
  have u := (release_commitments (h := h) (c := c')).imp_right (· _ rfl)
  rw [k] at u
  exact ⟨by rw [show w.1 kit = c.model.secret from secret.1.symm]; exact u.1, by rw [show s = (c.safeguard _ rfl).secret from secret.2.symm] at u ⊢; exact u.2⟩
/-- **The provider**: the service of KL/KeysLinkSystem ahead of picks and scores. -/
def provider : Many.Provider (kits sets) where
  service weights safeguards := (links keeper).linking (weights, safeguards)
  Randomness := (real keeper).Drawn
  sample := (real keeper).drawAll
  releaseModel weights d := posted ((real keeper).model.release weights d.1)
  releaseSafeguard safeguards d kit := posted (((real keeper).guard kit).release (safeguards kit) (d.2 kit))
  begin weights safeguards d := do let y ← (real keeper).remake (weights, safeguards) d; pure (y, y, [])
  modelCoins weights d := (opened keeper 0 weights (keeper.staff 0).tables.blank d.1 (d.2 (0 : Fin (last + 1)))).choose
  safeguardCoins safeguards d kit := (opened keeper kit keeper.blank (safeguards kit) d.1 (d.2 kit)).choose_spec.choose
variable {Key : Type} (key : Key → Places sets × ℕ)
namespace Proof
open Sets.Proof
variable [Lifetime]
theorem joins (one : OneFrame sets) : (kits sets).Joins (sets · |>.extractor) (sets · |>.safeguardExtractor) (Sets.extractor sets) (safeguardsExtractor sets) := by
  have opened d log (s : Safeguards sets) (all : ∀ kit, (sets kit).safeguardExtractor (d kit) log = .some (s kit)) : safeguardsExtractor sets d log = .some s :=
    by unfold safeguardsExtractor; rw [dif_pos fun kit => Option.isSome_of_mem (all kit)]; exact congrArg Option.some (funext fun kit => Option.get_of_mem _ (all kit))
  refine ⟨fun c log all => ?_, fun d log all => ?_, fun _ _ _ => Sets.Proof.found.2, opened⟩
  · obtain ⟨_, m⟩ := Option.ne_none_iff_exists'.1 (all 0); obtain ⟨w, m, -⟩ := Sets.Proof.lifts one m
    exact ⟨w, m, fun _ => Sets.Proof.moves one w (Sets.Proof.found.1 m)⟩
  choose g e using fun kit => Option.ne_none_iff_exists'.1 (all kit)
  exact ⟨g, opened _ _ _ e, e⟩
omit [Lifetime] in
theorem starts_of {K : Keys ℕ ℕ} (R : K.Links) (x h) : ((R.linking x).start.run h).map (fun (c, posts, state) => ((c, posts.1.2.1), fun kit => ((posts.2 kit).1, (posts.2 kit).2.1), state)) =
    (K.drawAll.run h).map fun d => ((posted (K.model.release x.1 d.1)).evaluate h, fun kit => (posted ((K.guard kit).release (x.2 kit) (d.2 kit))).evaluate h, ((do let y ← K.remake x d; pure (y, y, []) : DeterministicOracleAlgorithm (K.Kept × K.Kept × List _))).evaluate h) := by
  simp only [Keys.Links.linking, Ride.run_map, Keys.begin_eq, PMF.map_comp, posted, evaluate_bind, evaluate_pure, Keys.remake_eq]; rfl
variable (w : Weights sets) (s : Safeguards sets)
omit w s
omit [Lifetime] in
/-- The kits beside one another, for their verifiers. -/
def beside : Final.Beside := ⟨last, last + 1, fun kit => ⟨sets kit, keeper.provider kit, ⟨0, 0⟩⟩, id, id, fun _ => rfl, fun kit => ⟨congrArg (fun h : Half => (h.code, h.rows, h.tail, h.frame)) (keeper.one.half kit), rfl, rfl⟩⟩
end Proof
end KL.Keyed.OneCopy
