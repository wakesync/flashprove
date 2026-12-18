-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LinkLaid.lean: the provers of links in the layout, and the honest side after a link beside that of the link as a one-time proof. -/
import KL.Link
import Face.HidesLinks
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

section
variable {Ω Ω' V V' P : Type} {law : PMF Ω} {law' : PMF Ω'} {φ : Ω' → Ω} (e : law'.map φ = law)
include e
theorem event_push (s : Set Ω) : eventProbability law' (φ ⁻¹' s) = eventProbability law s := e ▸ (PMF.toOuterMeasure_map_apply _ _ _).symm
theorem dominated_push {kept} {view : Ω → V} {sim} (h : Dominated law kept view sim) : Dominated law' (kept ∘ φ) (view ∘ φ) sim :=
  fun seen => (event_push e _).le.trans (h seen)
theorem unguessable_push {kept} {view : Ω → V} {part : Ω → P → Option Bytes} {Opens error} (h : Unguessable law kept view part Opens error) :
    Unguessable law' (kept ∘ φ) (view ∘ φ) (part ∘ φ) (Opens ∘ φ) error :=
  ⟨fun a b => (event_push e _).le.trans (h.1 a b), fun a b c => (event_push e _).le.trans (h.2 a b c), fun a b => (event_push e _).le.trans (h.3 a b)⟩
theorem mean_push (f : Ω → ℝ≥0∞) : ∑' ω, law' ω * f (φ ω) = ∑' ω, law ω * f ω := by
  rw [← e]
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun ω => ?_
  rw [tsum_eq_single (φ ω) fun other ne => by rw [if_neg ne, zero_mul], if_pos rfl]
theorem support_push {ω} (h : ω ∈ law'.support) : φ ω ∈ law.support := e ▸ (PMF.mem_support_map_iff _ _ _).2 ⟨_, h, rfl⟩
theorem freshIn_push {value : Ω → V} {n replace replace'} (h : FreshIn law value n replace) (f : V → V') (comm : ∀ salt v, f (replace salt v) = replace' salt (f v)) :
    FreshIn law' (fun ω => f (value (φ ω))) n replace' := by
  unfold FreshIn at *
  rw [show (fun ω => f (value (φ ω))) = f ∘ value ∘ φ from rfl, ← PMF.map_comp, ← PMF.map_comp, e, h, PMF.map_bind, ← e, PMF.bind_map]
  congr 1; funext ω
  simp only [comp]
  rw [PMF.map_comp]; congr 1; funext salt; exact comm salt _
end

/-- The salts of anchor and seal from the first table, all others from the second. -/
def mergeSalts (a b : Salts) : Salts | (0, rest) => a (0, rest) | (n + 1, rest) => b (n + 1, rest)
theorem merge_update (a b : Salts) (i x y) : mergeSalts (update a i x) (update b i y) = update (mergeSalts a b) i (if i.1 = 0 then x else y) := by
  funext ⟨n, rest⟩
  by_cases e : (n, rest) = i
  · subst e; cases n <;> simp [mergeSalts]
  · rw [update_of_ne e]; cases n <;> exact update_of_ne e _ _
theorem merge_right (a b : Salts) {i} (h : i.1 ≠ 0) (y) : mergeSalts a (update b i y) = update (mergeSalts a b) i y := by
  have := merge_update a b i (a i) y
  rwa [update_eq_self, if_neg h] at this
theorem merge_table {length} : ∀ l, ((tableOver length l).bind fun a => (tableOver length l).map (mergeSalts a)) = tableOver length l
  | [] => by
    rw [tableOver, PMF.pure_bind, PMF.pure_map]
    exact congrArg _ (funext fun ⟨n, _⟩ => by cases n <;> rfl)
  | i :: l => by
    rw [tableOver]
    conv_rhs => rw [← merge_table l]
    simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, merge_update]
    refine congrArg _ (funext fun a => (PMF.bind_comm _ _ _).trans (congrArg _ (funext fun b => ?_)))
    by_cases e : i.1 = 0
    · simp only [e, if_true, PMF.bind_const]
    · simp only [e, if_false, PMF.bind_const]
theorem renew_uniform {p slots size : ℕ} [Big p] : ((PMF.uniformOfFintype (Tape p slots size)).bind fun a => (PMF.uniformOfFintype _).map (renew a)) = PMF.uniformOfFintype _ := by
  let g : Tape p slots size × Tape p slots size ≃ Tape p slots size × Tape p slots size :=
    ⟨fun x => (renew x.1 x.2, renew x.2 x.1), fun x => (renew x.1 x.2, renew x.2 x.1), fun x => by ext s <;> simp only [renew] <;> split <;> rfl, fun x => by ext s <;> simp only [renew] <;> split <;> rfl⟩
  refine .trans ?_ (uniform_fst g)
  rw [show PMF.uniformOfFintype (Tape p slots size × Tape p slots size) = (PMF.uniformOfFintype _).bind fun a => (PMF.uniformOfFintype _).map (a, ·) from ?_, PMF.map_bind]
  · simp only [PMF.map_comp]; rfl
  · ext ⟨a, b⟩
    simp only [PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply, Prod.mk.injEq, Fintype.card_prod, Nat.cast_mul]
    rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))]
    generalize (Fintype.card (Tape p slots size) : ℝ≥0∞)⁻¹ = c
    rw [tsum_eq_single a fun x ne => by simp [ne.symm], tsum_eq_single b fun x ne => by simp [ne.symm]]
    simp

def markHeld {N : Type} (held : Held N) : Held N := { held with attempts := fun second => ([1, second.toUInt8], (held.attempts second).2) }
def markOffline {N : Type} (one : Offline N) : Offline N := { one with options := [1, 0] }

namespace System
variable {p : ℕ} [Big p] (S : System p) (H : Plans) (W : Witness S) (L : Links) (first : S.Mode) (trees : ℕ)
/-- The compiled honest side, with tables of salts for so many trees. -/
abbrev laid := (S.laws H W unit id first false).honest.laidOut (S.layouts H unit id) (S.uniform H W unit id first) trees (2 ^ 35)
abbrev laidTypes : ServiceTypes := { S.honestTypes H unit id with Randomness := S.Drawn H × Salts }
def laterIn (layout : Iop.SchemeLayout ℕ) : LinkStrategies (T := S.laidTypes H) (fun mode => ((S.family.at (T := S.honestTypes H unit id) mode).dress (S.layouts H unit id mode)).salted)
    S.Weights fun _ => S.Drawn H × Salts where
  links mode := (S.family.at (T := S.honestTypes H unit id) mode).links (S.layouts H unit id mode)
  Fresh := S.Drawn H × Salts
  draw := withSalts (CodeToy.uniform (S.Drawn H)) trees (2 ^ 35) 32
  provers _ w r _ fresh := let link := (S.linkProver H W L w r.1 fresh.1).laidOut (S.scheme.dress S.schemeLayout).copy.2 layout fresh.2; (link, link)
  strategy mode w r fresh := (S.laid H W first trees).strategy mode w (renew r.1 fresh.1, r.2)
abbrev later' := S.laterIn H W L first trees S.atLink.schemeLayout
abbrev asOnce := S.atLink.laid (S.after H L) (W.atLink S) first trees
def both (r : (S.Drawn H × Salts) × S.Drawn H × Salts) : S.Drawn H × Salts := (renew r.1.1 r.2.1, mergeSalts r.1.2 r.2.2)
variable (number : ℕ)
abbrev linkedSide := (S.laid H W first trees).atLink (S.later' H W L first trees) number

theorem both_law : (lawOf (S.linkedSide H W L first trees number).sample).map (S.both H) = lawOf (S.asOnce H W L first trees).sample := by
  change (lawOf (do pure (← withSalts (CodeToy.uniform (S.Drawn H)) trees (2 ^ 35) 32, ← withSalts (CodeToy.uniform (S.Drawn H)) trees (2 ^ 35) 32))).map _ =
    lawOf (withSalts (CodeToy.uniform (S.Drawn H)) trees (2 ^ 35) 32)
  simp only [drawn_bind, drawn_pure, drawn_withSalts, show lawOf (CodeToy.uniform (S.Drawn H)) = _ from CodeToy.map_uniform _]
  conv_rhs => rw [← renew_uniform, saltLaw, ← merge_table, ← saltLaw]
  simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind, both]
  exact congrArg _ (funext fun a => PMF.bind_comm _ _ _)

/-- What the committer holds, before salts. -/
def bareHeld (w : S.Weights) (coins : SetupCoins) (t : S.Drawn H) (attempts : Attempts ℕ (Bytes × (ℕ → Bytes))) : Held ℕ :=
  let word tree slot : ℕ × TreeShape × Compiler.Leaves := (given, Iop.Size.tree ⟨(S.codeAt (slot != 0)).n, 16 * S.rows⟩ (.salted tree false, false), fun place => ([], column S.rows (S.wordOf (S.tailOf H t slot) w.1 (slot != 0)) place))
  ⟨word 1 0, (dom, (S.scheme.dress S.schemeLayout).sealShape, (S.scheme.dress S.schemeLayout).sealLeaf [] w (S.tailOf H t 0) (digestBytes coins.root) (digestBytes coins.point)),
    fun _ => word 2 1, 1, attempts⟩
abbrev linkAttempts (w : S.Weights) (coins : SetupCoins) (t : S.Drawn H) : Attempts ℕ (Bytes × (ℕ → Bytes)) := fun second => ([0, second.toUInt8], .answer [dom] [0] false
  ((S.atLink.attemptOnce (S.after H L) (W.atLink S) false w t second (digestBytes coins.point)).dress (S.atLink.layoutOf false (S.link second).moves) 0 0 0 true))
variable (mode : S.Mode) (w : S.Weights) (string : List Bytes) (coins : ℕ → SetupCoins)
theorem held_once (r) : (S.asOnce H W L first trees).held mode w string coins r = [(S.bareHeld H w (coins 0) r.1 (S.linkAttempts H W L w (coins 0) r.1)).salted r.2] := rfl
theorem held_linked (r) : (S.linkedSide H W L first trees number).held mode w string coins r =
    [markHeld ((S.bareHeld H w (coins 0) (S.both H r).1 (S.linkAttempts H W L w (coins 0) (S.both H r).1)).salted (S.both H r).2)] := by
  refine congrArg (fun x => [x]) (congrArg (Held.mk _ _ _ _) (funext fun second => ?_))
  cases second <;> rfl
end System
end KL
