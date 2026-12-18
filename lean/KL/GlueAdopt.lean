-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GlueAdopt.lean: where there is one branch, tables that meet the debts at one pair of secrets act there as tables that meet them everywhere. -/
import KL.GlueSpun
import KL.GlueTroupe
import KL.GlueIndex
import KL.RoomsInBatchCore
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {p : ℕ} [Big p]
namespace Spun
variable {S : Spun p} {H : PairPlans} (W W₀ : S.Witnesses) (x : S.Secrets)
/-- One rule at x, another elsewhere. -/
def Witnesses.adopt : S.Witnesses := let V y := if y = x then W else W₀
  { model := W.model.orElse W₀.model x.1, safe s := (W.safe s).orElse (W₀.safe s) (W.load s x).2, index s y := (V y).index s y, carries s y := (V y).carries s y, blank := x.2
    batch s m y := (V y).batch s m y, admits _ _ := False, verdict m y := (V y).verdict m y }
theorem adopt_load (s y) : (W.adopt W₀ x).load s y = (if y = x then W else W₀).load s y := rfl
variable {W W₀ x} (one : S.model.batch.rules.length = 1) (own : S.MeetsAt H (fun _ _ => False) W x) (total : S.Meets H W₀)
include one own total
theorem adopt_branch (y : S.Secrets) : (W.adopt W₀ x).model.branch y.1 = (if y = x then W else W₀).model.branch y.1 := by
  have a := (Witness.orElse_total (R := S.model) nofun own.1.1 total.1 y.1).1.trans_eq one
  refine (Nat.lt_one_iff.1 a).trans (Nat.lt_one_iff.1 ?_).symm
  split; exacts [‹y = x› ▸ own.1.1.1.trans_eq one, (total.1 _).1.trans_eq one]
theorem adopt_meets : S.Meets H (W.adopt W₀ x) := by
  refine ⟨Witness.orElse_total nofun own.1.1 total.1, fun s => Witness.orElse_total nofun (own.1.2 s) (total.2.1 s), fun s y m l k => ?_⟩
  refine (congrFun₂ (Guarded.same H (S := S.at s) (W := (if y = x then W else W₀).at s y) (W' := (W.adopt W₀ x).at s y) (x := (W.adopt W₀ x).load s y) (adopt_branch one own total y) rfl rfl).1 m l).mpr ?_
  rw [adopt_load]; split
  · subst y; exact own.2 s m l k
  · exact total.2.2 s y m l (.inr (k.resolve_left id))
end Spun
theorem atOne {T : ServiceTypes} {G V X R : Type} {Tape} {P : T.Mode → Protocol T.Weights G V} (h : Honest P X Tape R) (l : LinkStrategies P X Tape) (x : X) :
    let h' : Honest P X Tape R := { h with committers m _ := h.committers m x, strategy m _ := h.strategy m x, blank := x }; let l' : LinkStrategies P X Tape := { l with provers m _ := l.provers m x, strategy m _ := l.strategy m x }
    h.linkingService l x = h'.linkingService l' x ∧ (h.commitOnce x = h'.commitOnce x ∧ ∀ {Pf} pick (wrap : _ → _ → Pf) r, h.proveAlone pick wrap (x, r) = h'.proveAlone pick wrap (x, r) ∧ h.proveInBatch pick wrap (x, r) = h'.proveInBatch pick wrap (x, r)) ∧
    (∀ n, h.commitAhead l n x = h'.commitAhead l' n x) ∧ ∀ m r, h.proveOnCopy l m (x, r) = h'.proveOnCopy l' m (x, r) :=
  ⟨rfl, ⟨rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩, fun _ => rfl, fun _ _ => by funext c q s; unfold Honest.proveOnCopy; dsimp only; congr 1; funext; split <;> rfl⟩
namespace Troupe
variable {I : Type} {C : Troupe p I} {W W' : Spun.Witnesses C.S} {t v} {x : C.Secrets}
theorem met_eq (load : ∀ s, W'.load s x = W.load s x) (branch : W'.model.branch x.1 = W.model.branch x.1) (t) : (C.taking W' t v).Met x = (C.taking W t v).Met x := by
  funext m l; refine forall_congr fun s => ?_
  rw [load]; exact congrFun₂ (Guarded.same _ (W := ((C.taking W t v).crew s x).wit m.1) (W' := ((C.taking W' t v).crew s x).wit m.1) (x := W.load s x) branch rfl rfl).1 m.2 l
theorem fits_eq (load : ∀ s, W'.load s x = W.load s x) (branch : W'.model.branch x.1 = W.model.branch x.1) (t') : (C.taking W' t' v).Fits x = (C.taking W t v).Fits x :=
  funext₂ fun m l => congrArg Exists (funext fun ω => congrFun₂ (met_eq load branch fun s _ _ _ => ω s) m l)
variable (C x) (L : PairLinks) (first : C.Mode) (trees : ℕ)
abbrev Acts : Type 1 := (∀ m, C.S.Both C.H × Salts → (C.firstAt m).Committers) × (∀ m, C.S.Both C.H × Salts → C.S.Reel C.H × Salts → Texts → (C.firstAt m).Prover) × (C.S.Both C.H → C.S.Both C.H → Iop.LinkProver ℕ × Iop.LinkProver ℕ)
/-- What the honest side does at x. -/
def acts : C.Acts := let h := C.dressed first x (fun _ => True) trees; ((h.committers · x), (h.strategy · x), Spun.linkers C.S C.H C.W L x)
/-- The honest side with given acts. -/
def acting (z : C.Acts) : Honest (T := C.dressedTypes) C.firstAt C.Secrets (fun _ => C.S.Reel C.H × Salts) ℕ := { C.dressed first x (fun _ => True) trees with committers m _ := z.1 m, strategy m _ := z.2.1 m }
def actingLater (z : C.Acts) : LinkStrategies (T := C.dressedTypes) C.firstAt C.Secrets fun _ => C.S.Reel C.H × Salts :=
  { C.later L first x (fun _ => True) trees with
    provers _ _ r _ fresh := let l := z.2.2 r.1 fresh.1
      (l.1.laidOut (C.S.model.scheme.dress C.S.model.schemeLayout).copy.2 C.S.model.schemeLayout fresh.2, l.2.laidOut (C.S.indexScheme.dress C.S.guardLayout).copy.2 C.S.guardLayout (upper fresh.2))
    strategy m _ r fresh := z.2.1 m (C.S.renewBoth C.H r.1 fresh.1, r.2) }
theorem acts_adopt (W W₀ t v) : (C.taking (W.adopt W₀ x) t v).best.acts x L first trees = (C.taking W t v).best.acts x L first trees := by
  let W' := W.adopt W₀ x; let D := (C.taking W t v).best; let D' := (C.taking W' t v).best
  have load s : W'.load s x = W.load s x := by rw [Spun.adopt_load, if_pos rfl]
  have index : (W'.index · x) = (W.index · x) := (congrArg (fun V : Spun.Witnesses C.S => (V.index · x)) (show (if x = x then W else W₀) = W from if_pos rfl) :)
  have branch : W'.model.branch x.1 = W.model.branch x.1 := if_pos rfl
  have once : W'.model.once x.1 = W.model.once x.1 := if_pos rfl
  have branch' s : (W'.safe s).branch (W.load s x).2 = (W.safe s).branch (W.load s x).2 := if_pos rfl
  have once' s : (W'.safe s).once (W.load s x).2 = (W.safe s).once (W.load s x).2 := if_pos rfl
  have tables s m : D'.tables s m x = D.tables s m x := funext fun q => congrArg (prefer · (t · m x q) s) (funext fun ω => forall_congr fun l => congrArg (_ → ·) (congrFun₂ (met_eq load branch fun s _ _ _ => ω s) m l))
  have same s (m : C.Mode) := (Guarded.same (C.plan m.1) (W := (D.crew s x).wit m.1) (W' := (D'.crew s x).wit m.1) (x := W.load s x) branch (funext₂ fun u _ => tables s ⟨m.1, u⟩) rfl).2 m.2
  have a : D'.workers.committers x = D.workers.committers x := by
    have a' : Spun.guardProver C.S C.H W' x = Spun.guardProver C.S C.H W x := by unfold Spun.guardProver System.attemptOnce; simp only [load, index, branch', once']
    have b' : C.S.model.attemptOnce (C.S.plansOf C.H false) W'.model false x.1 = _ := Witness.orElse_once _ W.model W₀.model _ false
    funext d; simp only [workers]; erw [a', b']; rfl
  refine Prod.ext (funext₂ fun m r => ?_) (Prod.ext (funext₂ fun m r => funext₂ fun u q => ?_) ?_)
  · let one := (D.customs first x fun _ => True).honest; let e := D.even first x fun _ => True
    have := congrArg (fun c => (Iop.Honest.laidOut { one with committers _ _ d := ⟨(c d).model, (c d).safeguard⟩ } D.laidAll ⟨e.1, e.2, e.3⟩ trees (2 ^ 35)).committers m x r) a
    exact this
  · have e {a b : (C.firstAt m).Prover} (a₁ : a.copy = b.copy) (a₂ : a.free = b.free) (a₃ : a.seat = b.seat) (a₄ : a.attempts = b.attempts) : a = b := by cases a; cases b; simp_all
    refine e rfl rfl ((D'.dressed_seat first x (fun _ => True) trees m x r u q).trans (congrArg (seatOf u.2) ?_)) ((D'.dressed_attempts first x (fun _ => True) trees m x r u q).trans (congrArg (clothed u.2 _) (funext fun s => ?_)))
    · unfold entry; erw [load]; exact congrFun₂ (same [] m).1 _ _
    · erw [load]; exact congrFun₃ ((same s m).2 false) _ _ _
  · show Spun.linkers C.S C.H W' L x = Spun.linkers C.S C.H W L x
    unfold Spun.linkers System.attemptOnce Spun.Witnesses.atLink; simp only [load]; erw [branch, once]; simp only [branch', once']
def aheadBy (z : C.Acts) (n : ℕ) : RandomizedOracleAlgorithm (Commitment × C.Secrets × (C.S.Both C.H × Salts) × List (C.S.Both C.H × Salts)) := (C.acting x first trees z).commitAhead (C.actingLater x L first trees z) n x
def onCopy (z : C.Acts) (m) (r : (C.S.Both C.H × Salts) × List (C.S.Both C.H × Salts)) := (C.acting x first trees z).proveOnCopy (C.actingLater x L first trees z) m (x, r)
theorem byActs (W t blank) : let D := C.taking W t C.verdict; let h := D.dressed first blank (fun _ => True) trees; let l := D.later L first blank (fun _ => True) trees
    h.linkingService l x = (C.acting x first trees (D.acts x L first trees)).linkingService (C.actingLater x L first trees (D.acts x L first trees)) x ∧ (h.commitOnce x = (C.acting x first trees (D.acts x L first trees)).commitOnce x ∧
      ∀ {Pf} pick (wrap : _ → _ → Pf) r, h.proveAlone pick wrap (x, r) = (C.acting x first trees (D.acts x L first trees)).proveAlone pick wrap (x, r) ∧ h.proveInBatch pick wrap (x, r) = (C.acting x first trees (D.acts x L first trees)).proveInBatch pick wrap (x, r)) ∧
    (∀ n, h.commitAhead l n x = C.aheadBy x L first trees (D.acts x L first trees) n) ∧ ∀ m r, h.proveOnCopy l m (x, r) = C.onCopy x L first trees (D.acts x L first trees) m r :=
  atOne ((C.taking W t C.verdict).dressed first blank (fun _ => True) trees) ((C.taking W t C.verdict).later L first blank (fun _ => True) trees) x
/-- Services, committers and provers at x follow from the acts. -/
theorem adopted (W W₀ t blank blank') : let D := (C.taking W t C.verdict).best; let D' := (C.taking (W.adopt W₀ x) t C.verdict).best
    let h := D.dressed first blank (fun _ => True) trees; let h' := D'.dressed first blank' (fun _ => True) trees; let l := D.later L first blank (fun _ => True) trees; let l' := D'.later L first blank' (fun _ => True) trees
    h.linkingService l x = h'.linkingService l' x ∧ (h.commitOnce x = h'.commitOnce x ∧ ∀ {Pf} pick (wrap : _ → _ → Pf) r, h.proveAlone pick wrap (x, r) = h'.proveAlone pick wrap (x, r) ∧ h.proveInBatch pick wrap (x, r) = h'.proveInBatch pick wrap (x, r)) ∧
    (∀ n, h.commitAhead l n x = h'.commitAhead l' n x) ∧ ∀ m r, h.proveOnCopy l m (x, r) = h'.proveOnCopy l' m (x, r) := by
  intro D D'
  obtain ⟨a, ⟨b, c⟩, d, e⟩ := C.byActs x L first trees W D.tables blank
  obtain ⟨a', ⟨b', c'⟩, d', e'⟩ := C.byActs x L first trees (W.adopt W₀ x) D'.tables blank'
  have k : (C.taking (W.adopt W₀ x) D'.tables C.verdict).acts x L first trees = (C.taking W D.tables C.verdict).acts x L first trees := C.acts_adopt x L first trees W W₀ t C.verdict
  rw [k] at a' b' c' d' e'
  exact ⟨a.trans a'.symm, ⟨b.trans b'.symm, fun u v r => ⟨(c u v r).1.trans (c' u v r).1.symm, (c u v r).2.trans (c' u v r).2.symm⟩⟩, fun n => (d n).trans (d' n).symm, fun m r => (e m r).trans (e' m r).symm⟩
end Troupe
end KL
