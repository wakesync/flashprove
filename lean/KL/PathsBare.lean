-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsBare.lean: the family of systems under seals, with no credit for work. -/
import KL.PathsMember
import KL.AnyBareAt
import KL.BareFamily
import KL.SetsMove
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference AnyFiles
open scoped ENNReal NNRat Classical
namespace AnyFiles
variable {N O V I : Type} [DecidableEq N]
def Side.marked (d : Side N) : Side N := { d with part := d.part.marked, link := d.link.marked }
def Top.marked (t : Top N O) : Top N O := { t with rounds := fun o x y => (t.rounds o x y).marked }
theorem side_marked (m : Member N O V) (σ b) : m.marked.side σ b = (m.side σ b).marked := by cases b <;> rfl
/-- Marks change the sums and nothing else. -/
theorem Roster.marked {M : I → Member N O V} {round total round' total' fine more Known} (R : Roster M round total fine more Known) (le : round ≤ round')
    (sound : ∀ i σ, ∃ (w : Bool → Prices) (e : _), (∀ b, ((M i).side σ b).marked.Sound round' (fine σ) (w b)) ∧ ((M i).top σ).marked.Sound round' (fine σ) e ∧
      (w false).cost + (w true).cost + most e + (M i).sampling ≤ total') : Roster (fun i => (M i).marked) round' total' fine more Known where
  labels i σ b := by
    have := R.labels i σ b
    cases b <;> exact ⟨fun l => by have := this.1 l; cases l <;> exact this, this.2⟩
  pieces := R.pieces
  slots := R.slots
  words := R.words
  samples i σ b := by rw [side_marked]; exact fun a y => (R.samples i σ b a y).trans le
  sound i σ := by simp only [side_marked]; exact sound i σ
  joins := R.joins
  early i σ k e L H good s own := R.early i σ k e L H good s (by rcases k with _ | ⟨_ | _, _ | _⟩ <;> exact own)
  sides i j σ b l L good u v e x y := by rw [side_marked, side_marked] at e ⊢; exact congrArg Side.marked (R.sides i j σ b l L good u v e x y)
  points i j σ b := by simp only [side_marked]; exact R.points i j σ b
  tops i j σ L good u v x y z a b := congrArg Top.marked (R.tops i j σ L good u v x y z a b)
  keys i k e := let K := R.keys i k e; ⟨⟨K.1.1, K.1.2.1.trans le, K.1.2.2⟩, K.2⟩
  parts := R.parts
  onceKeys i b k e := let K := R.onceKeys i b k e; ⟨⟨K.1.1, K.1.2.1.trans le, K.1.2.2⟩, fun σ => by rw [side_marked]; exact K.2.1 σ, K.2.2⟩
  onceParts i j b s := by have := R.onceParts i j b s; cases s <;> exact this
end AnyFiles
theorem uncredited {N α : Type} [DecidableEq N] {v : Iop.Verifier N α} {L : Iop.Layout} (apart : L.Distinct) {claim os es} (k : (v.dress L 0 0 0).Enforces claim os (L.credit es)) :
    (v.dress L 0 0 0).marked.Enforces claim os ((idle L).credit es) := by
  rw [marked_enforces, dress_idle]
  exact (Iop.Proof.enforcesDressed (one := idle L) apart).2 ((Iop.Proof.enforcesDressed apart).1 k)
variable {p : ℕ} [Big p]
namespace Guarded
/-- With no work credited: each toss is within round, and two one-time proofs, two links and the batch within total. -/
def Idly (S : Guarded p) (round total : ℚ≥0) : Prop := ((∀ g l b, ∀ e ∈ S.bareOnce g l b, e ≤ round) ∧ ∀ c, ∀ e ∈ (S.dues c).map (·.2), e ≤ round) ∧
  ∀ a a' b b' c, (S.bareOnce false false a).sum + (S.bareOnce false true a').sum + ((S.bareOnce true false b).sum + (S.bareOnce true true b').sum) + ((S.dues c).map (·.2)).sum ≤ total
section
variable {I : Type} {S : I → Guarded p} {m : ∀ i, (S i).Mode} {wide : I → List Token → List Token → Option (ℕ → Leaves (ZMod p))} {round total round' total' : ℚ≥0} (c : ∀ i, (S i).Vouched round total)
include c
theorem side_bare (i σ b fine) (small : (S i).Idly round' total') : let A := half S i σ b; let L := idleScheme (lay A.schemeLayout b)
    ∃ est, ((member S m wide i).side σ b).marked.Sound (up round') fine (L.credit A.errors.model false, L.credit A.errors.model true, est) := by
  intro A L
  obtain ⟨est, r, r', sound⟩ := side_sound (m := m) (wide := wide) i σ c b fine
  have rounds (l o) : ((raw A b).rounds (lay A.schemeLayout b) l [] o).marked.Regular (up round') (L.credit A.errors.model l o) 0 0 := by
    have one : (A.scheme.rounds (idleScheme A.schemeLayout) l [] o).Regular (up round') ((idleScheme A.schemeLayout).credit A.errors.model l o) 0 0 := by
      refine ⟨List.nodup_singleton _, fun found => ?_⟩
      rw [if_neg Bool.false_ne_true]
      dsimp only
      rw [A.proof_eq, A.bare_once]
      exact (verifier_costs ..).regular (work := fun _ => 0) (fun _ => Nat.zero_le _) (List.forall_mem_map.2 fun e k => up_mono (small.1.1 b l _ e (by cases b <;> exact k)))
    refine marked_regular _ ?_ le_rfl le_rfl
    rw [show ((raw A b).rounds (lay A.schemeLayout b) l [] o).withoutWork = (raw A b).rounds L l [] o from congrArg (Rounds.query _ _ _) (funext fun _ => dress_idle ..)]
    cases b <;> cases l <;> exact one
  have apart (l s) : ((lay A.schemeLayout b).proof l s).Distinct := by cases b <;> exact fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj
  rw [side_eq] at r r' sound ⊢
  refine ⟨est, ⟨r.1, r.2.1, fun _ o => ?_, r.2.2.2⟩, ⟨r'.1, r'.2.1, fun _ o => rounds true o, r'.2.2.2⟩, fun ok a z x y w => ⟨fun _ _ _ o u v n i j k => ?_, fun o u v n i j k => ?_⟩⟩
  · show (Rounds.marked (ite _ _ _)).Regular _ _ _ _
    split
    exacts [rounds false o, trivial]
  · have := (sound ok a z x y w).1 [] nofun nofun o u v n i j k
    revert this
    show (ite _ _ _ : Rounds _ _).Enforces _ _ _ → (Rounds.marked (ite _ _ _)).Enforces _ _ _
    split
    exacts [fun this found f => uncredited (apart _ _) (this found f), id]
  · exact fun found f => uncredited (apart _ _) ((sound ok a z x y w).2 o u v n i j k found f)
variable {z : I → Option Stamp} {Knows more Known} (T : ServiceTypes) (proof : T.Package → ProofFiles) (k : Alike S m wide more Known) (s : Stamps S m z Knows more Known)
include k s
theorem top_bare {fine : Prop} (i σ) (told : fine → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0) {t} (e : z i = some t) (small : (S i).Idly round' total') :
    ((stamped S m wide z Knows i).top σ).marked.Sound (up round') fine fun o => (idle ((S i).batchLayout (Iop.isSecond o))).credit ((S i).chances.online o) := by
  have sound := (top_sound c k s i σ told e).2
  have F := (s.formed i t e).1
  unfold Top.Sound Top.marked; unfold Member.top stamped at sound ⊢; simp only [e, Option.elim_some] at sound ⊢
  refine ⟨fun o x y => ?_, fun ok o x y u v w a b d f g => ?_⟩
  · split; swap; · trivial
    obtain ⟨-, v, q, a, b⟩ := F.calm t.sealed (Iop.isSecond o) _
    rw [q]; refine marked_regular _ ?_ le_rfl le_rfl
    rw [dress_idle]
    exact a.regular' (work := fun _ => 0) (fun _ => Nat.zero_le _) b (by rw [show (idle ((S i).batchLayout (Iop.isSecond o))).credit ((S i).chances.online o) = (((S i).dues (Iop.isSecond o)).map (·.2)).map up from credit_idle ..]; exact List.forall_mem_map.2 fun e k => up_mono (small.1.2 _ e k))
  · have := sound ok o x y u v w a b d f g
    revert this; split; swap; · exact id
    obtain ⟨-, v, q, -⟩ := F.calm t.sealed (Iop.isSecond o) _
    rw [q]; exact uncredited fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj
end
end Guarded
namespace Among
variable {C W S : Type} {B : BitCheck C} {variants} {e : Commitment → QueryLog → Option W} {e' : C → QueryLog → Option S} {Right counted} {δ : ℕ → ℕ → ℕ → ℝ≥0∞} (sound : VerdictsSoundAdaptiveCounting B variants e e' Right counted δ)
open ManyProofsKit
theorem party_count {P Q R : Type} (f : P → Q) : ∀ (a : AdaptiveProverEach P) n, a.CountBound counted n → (party (R := R) f a).CountBound counted n
  | .stop, _, _ => trivial
  | .query _ next, _, ⟨m, le, lt, h⟩ => ⟨m, le, lt, fun d => party_count f (next d) m (h d)⟩
  | .sample _ next, n, h => fun d => party_count f (next d) n (h d)
  | .send _ _ _ next, n, h => fun _ => party_count f (next _) n (h _)
theorem count_map {α β : Type} {a : RandomizedOracleAlgorithm α} {n} (h : a.CountBound counted n) (f : α → β) : (a.bind fun x => .done (f x)).CountBound counted n :=
  by
  induction a generalizing n with
  | done => trivial
  | query _ _ ih => obtain ⟨m, le, lt, h⟩ := h; exact ⟨m, le, lt, fun d => ih d (h d)⟩
  | sample _ _ ih => exact fun d => ih d (h d)
include sound
/-- A bit check that reads something at every slot gives the soundness of its check. -/
theorem countedReplies {A : ArgumentSystem} (told : Commitment → C) (f : A.Proof → B.ClientFiles × B.Evidence) (same : ∀ h c p o π, (A.verify c p o π).evaluate h = (B.check (c, told c) p o (f π).1).evaluate h)
    (reads : ∀ h c x y slot, ((B.read c x y).evaluate h slot).isSome) {found : Commitment → QueryLog → Option A.Weights} {claim : A.Weights → _ → _ → Prop}
    (gives : ∀ c log p o r, ∀ w ∈ e c log, ∀ s ∈ e' (told c) log, Right w s p o r → ∃ v, found c log = some v ∧ claim v p o) : SoundAdaptiveCounting A found claim variants counted δ := fun m m' n n' k St a ha ha' b hb hb' => by
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (sound m m' n n' k St (a.bind fun x => .done ((x.1, told x.1), x.2)) (queryBound_map _ _ _ ha) (count_map ha' _) (fun s => party f (b s)) (fun s => party_bound f _ _ _ (hb s)) fun s => party_count f _ _ (hb' s))
  have each c o π : ∀ l : List (List Token), (A.verifyEach c (l.map (·, o, π))).run h = PMF.pure (l.map fun p => (p, o, (B.check (c, told c) p o (f π).1).evaluate h)) := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, ArgumentSystem.verifyEach, bind, pure, ManyProofsKit.run_bind, run_step, PMF.pure_bind, ih, same, ManyProofsKit.run_done]
  have all c (P : AdaptiveProverEach A.Proof) : (A.interactEach variants c P).run h = (((party f P).interact (B.answer variants (c, told c))).run h).map (·.flatMap fun x => x.2.1.map fun y => (y.1, x.1.2.1, y.2)) ∧
      ∀ l ∈ (((party f P).interact (B.answer variants (c, told c))).run h).support, ∀ x ∈ l, ∀ slot, (x.2.2 slot).isSome := by
    induction P with
    | «stop» => exact ⟨Eq.symm ((PMF.pure_map ..).trans rfl), fun l m => by cases (PMF.mem_support_pure_iff ..).1 m; nofun⟩
    | query x n ih => exact ih _
    | sample b n ih => exact ⟨(congrArg (PMF.bind _) (funext (ih · |>.1))).trans (PMF.map_bind ..).symm, fun l m => let ⟨d, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; (ih d).2 l m⟩
    | send p o π n ih =>
      simp only [ArgumentSystem.interactEach, party, AdaptiveParty.interact, ManyProofsKit.run_bind, run_step, each, PMF.pure_bind, evaluate_answer, List.map_map, Function.comp_def, (ih _).1, PMF.bind_map, PMF.map_bind, ManyProofsKit.run_done, PMF.pure_map,
        List.flatMap_cons, List.zip_eq_zipWith, List.zipWith_map_right, List.zipWith_self]
      refine ⟨trivial, fun l m => ?_⟩
      obtain ⟨l, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m; cases (PMF.mem_support_pure_iff ..).1 m
      exact List.forall_mem_cons.2 ⟨reads h _ _ _, (ih _).2 l u⟩
  simp only [log_map, bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_done, PMF.bind_bind, PMF.pure_bind, (all _ _).1, PMF.bind_map]
  refine ep_bind_le fun x => ?_
  simp only [eventProbability, PMF.toOuterMeasure_bind_apply, Function.comp_def]
  refine ENNReal.tsum_le_tsum fun l => ?_
  by_cases u : l ∈ (((party f (b x.1.2)).interact (B.answer variants (x.1.1, told x.1.1))).run h).support; swap; · rw [(PMF.apply_eq_zero_iff ..).2 u, zero_mul, zero_mul]
  refine mul_le_mul_right (ep_pure_le ?_) _
  rintro ⟨p, o, m, no⟩
  obtain ⟨y, my, m⟩ := List.mem_flatMap.1 m; obtain ⟨⟨_, _⟩, mz, ⟨⟩⟩ := List.mem_map.1 m
  obtain ⟨r, rd⟩ := Option.isSome_iff_exists.1 ((all _ _).2 l u y my (B.slot y.1.2.2.1))
  exact ⟨_, _, _, _, _, _, _, my, mz, r, rd, fun ⟨w, i, s, j, k⟩ => no (gives _ _ _ _ _ w i s j k)⟩
/-- A bit check whose answers follow from those of another. -/
theorem countedFollows {A : BitCheck C} (f : Commitment × C → A.ClientFiles × A.Evidence → B.ClientFiles × B.Evidence) (test : Commitment × C → A.ClientFiles → Bool) (back : B.Reading → Option A.Reading)
    (same : ∀ h c π y, (∀ p o, (A.check c p o π).evaluate h = (test c π && (B.check c p o (f c (π, y)).1).evaluate h)) ∧ A.slot π = B.slot (f c (π, y)).1 ∧
      (A.read c (A.shared π) y).evaluate h = fun slot => ((B.read c (B.shared (f c (π, y)).1) (f c (π, y)).2).evaluate h slot).bind back)
    {V T : Type} {d : Commitment → QueryLog → Option V} {d' : C → QueryLog → Option T} {Right' : V → T → _ → _ → A.Reading → Prop}
    (gives : ∀ c c' log p o r, ∀ u ∈ back r, ∀ w ∈ e c log, ∀ s ∈ e' c' log, Right w s p o r → ∃ v ∈ d c log, ∃ t ∈ d' c' log, Right' v t p o u) : VerdictsSoundAdaptiveCounting A variants d d' Right' counted δ := fun m m' n n' k St a ha ha' b hb hb' => by
  let F c (x : List Token × List Token × A.ClientFiles × A.Evidence) := (x.1, x.2.1, f c x.2.2)
  let G c (x : List Token × List Token × A.ClientFiles × A.Evidence) (r : List (List Token × Bool) × (ℕ → Option B.Reading)) := (r.1.map fun y => (y.1, test c x.2.2.1 && y.2), fun slot => (r.2 slot).bind back)
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (sound m m' n n' k _ (a.bind fun x => .done (x.1, x)) (queryBound_map _ _ _ ha) (count_map ha' _) (fun s => (b s.2).map (F s.1) (G s.1)) (fun s => (hb s.2).map _ _) fun s => (hb' s.2).map _ _)
  have one c x : (A.answer variants c x).evaluate h = G c x ((B.answer variants c (F c x)).evaluate h) := by simp only [evaluate_answer, F, G, (same h c _ x.2.2.2).1, (same h c _ _).2.2, List.map_map, Function.comp_def]
  simp only [log_map, bind, pure]
  rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind, ManyProofsKit.run_bind, PMF.bind_bind]
  refine ep_bind_le fun x => ?_
  rw [ManyProofsKit.run_done, PMF.pure_bind, ep_map, ep_map]
  refine AdaptiveParty.interact_move _ _ h _ _ (one _) _ _ _ ?_
  rintro l ⟨p, o, π, y, _, _, v, m, yes, u, rd, no⟩
  obtain ⟨_, i, z⟩ := List.mem_map.1 m; obtain ⟨rfl, z⟩ := Prod.mk.inj z; obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((one ..).symm.trans z)
  obtain ⟨⟨_, _⟩, j, z⟩ := List.mem_map.1 yes; obtain ⟨rfl, z'⟩ := Prod.mk.inj z; cases (Bool.and_eq_true_iff.1 z').2
  obtain ⟨r, rd, t⟩ := Option.bind_eq_some_iff.1 rd
  exact ⟨_, _, _, _, _, _, _, List.mem_map_of_mem i, j, r, (same h _ π y).2.1 ▸ rd, fun ⟨w, i, s, j, k⟩ => no (gives _ _ _ _ _ r u t w i s j k)⟩
end Among
end KL
