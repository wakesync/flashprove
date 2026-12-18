-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Setup.Admitted
import Proofs.Witnesses.Bound

/-! The page's tables give a provider or a staff of the implementation. -/

noncomputable section
open scoped Classical
namespace Proofs.Witnesses
open Statements HashCore.F128
variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope}

/-- The page's secrets. -/
abbrev ofSrc [files.Faithful] (x : (files.rooms.setup 0).kernel.Secrets) : files.iop.Secrets :=
  (files.weightsEquiv.symm x.1, files.safeguardEquiv.symm x.2)

theorem src_ofSrc [files.Faithful] (x : (files.rooms.setup 0).kernel.Secrets) : src (ofSrc x) = x :=
  Prod.ext (files.weightsEquiv.apply_symm_apply _) (files.safeguardEquiv.apply_symm_apply _)

theorem ofSrc_src [files.Faithful] (secrets : files.iop.Secrets) : ofSrc (src secrets) = secrets :=
  Prod.ext (files.weightsEquiv.symm_apply_apply _) (files.safeguardEquiv.symm_apply_apply _)

theorem some_branch {H W} (meets : (files.rooms.setup 0).kernel.Meets H W) :
    0 < (files.contents 0).schedules.model.part.rules.length :=
  (Nat.zero_lt_of_lt (meets.1 W.model.blank).1).trans_eq (List.length_map _)

theorem requestsOf_texts (l) : requestsOf (KL.System.texts l) = l.map fun r => ⟨r.prompt.tail, r.output, 0⟩ := List.map_map

theorem once_exists [files.Faithful] {T : Tables files} {H W₀} (meets : (files.rooms.setup 0).kernel.Meets H W₀)
    (ok : ∀ secrets s g, OnceOk (files.rooms.setup 0).kernel H g s (T.matrix secrets g s)
      (T.oneTime g ((files.format g).arrays s) (T.matrix secrets g s))) (admits verdict) :
    let S := (files.rooms.setup 0).kernel
    ∃ W : S.Witnesses, (W.admits = admits ∧ W.verdict = verdict) ∧
      (∀ p secrets texts s, W.batch s (files.placeEquiv 0 p) (src secrets) texts = T.batch ⟨0, p⟩ secrets texts s) ∧
      (S.model.Total (S.plansOf H false) W.model ∧ ∀ s, (S.at s).safe.Total (S.plansOf H true) (W.safe s)) ∧ Once T W := by
  intro S
  have v := Proofs.Setup.vouched (files.rooms.setup 0)
  have rows (secrets s) : S.full (src secrets).2.1 (T.spareRows (ofSrc (src secrets)) s) = T.matrix secrets true s := by
    rw [ofSrc_src]; exact (matrix_eq T secrets s).symm
  obtain ⟨W, ⟨b, a⟩, total, once⟩ := witnesses_exist (S := S) v.passes v.blind W₀ meets (fun s x => T.spareRows (ofSrc x) s)
    (T.oneTime false ((files.format false).arrays [])) (fun s => T.oneTime true ((files.format true).arrays s))
    (fun x s => by
      obtain ⟨secrets, rfl⟩ : ∃ secrets, src secrets = x := ⟨_, src_ofSrc x⟩
      refine ⟨ok secrets s false, ?_⟩
      beta_reduce; rw [rows]; exact ok secrets s true)
    (fun s m x texts => T.batch ⟨0, (files.placeEquiv 0).symm m⟩ (ofSrc x) texts s) admits verdict
  refine ⟨W, a, fun p secrets texts s => ?_, total, fun secrets => ?_⟩
  · rw [b]; exact congrArg₂ (fun p x => T.batch ⟨0, p⟩ x texts s) ((files.placeEquiv 0).symm_apply_apply p) (ofSrc_src secrets)
  · have k := once (src secrets)
    have e s := congrArg (T.oneTime true ((files.format true).arrays s)) (rows secrets s)
    exact ⟨k.branch, k.safeBranch, fun s => (k.rows s).trans (rows secrets s), k.model, fun s => (k.safe s).trans (e s),
      k.rawModel, fun s => (k.rawSafe s).trans (e s)⟩

/-- `Fills.met`, for a kernel that is only provably the one meant. -/
theorem Fills.met_of_eq {S S' : KL.Guarded p128} (e : S' = S) {m m'} (same : m' ≍ m) {H H'} (plans : H' = H) {w rows v σ requests}
    (k : Fills S H m w rows (Related S m w) (KL.System.texts requests) v σ) {W : S'.Witnesses} {x : S'.Secrets}
    (some : 0 < S.slots) (zero : W.model.branch x.1 = 0) (few : requests.length ≤ S.slots) (lt : ∀ slot < S.slots, v slot < S.verdicts)
    (a : x.1.1 = w) (b : x.2.1 = rows) (c : W.verdict m' x (KL.System.texts requests) = v)
    (d : W.batch m' x (KL.System.texts requests) = σ) : S'.Met H' W x m' requests := by
  subst e plans a b c d; cases same; exact k.met some zero few lt

theorem provider_exists [files.Faithful] (O : files.OutputsAgree) (V : files.VerdictsAgree) (some : Nonempty files.iop.Weights)
    (plans : ProverSetup files) (one : files.last = 0) (planned : (files.rooms.setup 0).Planned (plans.description 0)) :
    ∃ provider, OfProvider plans.description plans.tables provider ∧
      (provider.endTokens = fun _ => []) ∧
      ((∀ r r', plans.alone r = plans.alone r') → ∀ r, files.placementEquiv (plans.alone r) = ⟨0, provider.somePlaces⟩) := by
  obtain ⟨old, same, -⟩ := ((KL.Final.nothingIsEmpty (files.rooms.setup 0)).2.2.2.2.2 _ planned).2.2 (some.map files.weightsEquiv) fun _ => []
  have A := accepted_of_one one planned
  have meets := old.meets; rw [same] at meets
  have ok := (areWitnesses_iff O V A (some_branch meets) plans.tables fun _ _ _ => id).1 plans.allWitnesses
  obtain ⟨W, ⟨admits, verdict⟩, batch, total, once⟩ := once_exists meets (fun x s => (ok x s).1) old.tables.admits old.tables.verdict
  have met : (files.rooms.setup 0).kernel.Meets ((plans.description 0).plans (files.rooms.setup 0).schedules.pair) W := by
    refine ⟨total.1, total.2, fun s x m l h => ?_⟩
    obtain ⟨secrets, rfl⟩ : ∃ secrets, src secrets = x := ⟨_, src_ofSrc x⟩
    obtain ⟨p, rfl⟩ := (files.placeEquiv 0).surjective m
    rw [admits] at h
    have before := meets.2.2 s (src secrets) _ l h
    have admitted : files.iop.Admitted ⟨0, p⟩ (requestsOf (KL.System.texts l)) := by
      rcases h with h | rfl
      · rw [requestsOf_texts]
        exact (files.admitted_iff_of_one one ⟨0, p⟩ _).2 ((files.admittedAt_iff 0 p _).1 ((files.src_admitted_iff 0 p l).1 ((old.admits _ _).1 h)))
      · exact admitted_nil' _
    have told : old.tables.verdict (files.placeEquiv 0 p) (src secrets) (KL.System.texts l) = shown secrets ⟨0, p⟩ (KL.System.texts l) :=
      funext fun slot => old.verdicts _ _ _ _ slot
    exact Fills.met_of_eq rfl .rfl rfl ((ok secrets s).2 ⟨0, p⟩ _ admitted) (A.sane 0).slots (once secrets).branch before.1
      (fun slot lt => (congrFun told slot).symm.trans_lt (before.2.2.2 slot lt).1) rfl ((once secrets).rows s)
      ((congrFun₃ verdict ..).trans told) (batch ..)
  obtain ⟨places, takes, fixed⟩ : ∃ m, (∀ x y, (files.rooms.setup 0).WellFormed x y → (files.rooms.setup 0).Admitted m [⟨0, x, y⟩]) ∧
      ((∀ r r', plans.alone r = plans.alone r') → ∀ r, files.placementEquiv (plans.alone r) = ⟨0, m⟩) := by
    by_cases c : ∀ r r', plans.alone r = plans.alone r'
    · rcases e : plans.alone default with ⟨i, p⟩
      obtain rfl := files.room_eq_zero i one
      obtain ⟨P, plays⟩ := O.plays 0
      refine ⟨files.placeEquiv 0 p, fun x y well => (files.src_admitted_iff 0 p _).2 ?_, fun _ r => by rw [c r default, e]; rfl⟩
      have := plans.hasRoom x y ((files.wellFormed_iff_some x y).2 ⟨0, (plays.wellFormed x y).2 well⟩)
      rw [c _ default, e] at this; exact this.1
    · exact ⟨old.somePlaces, old.takesAnyOne, (absurd · c)⟩
  exact ⟨⟨plans.description 0, planned, W, met, admits ▸ old.admits, verdict ▸ old.verdicts, _, places, takes⟩,
    ⟨one, rfl, once, batch, fun secrets p texts h s => ((ok secrets s).2 p texts h).settled⟩, rfl, fixed⟩

theorem shown_lt [files.Faithful] (staff : files.rooms.Staff) (secrets : files.iop.Secrets) {p : files.iop.BatchLayout} {l}
    (admitted : files.iop.Admitted p (requestsOf (KL.System.texts l))) :
    l.length ≤ (files.contents p.1).schedules.slots ∧
      ∀ slot < (files.contents p.1).schedules.slots, shown secrets p (KL.System.texts l) slot < (files.contents p.1).schedules.verdicts := by
  rw [requestsOf_texts] at admitted
  have h := (files.src_admitted_iff p.1 p.2 l).2 admitted.1
  have few {F : KL.Final.PublicFiles} {m l} (h : F.Admitted m l) : l.length ≤ F.schedules.slots := by
    obtain ⟨_, _, _ | _⟩ := F <;> exact h.1
  refine ⟨few h, fun slot lt => ?_⟩
  by_cases first : staff.first p.1
  · have ok := ((KL.Final.Rooms.Proof.sizes staff.accepted).2 p.1).2
    rw [first] at ok
    exact first_verdict_lt (files.rooms.setup p.1) ok ..
  obtain ⟨ω, met⟩ := KL.Final.Rooms.Proof.fitted staff (files.placementEquiv p) (src secrets) l (absurd · first) h
  exact ((met []).2.2.2 slot lt).1

theorem staff_exists [files.Faithful] (O : files.OutputsAgree) (V : files.VerdictsAgree) (some : Nonempty files.iop.Weights)
    {contents first} (planned : files.rooms.Planned contents first) {T : Tables files} {batches}
    (witnesses : T.AllWitnesses contents batches)
    (admitted : ∀ secrets p texts, batches secrets p texts → files.iop.Admitted p (requestsOf texts))
    (idle : ∀ secrets p, batches secrets ⟨0, p⟩ []) (endTokens somePlaces) :
    ∃ staff, OfStaff contents T batches staff ∧ staff.first = first ∧ staff.endTokens = endTokens ∧
      staff.somePlaces = somePlaces := by
  have A := accepted_of_rooms planned
  obtain ⟨last, each⟩ := KL.Final.Rooms.Proof.sizes planned
  have passing := (each 0).2; rw [show first 0 = false from Bool.eq_false_iff.2 last] at passing
  obtain ⟨W₀, meets⟩ := (KL.Final.Rooms.Proof.total (files.rooms.setup 0) (.inr (some.map files.weightsEquiv)) passing).2.1
  let old : files.rooms.Staff := ⟨contents, first, planned, W₀, meets, 0, endTokens, somePlaces⟩
  have ok := (areWitnesses_iff O V A (some_branch meets) T admitted).1 witnesses
  obtain ⟨W, ⟨admits, verdict⟩, batch, total, once⟩ := once_exists meets (fun x s => (ok x s).1) (fun _ _ => False)
    fun m x => old.troupe.verdict ⟨0, m⟩ x
  have met : (files.rooms.setup 0).kernel.Meets ((contents 0).plans (files.rooms.setup 0).schedules.pair) W := by
    refine ⟨total.1, total.2, fun s x m l h => ?_⟩
    obtain ⟨secrets, rfl⟩ : ∃ secrets, src secrets = x := ⟨_, src_ofSrc x⟩
    obtain ⟨p, rfl⟩ := (files.placeEquiv 0).surjective m
    rw [admits] at h; obtain rfl := h.resolve_left id
    exact Fills.met_of_eq (requests := []) rfl .rfl rfl ((ok secrets s).2 ⟨0, p⟩ [] (idle secrets p)) (A.sane 0).slots (once secrets).branch
      (Nat.zero_le _) (shown_lt old secrets (p := ⟨0, p⟩) (l := []) (admitted_nil' _)).2 rfl ((once secrets).rows s)
      (congrFun₃ verdict ..) (batch ..)
  let staff : files.rooms.Staff := ⟨contents, first, planned, W, met,
    fun s m x texts => T.batch (files.placementEquiv.symm m) (ofSrc x) texts s, endTokens, somePlaces⟩
  have fill (p secrets texts s) : staff.fill s (files.placementEquiv p) (src secrets) texts = T.batch p secrets texts s :=
    congrArg₂ (fun p x => T.batch p x texts s) (files.placementEquiv.symm_apply_apply p) (ofSrc_src secrets)
  refine ⟨staff, ⟨rfl, once, fill, fun secrets p texts h s => ((ok secrets s).2 p texts h).settled, fun secrets p l h s => ?_⟩, rfl, rfl, rfl⟩
  have small := shown_lt old secrets (admitted _ _ _ h)
  have e := KL.Final.Rooms.Proof.own staff p.1
  have k := (fills_crew staff.troupe (x := src secrets)).2 (fills_cast e.symm (m := files.placeEquiv p.1 p.2) (m' := files.placeEquiv p.1 p.2) .rfl
    (fun _ => (ok secrets s).2 p _ h) (e ▸ Proofs.Setup.passes _))
  exact Fills.met_of_eq rfl .rfl (A.fit p.1) k (A.sane p.1).slots (once secrets).branch
    small.1 small.2 rfl ((once secrets).rows s) rfl (fill ..)

theorem admitted_nil (p : files.iop.BatchLayout) : files.iop.Admitted p [] := admitted_nil' p

theorem staff_of_plans [files.Faithful] (O : files.OutputsAgree) (V : files.VerdictsAgree) (some : Nonempty files.iop.Weights)
    (plans : ProverSetup files) (planned : files.rooms.Planned plans.description fun _ => false) :
    ∃ staff, OfStaff plans.description plans.tables (fun _ p texts => files.iop.Admitted p (requestsOf texts)) staff ∧ (staff.first = fun _ => false) ∧
      staff.endTokens = fun _ => [] :=
  (staff_exists O V some planned plans.allWitnesses (fun _ _ _ => id) (fun _ _ => admitted_nil _) _
    (files.placementEquiv (plans.alone default))).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

end Proofs.Witnesses
