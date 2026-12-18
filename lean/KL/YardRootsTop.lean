-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardRootsTop.lean: sites that join on the way, with roots at the start and bonds at the joins, are near their simulator. -/
import KL.YardRootsGood
import KL.YardBelow
import KL.YardGuardEarly
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yard
open VerifiableInference Ride Counted Star Kits Keys Function
local notation "RA" => RandomizedOracleAlgorithm
variable {V Report Tail X : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail}
/-- The party that makes more files from copies that are shown. -/
def maker (more : (Fin Y.size → Y.Print) → RA X) : Veil (Y.face.also (Fin Y.size → Y.Print)) (Y.face.also X) :=
  ⟨Unit, fun c p => (more p.2).bind fun f => .done (c, ((), f), ()), fun _ _ => none, fun _ => id, fun _ => some, fun _ b o => .done (o.getD (b.mode, .inl none, []), ()), fun _ t a => some (t, a), fun _ _ _ p => .done (p, ())⟩
theorem maker_both (D : Deck Y) (y any z) (more : (Fin Y.size → Y.Print) → RA X) (none : ∀ μ, D.laid (D.begin μ) = fun _ => none) (limits) : let W := (maker more).world (D.table y any _) (D.opening y any z .done)
    Below (D.early y any z more) W limits 0 ∧ Below W (D.early y any z more) limits 0 := by
  intro W
  have b h σ u : (W.batch ((), σ) u).run h = (((D.early y any z more).batch σ u).run h).map fun r => (r.1, (), r.2) := by
    simp only [W, Veil.world, maker, Option.elim, Option.getD, Ride.run_bind, run_withValues, RandomizedOracleAlgorithm.run, PMF.pure_bind]; rfl
  have p h σ t a : (W.part ((), σ) t a).run h = (((D.early y any z more).part σ t a).run h).map fun r => (r.1, (), r.2) := by
    simp only [W, Veil.world, maker, Option.elim, Ride.run_bind, run_withValues, RandomizedOracleAlgorithm.run, PMF.pure_bind]; rfl
  have s h : W.start.run h = ((D.early y any z more).start.run h).map fun r => (r.1, r.2.1, (), r.2.2) := by
    simp only [W, Veil.world, maker, Star.Layer.world, Deck.opening, Deck.table, Ride.run_bind, run_withValues, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map, none]; rfl
  refine ⟨.of_along fun h => ⟨fun _ _ _ σ σ' => σ' = ((), σ), ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => .of (PMF.bind_pure _).symm (s h) (.both fun _ _ => .pure ⟨rfl, rfl, rfl⟩)⟩,
    .of_along fun h => ⟨fun _ _ _ σ' σ => σ' = ((), σ), ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => .of (s h) (PMF.bind_pure _).symm (.both fun _ _ => .pure ⟨rfl, rfl, rfl⟩)⟩⟩
  · rintro _ _ _ σ _ u rfl; exact .of (run_ask ..) (run_ask ..) (.pure ⟨rfl, rfl⟩)
  · rintro _ _ _ σ _ u - rfl; exact .of (PMF.bind_pure _).symm (b h σ u) (.both fun _ _ => .pure ⟨rfl, rfl⟩)
  · rintro _ _ _ σ _ t a rfl; exact .of (PMF.bind_pure _).symm (p h σ t a) (.both fun _ _ => .pure ⟨rfl, rfl⟩)
  · rintro _ _ _ _ σ u rfl; exact .of (run_ask ..) (run_ask ..) (.pure ⟨rfl, rfl⟩)
  · rintro _ _ _ _ σ u - rfl; exact .of (b h σ u) (PMF.bind_pure _).symm (.both fun _ _ => .pure ⟨rfl, rfl⟩)
  · rintro _ _ _ _ σ t a rfl; exact .of (p h σ t a) (PMF.bind_pure _).symm (.both fun _ _ => .pure ⟨rfl, rfl⟩)
omit [Fintype Tail] [Nonempty Tail] in
theorem also_congr {I : Interface} {A B : Type} {s : Service I} {P : Program I A B} {f f' : s.State → RA X} {u u' : P.State → RA X} {told limits ε} (e : ∀ h σ, (f σ).run h = (f' σ).run h) (e' : ∀ h σ, (u σ).run h = (u' σ).run h)
    (k : Below (s.also f).world ((P.also u).world told) limits ε) : Below (s.also f').world ((P.also u').world told) limits ε := by
  have one {σ : Type} {a : RA (Commitment × I.Published × σ)} {f f' : σ → RA X} (e : ∀ h t, (f t).run h = (f' t).run h) h : (a.bind fun a => (f a.2.2).bind fun x => .done (a.1, (a.2.1, x), a.2.2)).run h = (a.bind fun a => (f' a.2.2).bind fun x => .done (a.1, (a.2.1, x), a.2.2)).run h := by
    simp only [Ride.run_bind, e]
  have := ((same_start (Joint.also (plainly s) X) (a := (s.also f').start) (b := (s.also f).start) (fun h => (one e h).symm) _).trans k).trans
    (same_start ((P.also u).layer told) (b := (P.also u').begin told) (fun h => (Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (one e' h)).trans (Ride.run_bind ..).symm)) _)
  rwa [zero_add, add_zero] at this
namespace Roots
variable {R : Y.Roots} {places room abort guess once' M asks' cost} (good' : R.Good places room abort guess once' M asks' cost) {x : Y.Secrets} {bounds sizes once moves asks} (good : Y.Good x bounds sizes once moves asks)
  (g : ∀ link, LoneGood (Y.model.store link) Y.second (modelDesk x) Y.verdictOf [] Y.trees Y.leaves x.1 Y.model.blank bounds sizes once asks) (most shows b q : ℕ)
variable (R once' M asks' abort guess moves) in
/-- The error of the weights' copies with further batches that show them, of roots and bonds twice, and of names that might agree. -/
def error : ℝ≥0∞ := let Q := q + (4 * Y.size + b * turnCost once asks)
  Joint.aboveError (Lode.thin g (Y.firsts none - 1) (Y.links none) most) (fun _ => shows) (fun _ => { bounds with spare := 0 }) (larger sizes once) moves once.start asks b (Q + (R.m * (once'.start + 2) + R.k * (asks' + (M * 2 ^ 41 + 5)))) +
    2 * Joint.bondError (Lode.star g (Y.firsts none - 1) (Y.links none) most (R.onRow g most) place) M abort guess once' asks' (Y.size * (9 * once.start + 18)) (turn (larger sizes once) once.start asks) b Q + 2 * Y.apartError once
variable {most shows b q}
include good good'
attribute [local irreducible] World.Near in
/-- **Roots in the yard.** The last premise is the step of Yard.guardsEarly. -/
theorem below {s s' : R.Secrets} (ready : Ready s x.1 abort) (ready' : Ready s' Y.model.blank abort) (some : 2 ≤ once.start) (asked : 1 ≤ asks) (cap : ∀ i, (Y.budget i).batches ≤ most) (more : shows ≠ 0) (few : places ≤ shows * bounds.opens)
    (space : most + shows ≤ bounds.serves) (long : most ≤ b) {p ε} (any) (guards : Below (earlyAt x (Y.model.blank, x.2) any) (earlyAt x Y.blank any) ⟨Y.takes, b, q + (R.m * (once'.start + 2) + R.k * (cost + 2)), p⟩ ε) :
    Below (service s x).world ((program s' Y.blank).world (Y.tells x)) ⟨Y.takes, b, q, p⟩ (R.error abort guess once' M asks' moves g most shows b q + ε) := by
  have room := good.room none; obtain ⟨roots⟩ := jointGood good' good g most
  have rowed := Lode.row_rooted g (Y.firsts none - 1) (Y.links none) most good.model (T := R.onRow g most) (nodeOf := place) R.behind good.modelBlind some (by rw [Nat.sub_add_cancel room]; exact good.covers.1) (s := s.onRow g most false) (s' := s'.onRow g most true) roots
    (jointReady s good g most false ready) (jointReady s' good g most true ready') more (fun τ e => le_trans (by have := (good'.few τ).1 e.1; simpa only [Star.atNode, R.behind, and_true, place, Fin.ext_iff] using this) few) space asked long (q + (4 * Y.size + b * turnCost once asks)) p
  have off (t : R.Secrets) h U : Avoids h (¬Y.Ours ·) (files t any U) :=
    have w y (n : ¬First y) : ¬Y.Ours y := fun ⟨d, e, _⟩ => n ⟨d, e⟩
    files_avoid t any good' ⟨fun b e => w _ ((Keys.lets (h := h)).1.even b e), fun u m y => w _ ((Keys.lets (h := h)).1.use u m y), fun y l m d => w _ ((Keys.lets (h := h)).1.inner y l m d), fun y u m d => w _ ((Keys.lets (h := h)).1.cell y u m d)⟩ (fun u m y => w _ ((Keys.lets (h := h)).2 u m y)) w
      (fun e d ⟨_, c, _, i, m, u⟩ => by
        cases first_inj c; obtain ⟨r, u⟩ := u.trans (List.take_prefix ..); exact ((good'.named e).2 i m).ne _ _ u.symm) U
  have B := below_early good g any some cap (more := files s any) (more' := files s' any) (fun h U => ⟨off s h U, off s' h U⟩) (b := b) (q := q) (p := p)
    (also_congr (fun h σ => files_eq s any g most false _) (fun h σ => files_eq s' any g most true _) rowed)
  rw [← early_eq, ← early_eq] at guards
  have C := ((maker_both (drafting x (Y.model.blank, x.2)) x.2 any Y.model.blank (files s' any) (fun _ => funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl) ⟨Y.takes, b, q, p⟩).1.trans
    (Veil.nearFrom (w := maker (files s' any)) (asks := true) (cost := 0) ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ k => ⟨fun _ => rfl, fun _ e => Option.some.inj e ▸ k⟩, fun _ _ _ _ e => ⟨rfl, Option.some.inj e ▸ rfl⟩⟩
      (fun _ _ => qb_done (files_asks s' any good' _) _) guards.near)).trans (maker_both (drafting x Y.blank) Y.blank.2 any Y.model.blank (files s' any) (fun _ => funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl) ⟨Y.takes, b, q, p⟩).2
  have kept := Veil.near (w := R.keeper) (asks := true) (cost := 0) (admits := Y.takes) (admits' := Y.takes) (b := b) (q := q) (keeper_fair _) (B.trans C).near
  have first : Below (service s x).world (R.keeper.world ((served x).table x.2 any _) ((served x).opening x.2 any x.1 (files s any))) ⟨Y.takes, b, q, p⟩ 0 := fun run E => prob_le fun h => by
    rw [World.experiment_at, service_eq, ← World.experiment_at, add_zero]; exact (congrArg (eventProbability · E) (ahead s (served x) x.2 any (fun _ _ _ => rfl) room x.1 run)).le
  have last : Below (R.keeper.world ((drafting x Y.blank).table Y.blank.2 any _) ((drafting x Y.blank).opening Y.blank.2 any Y.model.blank (files s' any))) ((bonded s' (drafting x Y.blank) Y.blank.2 fun σ link _ => Y.model.make Y.trees Y.leaves link Y.model.blank σ.1.1.first).world (opening s' (drafting x Y.blank))) ⟨Y.takes, b, q, p⟩ 0 := fun run E => prob_le fun h => by
    rw [add_zero]; exact (congrArg (eventProbability · E) (ahead s' (drafting x Y.blank) Y.blank.2 any (fun _ _ _ => rfl) room Y.model.blank run)).ge
  have := ((first.trans kept).trans last).trans (program_below s' x Y.blank _)
  exact fun run E => (this run E).trans_eq (congrArg _ (by simp only [zero_add, add_zero, error]; exact add_comm ..))
end Roots
end FlashProve.Compiler.Yard
