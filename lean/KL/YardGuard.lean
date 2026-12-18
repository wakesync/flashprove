-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardGuard.lean: beside blank weights, safeguards may be blank, one master after the other as they are born. After KL/KeysGuard. -/
import KL.YardBorn
import KL.YardMade
import KL.KeysGuardL
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yard
open VerifiableInference Prob Posting Extending Ride Counted Star Kits Keys Function
open Star.At (Chance chanceAt stuckAt strand)
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
variable {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail} {h h' : Hash} {x : Y.Secrets} {s : Y.Stand} {b : Batch Y.face.Mode} {mk mk' draft draft'} (g : Y.Guard)
/-- Other copies at the sites, and another master for g. -/
def Stand.lift (κ : ∀ i, (Y.keys i).Kept → (Y.keys i).Kept) (ν : Master Tail) (s : Y.Stand) : Y.Stand :=
  (({ s.1.1 with site := fun i => (s.1.1.site i).map fun u => (u.1, κ i u.2.1, u.2.2), late := update s.1.1.late g (some ν) }, s.1.2), s.2)
variable {g} {κ : ∀ i, (Y.keys i).Kept → (Y.keys i).Kept} {ν : Master Tail}
theorem lift_set (σ : Y.Ground Y.Drafts) (i t y o) : (fun j => (update σ.site i (some (t, y, o)) j).map fun u => (u.1, κ j u.2.1, u.2.2)) = update (fun j => (σ.site j).map fun u => (u.1, κ j u.2.1, u.2.2)) i (some (t, κ i y, o)) :=
  funext fun j => by by_cases c : j = i; exacts [by subst c; simp, by simp [c]]
theorem lift_next : (s.lift g κ ν).1.1.next g = s.1.1.next g := Ground.next_same rfl fun i => by simp [Stand.lift, comp_def]
theorem turn_serve {i m t y o μ} (e : b.mode = .inl ⟨i, some m⟩) (site : s.1.1.site i = some (t, y, o)) (late : s.1.1.late (Y.ward i) = some μ) (a : (Y.budget i).Allows t (some m)) :
    s.turn x b mk draft = (draft i y m).bind fun d => .done (s.fits x b i t y o m d) := by simp only [Stand.turn, e, site, late, if_pos a]
variable (keeps : ∀ i y, (κ i y).2.1 = y.2.1)
include keeps
theorem lift_shows {file} {σ σ' : Y.Ground Y.Drafts} (e : (Stand.lift g κ ν ((σ, s.1.2), s.2)).1.1 = σ') : Prod.map id (Stand.lift g κ ν) (s.shows x b file σ) = (s.lift g κ ν).shows x b file σ' := by
  subst e; rfl
theorem lift_fits (i t y o m d) : (s.lift g κ ν).fits x b i t (κ i y) o m d = Prod.map id (Stand.lift g κ ν) (s.fits x b i t y o m d) := by
  simp only [Stand.fits, Stand.lift, Ground.serving, lift_set, Prod.map, id]
theorem turn_lift (late : (s.1.1.late g).isSome) (made : ∀ i link μ, (mk' i link (if g = Y.ward i then ν else μ)).run h' = ((mk i link μ).run h).map (κ i) ∧ ∀ y ∈ ((mk i link μ).run h).support, Y.files (κ i y) = Y.files y)
    (drafted : ∀ i t y o m, b.mode = .inl ⟨i, some m⟩ → s.1.1.site i = some (t, y, o) → (Y.budget i).Allows t (some m) → (draft' i (κ i y) m).run h' = (draft i y m).run h) :
    ((s.turn x b mk draft).run h).map (Prod.map id (Stand.lift g κ ν)) = ((s.lift g κ ν).turn x b mk' draft').run h' := by
  have both i : (s.lift g κ ν).1.1.late (Y.ward i) = (s.1.1.late (Y.ward i)).map fun μ => if g = Y.ward i then ν else μ := by
    by_cases c : g = Y.ward i; exacts [by subst c; obtain ⟨μ, e⟩ := Option.isSome_iff_exists.1 late; simp [Stand.lift, e], by simp [Stand.lift, c, Ne.symm c]]
  have site i : (s.lift g κ ν).1.1.site i = (s.1.1.site i).map fun u => (u.1, κ i u.2.1, u.2.2) := rfl
  have pass b file : ((.done (s.shows x b file s.1.1.passing) : RA _).run h).map (Prod.map id (Stand.lift g κ ν)) = (.done ((s.lift g κ ν).shows x b file (s.lift g κ ν).1.1.passing) : RA _).run h' := (PMF.pure_map ..).trans (congrArg _ (lift_shows keeps rfl))
  obtain ⟨⟨i, move⟩ | i, l⟩ := b <;> simp only [Stand.turn, both, site]
  · rcases e : s.1.1.site i with _ | ⟨t, y, o⟩; · exact pass ..
    rcases s.1.1.late _ with _ | μ; · exact pass ..
    simp only [Option.map_some]
    split; swap; · exact (PMF.pure_map ..).trans (congrArg _ (lift_shows keeps (by simp only [Stand.lift, Ground.refusing, lift_set])))
    obtain _ | m := move <;> simp only [Ride.run_map, PMF.map_comp]
    · rw [(made ..).1, PMF.map_comp]; exact bind_on fun y u => congrArg PMF.pure (by simp only [comp_apply, (made ..).2 y u]; exact lift_shows keeps (by simp only [Stand.lift, Ground.linking, lift_set]))
    rw [drafted i t y o m rfl e ‹_›]; exact congrArg (PMF.map · _) (funext fun d => (lift_fits keeps ..).symm)
  show _ = RandomizedOracleAlgorithm.run _ (ite (Y.Fits (s.1.1.joined ++ [i])) _ _)
  split; swap; · exact pass ..
  have one μ : PMF.map (Prod.map id (Stand.lift g κ ν)) (((mk i false μ).bind fun y => .done (s.shows x ⟨.inr i, l⟩ (.inr (some (y.2.1.2.commitment, files Y y))) (s.1.1.joining i μ y []))).run h) = let μ := if g = Y.ward i then ν else μ
      ((mk' i false μ).bind fun y => .done ((s.lift g κ ν).shows x ⟨.inr i, l⟩ (.inr (some (y.2.1.2.commitment, files Y y))) ((s.lift g κ ν).1.1.joining i μ y []))).run h' := by
    simp only [Ride.run_map, PMF.map_comp, (made ..).1]
    refine bind_on fun y u => congrArg PMF.pure ?_
    simp only [comp_apply, (made ..).2 y u, keeps]; refine lift_shows keeps ?_; simp only [Stand.lift, Ground.joining, lift_set]
    split; exacts [by subst g; simp only [update_idem], by rw [update_comm (Ne.symm ‹_›)]]
  rcases e : s.1.1.late (Y.ward i) with _ | μ; swap; · exact one μ
  simp only [if_neg (show g ≠ Y.ward i by rintro rfl; simp [e] at late)] at one
  simp only [Option.map_none, Option.elim, Ride.run_bind _ _ (master ..), PMF.map_bind, one, run_quiet h h' _ (master_still _)]
omit keeps
theorem part_lift (t a) : ((s.part x t a).run h).map (Prod.map id (Stand.lift g κ ν)) = ((s.lift g κ ν).part x t a).run h' := by
  obtain e | ⟨i, turns, y, own, n, l, e, u⟩ := Stand.part_eq (s := s) x t a
  · rw [e s rfl rfl fun _ => rfl, e (s.lift g κ ν) rfl rfl fun _ => Option.isSome_map]; exact PMF.pure_map ..
  rw [u s y rfl rfl e, u (s.lift g κ ν) (κ i y) rfl rfl (congrArg (Option.map _) e), Ride.run_map, Ride.run_map, PMF.map_comp, run_quiet h h' _ (Guard.opening_quiet ..)]
  exact congrArg (PMF.map · _) (funext fun _ => by simp only [comp_apply, Stand.lift, lift_set, Prod.map, id])
theorem turn_mem {r} (m : r ∈ ((s.turn x b mk draft).run h).support) : let σ := s.1.1; let σ' := r.2.1.1; σ' = σ.passing ∨ (∃ i μ, ∃ y ∈ ((mk i false μ).run h).support, Y.Fits (σ.joined ++ [i]) ∧ σ' = σ.joining i μ y []) ∨ ∃ i t y o, σ.site i = some (t, y, o) ∧
    (σ' = σ.refusing i t y o ∨ (∃ μ, ∃ y' ∈ ((mk i true μ).run h).support, t.count .link < (Y.budget i).links ∧ σ' = σ.linking i t y' o) ∨ ∃ m o' n, b.mode = .inl ⟨i, some m⟩ ∧ (Y.budget i).Allows t (some m) ∧ σ' = σ.serving i t y o' n) := by
  obtain ⟨⟨i, move⟩ | i, l⟩ := b <;> simp only [Stand.turn] at m <;> split at m
  · rename_i t y o μ e _
    refine .inr (.inr ⟨i, t, y, o, e, ?_⟩)
    split at m; swap; · cases (PMF.mem_support_pure_iff ..).1 m; exact .inl rfl
    cases move <;> obtain ⟨a, u, rfl⟩ := mem_map_run m; exacts [.inr (.inl ⟨μ, a, u, ‹_›, rfl⟩), .inr (.inr ⟨_, _, _, rfl, ‹_›, rfl⟩)]
  · cases (PMF.mem_support_pure_iff ..).1 m; exact .inl rfl
  · obtain ⟨μ, -, m⟩ := mem_bind m; obtain ⟨y, u, rfl⟩ := mem_map_run m; exact .inr (.inl ⟨i, μ, y, u, ‹_›, rfl⟩)
  · cases (PMF.mem_support_pure_iff ..).1 m; exact .inl rfl
theorem turn_asks {c} (u : ∀ i link μ, (mk i link μ).QueryBound c) (v : ∀ i y m, (draft i y m).QueryBound c) : (s.turn x b mk draft).QueryBound c := by
  obtain ⟨⟨i, move⟩ | i, l⟩ := b <;> simp only [Stand.turn] <;> split <;> try trivial
  · split; swap; · trivial
    cases move; exacts [qb_done (u ..) _, qb_done (v ..) _]
  exact Nat.zero_add c ▸ ManyProofsKit.qb_bind (by cases s.1.1.late _; exacts [master_still _, trivial]) fun _ => qb_done (u ..) _
/-! ## The party before the row of g's copies -/
/-- In place of a copy: its files, its number and the statement of the weights' copy. -/
def shell (any : Y.Copy g) (P : ℕ → Posted) (e : ℕ) (M : Bytes) : Y.Copy g :=
  ((any.1.1, fun i => if i.1 = 0 then List.replicate e 0 else M), { any.2 with commitment := (P e).1, weightsFile := (P e).2.1, namesFile := fun _ => (P e).2.2 })
def spotOf {i} (y : (Y.keys i).Kept) : ℕ := ((y.2.2 0).1.2 (0, 0, 0)).length
def statedIn {i} (y : (Y.keys i).Kept) : Bytes := (y.2.2 0).1.2 (1, 0, 0)
def filledBy (v : ℕ → Y.Copy g) (i) (y : (Y.keys i).Kept) : (Y.keys i).Kept := if e : g = Y.ward i then (y.1, y.2.1, fun _ => (e ▸ v (spotOf y) : Y.Copy (Y.ward i))) else y
def modeOf (i) (e : g = Y.ward i) (m : ((Guard.desk (Y.keys i) 0).strung (Y.pieces i).length).Mode) : (Y.guardDesk g).Mode := ⟨⟨i, e.symm⟩, by subst e; exact m⟩
variable (Y g) in
abbrev wardRow : Keys V Report := lone ((Y.guard g).store false) (Y.model.whole false).copy.1 (Y.guardDesk g) Y.verdictOf [] Y.trees Y.leaves
def wardSaid (p : ((Y.wardRow g).rowFace (Y.room g)).Published) : RA (Fin (Y.room g) × Bool → Bytes) := (each fun e => (said ((Y.guard g).whole false).indexLength (p e).1).asExperimentStep).bind fun G =>
  (each fun e => (said 0 ((p e).2 0)).asExperimentStep).bind fun D => .done fun q => bif q.2 then D q.1 else G q.1
variable {bounds sizes once moves asks} (good : Y.Good x bounds sizes once moves asks) {P₀ : Type} (shown : P₀) (md : Y.Maker) (z : Y.Secrets) (any : Y.Copy g) (pub : Pub (Y.model.store false) Y.model.blank) (s₀ : Y.Stand)
/-- Copies of blank weights. -/
def Maker.Good (once : ProverSizes) : Prop := ∀ μ link e, (md μ link e).QueryBound (4 * once.start + 7) ∧ ∀ h, Avoids h (¬First ·) (md μ link e) ∧ ∀ a ∈ ((md μ link e).run h).support, (Y.model.store false).Holds h Y.model.blank a
def wardVeil : Veil ((Y.wardRow g).rowFace (Y.room g)) (Y.facing P₀) where
  State := (Fin (Y.room g) × Bool → Bytes) × (ℕ → Posted) × Y.Stand
  start _ p := (wardSaid p).bind fun S => .done (default, shown, S, fun e => if lt : e < Y.room g then (p ⟨e, lt⟩).1 else posted any.2, s₀)
  laid σ := (Y.program x).laid σ.2.2.1
  name σ := swapped σ.1
  call σ b := match b.mode with
    | .inl ⟨i, some m⟩ => if e : g = Y.ward i then (σ.2.2.1.1.site i).bind fun u => if c : (Y.budget i).Allows u.1 (some m) ∧ spotOf u.2.1 < Y.room g ∧ Coins (Y.pieces i).length u.2.1.1 then
      some ⟨some (⟨_, c.2.1⟩, ⟨0, modeOf i e ((m, .of pub u.2.1.2.1 (statedIn u.2.1)), ⟨_, c.2.2⟩)⟩), []⟩ else none else none
    | _ => none
  batch σ b shown := (through (swapped σ.1) (σ.2.2.turn x b (copiesBy g md z (shell any σ.2.1) σ.2.2) fun i y m => (shown.bind fun o => o.1.bind fun u => o.2.1.map fun f => through (swapped σ.1)
    (Guard.rebuilt (k := 0) (fun k => ((good.keys i).formed k).form) (Y.at' z i) ⟨y, posted (y.2.2 0).2, statedIn y, σ.1 (u.1, false), σ.1 (u.1, true)⟩ m f.1.batch f.2.2)).getD ((Y.keys i).draft (Y.at' z i) y ⟨0, m⟩))).bind fun r => .done (r.1, σ.1, σ.2.1, r.2)
  ask _ _ _ := none
  part σ t a _ := (σ.2.2.part x t a).bind fun r => .done (r.1, σ.1, σ.2.1, r.2)
variable (sizes once asks) in
/-- The queries of a turn. -/
def cost : ℕ := 9 * once.start + 2 * asks + 2 * sizes.slots + 16
variable {md} (fine : md.Good once)
include good fine in
theorem copies_asks (i link ν) : ((s.model md link).bind (besides z.2 i link ν)).QueryBound (cost sizes once asks) := qb_mono _ (ManyProofsKit.qb_bind (fine ..).1 fun _ => ManyProofsKit.qb_bind ((good.guard _).asks ..) fun _ =>
  qb_done (FewAlg.queryBound (few_strings _)) _) (by have := good.pieces i; unfold cost; omega)
include good in
theorem draft_asks (i y m) : ((Y.keys i).draft (Y.at' z i) y m).QueryBound (cost sizes once asks) := qb_mono _ (Guard.few_draft (good.keys i) ..) (by unfold cost; omega)
theorem part_quiet (t a) : (s.part x t a).QueryBound 0 := by
  obtain e | ⟨i, turns, y, own, n, l, e, u⟩ := Stand.part_eq (s := s) x t a
  exacts [by rw [e s rfl rfl fun _ => rfl]; trivial, by rw [u s y rfl rfl e]; exact qb_done (Guard.opening_quiet ..) _]
include fine in
theorem wardFair : (wardVeil good shown md z any pub s₀).Turns false (cost sizes once asks) (fun b => (Y.wardRow g).rowTakes b.mode (b.members.map (·.1))) fun _ => True where
  batch σ b shown := by
    refine qb_done (through_asks _ (turn_asks (fun i link μ => ?_) fun i y m => ?_)) _
    · unfold copiesBy; split; swap; · exact copies_asks good z fine _ _ _
      exact qb_mono _ (ManyProofsKit.qb_bind (fine ..).1 fun _ => ManyProofsKit.qb_bind (FewAlg.queryBound (few_statement ..)) fun _ => qb_done (FewAlg.queryBound (few_strings _)) _) (by have := good.pieces i; unfold cost; omega)
    rcases shown with _ | ⟨_ | _, _ | _, _⟩; iterate 4 exact draft_asks good ..
    exact through_asks _ (qb_mono _ (Guard.few_rebuilt (good.keys i) _ _ _ _) (by unfold cost; omega))
  part _ _ _ _ := qb_done (part_quiet ..) _
  call σ b _ := ⟨nofun, fun _ e => by
    simp only [wardVeil] at e; split at e; swap; · cases e
    split at e; swap; · cases e
    obtain ⟨u, -, e⟩ := Option.bind_eq_some_iff.1 e; split at e <;> cases e
    subst g; rfl⟩
  ask := nofun
def sinceLink (t : List Served) : ℕ := (t.reverse.takeWhile (· ≠ .link)).count .batch
variable (g) in
/-- The sites of g hold different numbers that are spent, and the row has served no copy more often than its site. -/
def Tied (Fine : ∀ i, (Y.keys i).Kept → Prop) (σ : Y.Ground Y.Drafts) (count : Fin (Y.room g) → ℕ) : Prop := σ.Sound (some g) ∧ (∀ e : Fin _, ¬σ.spent g e → count e = 0) ∧
  ∀ i t y o, g = Y.ward i → σ.site i = some (t, y, o) → (Fine i y ∧ σ.spent g (spotOf y) ∧ ∀ e : Fin _, e = spotOf y → count e ≤ sinceLink t) ∧ ∀ j t' y' o', g = Y.ward j → σ.site j = some (t', y', o') → spotOf y' = spotOf y → j = i
variable {Fine : ∀ i, (Y.keys i).Kept → Prop} {σ σ' : Y.Ground Y.Drafts} {count count' : Fin (Y.room g) → ℕ}
theorem Tied.set (k : Tied g Fine σ count) {i t y o} (site : σ'.site = update σ.site i (some (t, y, o))) (sound : σ'.Sound (some g)) (more : ∀ e, σ.spent g e → σ'.spent g e) (off : ∀ e : Fin _, count' e = count e ∨ g = Y.ward i ∧ e = spotOf y)
    (here : g = Y.ward i → (Fine i y ∧ σ'.spent g (spotOf y) ∧ ∀ e : Fin _, e = spotOf y → count' e ≤ sinceLink t) ∧ (¬σ.spent g (spotOf y) ∨ ∃ t o, σ.site i = some (t, y, o))) : Tied g Fine σ' count' := by
  have apart j t' y' o' (a : g = Y.ward i) (c : g = Y.ward j) (e : σ.site j = some (t', y', o')) (u : spotOf y' = spotOf y) : j = i :=
    (here a).2.elim (fun n => absurd (u ▸ (k.2.2 j _ _ _ c e).1.2.1) n) fun ⟨_, _, v⟩ => (k.2.2 i _ _ _ a v).2 j _ _ _ c e u
  refine ⟨sound, fun e n => (off e).elim (·.trans (k.2.1 e (mt (more e) n))) fun c => absurd (c.2 ▸ (here c.1).1.2.1) n, fun j t' y' o' c e => ?_⟩
  rw [site] at e ⊢
  by_cases u : j = i
  · subst u; rw [update_self] at e; cases e
    exact ⟨(here c).1, fun l _ _ _ c' e' v => by_contra fun n => n (apart l _ _ _ c c' ((update_of_ne n ..).symm.trans e') v)⟩
  rw [update_of_ne u] at e
  have old := k.2.2 j _ _ _ c e
  refine ⟨⟨old.1.1, more _ old.1.2.1, fun d v => (off d).elim (· ▸ old.1.2.2 d v) fun w => absurd (apart j _ _ _ w.1 c e (v.symm.trans w.2)) u⟩, fun l _ _ _ c' e' v => ?_⟩
  by_cases w : l = i
  · subst w; rw [update_self] at e'; cases e'; exact (apart j _ _ _ c' c e v.symm).symm
  exact old.2 l _ _ _ c' ((update_of_ne w ..).symm.trans e') v
theorem Tied.keep (k : Tied g Fine σ count) {i t y o t' o'} (e : σ.site i = some (t, y, o)) (site : σ'.site = update σ.site i (some (t', y, o'))) (same : σ'.Sound (some g) ∧ σ'.next g = σ.next g) (le : sinceLink t ≤ sinceLink t') : Tied g Fine σ' count :=
  have spent : σ'.spent g = σ.spent g := by unfold Ground.spent; rw [same.2]
  k.set site same.1 (spent ▸ fun _ => id) (fun _ => .inl rfl) fun c => have u := (k.2.2 i _ _ _ c e).1; ⟨⟨u.1, spent ▸ u.2.1, fun d v => (u.2.2 d v).trans le⟩, .inr ⟨_, _, e⟩⟩
theorem Tied.turn (room : 0 < Y.firsts (some g)) (k : Tied g Fine s.1.1 count) (made : ∀ i link μ, ∀ y ∈ ((mk i link μ).run h).support, g = Y.ward i → spotOf y = s.1.1.next g link ∧ (spotOf y < Y.room g → Fine i y)) {r} (m : r ∈ ((s.turn x b mk draft).run h).support) :
    Tied g Fine r.2.1.1 count := by
  have few := k.1.few (g := g); have up : Y.firsts (some g) ≤ s.1.1.next g true := Nat.le_add_right ..
  obtain e | ⟨i, μ, y, u, fits, e⟩ | ⟨i, t, y, o, site, e | ⟨μ, y', u, a, e⟩ | ⟨_, _, _, -, -, e⟩⟩ := turn_mem m <;> rw [e]
  · exact k
  · obtain ⟨a, -, c, d⟩ := k.1.joins (g := g) fits μ y; have := a.few (g := g)
    refine k.set rfl a (fun _ => by unfold Ground.spent; omega) (fun _ => .inl rfl) fun w => ?_
    obtain ⟨p, q⟩ := made _ _ _ y u w; rw [if_pos w.symm] at d
    have free : ¬s.1.1.spent g (spotOf y) := by unfold Ground.spent; omega
    exact ⟨⟨q (by show _ < _ - 1 + 1 + _; omega), .inl (by omega), fun e v => (k.2.1 e (v ▸ free)).trans_le (Nat.zero_le _)⟩, .inl free⟩
  · exact k.keep site rfl (k.1.turned site _ _).1 (by simp [sinceLink])
  · obtain ⟨a, c, d, f⟩ := k.1.links (g := g) site a y'
    refine k.set rfl a (fun _ => by unfold Ground.spent; omega) (fun _ => .inl rfl) fun w => ?_
    obtain ⟨p, q⟩ := made _ _ _ y' u w; rw [if_pos w.symm] at d
    have free : ¬s.1.1.spent g (spotOf y') := by unfold Ground.spent; omega
    exact ⟨⟨q (by show _ < _ - 1 + 1 + _; omega), .inr (by omega), fun e v => (k.2.1 e (v ▸ free)).trans_le (Nat.zero_le _)⟩, .inl free⟩
  · exact k.keep site rfl ((k.1.turned site _ _).2 _) (by simp [sinceLink])
theorem Tied.part (k : Tied g Fine s.1.1 count) {t a r} (m : r ∈ ((s.part x t a).run h).support) : Tied g Fine r.2.1.1 count := by
  have same := (always_at (Stand.part_sound (g := g) k.1 t a).2 r m).1
  obtain e | ⟨i, turns, y, own, n, l, e, u⟩ := Stand.part_eq (s := s) x t a
  · rw [e s rfl rfl fun _ => rfl] at m; cases (PMF.mem_support_pure_iff ..).1 m; exact k
  rw [u s y rfl rfl e] at m; obtain ⟨_, -, rfl⟩ := mem_map_run m
  exact k.keep e rfl same le_rfl
variable (Y g x bounds sizes once asks) in
abbrev Lone (y) := ∀ link, LoneGood ((Y.guard g).store link) (Y.model.whole false).copy.1 (Y.guardDesk g) Y.verdictOf [] Y.trees Y.leaves (x.2 g) y bounds sizes once asks
variable (L : Y.Lone x g bounds sizes once asks (Y.guard g).blank) (bit : Bool)
abbrev rowsAt := Lode.rows L (Y.firsts (some g) - 1) (Y.links (some g)) bit
abbrev rowAt := (Y.wardRow g).rowProgram (rowsAt L bit) bounds.serves ((L false).secret bit, fun _ => ())
abbrev saidAt (h : Hash) (r : Fin (Y.room g) → (Y.wardRow g).Kept) (q : Fin (Y.room g) × Bool) : Bytes := bif q.2 then (said 0 (posted ((r q.1).2.2 0).2)).evaluate h else (said ((Y.guard g).whole false).indexLength (posted (r q.1).2.1.2)).evaluate h
theorem row_draft {i m u u' s} (e : u = u') (quiet : ((Y.desk i).tape m).QueryBound 0) (r : (Y.wardRow (Y.ward i)).Kept) (π coins) (F : Bytes → (ℕ → Digest × Digest × Digest) → PMF (Draft (Y.keys i).Outcome)) :
    let f {O} (d : Draft O) := F d.files.batch fun slot => ((d.slot slot).requestSeal, (d.slot slot).nameSeal, (d.slot slot).verdictSeal)
    (((Guard.toy (Y.keys i) 0).draft (u, fun _ => ()) (s, r.2) ⟨0, m, π⟩).run h).bind f = (((Y.wardRow (Y.ward i)).draft (u', fun _ => ()) r ⟨0, modeOf i rfl ((m, π), ⟨s, coins⟩)⟩).run h).bind f := by
  rw [e, draft_law (K := Guard.toy (Y.keys i) 0) (by exact quiet), draft_law (K := Y.wardRow (Y.ward i)) (by exact quiet)]
  simp only [PMF.bind_bind, PMF.bind_map]; rfl
include fine in
/-- **Party and row are the program with the row's copies**, under the swapped names. -/
theorem mirror (blank : z.1 = Y.model.blank) {r} (mem : r ∈ ((rowsAt L bit).run h).support) (apart : Apart (saidAt h r)) (k : s₀.1.1.Sound (some g)) (late : s₀.1.1.late g = some ν) (new : g ∉ s₀.1.1.joined.map Y.ward) (a a' sched D n v) :
    let U e := (r e).2.1; (((wardVeil good shown md z any pub s₀).world ((rowAt L bit).layer ((Y.wardRow g).rowTells (x.2 g, fun _ => ()))) a').steps sched D n v ((saidAt h r, fun e => posted (allOf g any U e).2, s₀), (r, fun _ => 0, fun _ _ => none, []), [])).run h =
      (((eager x g P₀ md (z.1, update z.2 g ((L false).secret bit)) any U).world a).steps sched D n v s₀).run fun y => h (swapped (saidAt h r) y) := by
  intro U
  generalize eS : saidAt h r = S at apart; let P e := posted (allOf g any U e).2; let κ := filledBy (allOf g any U); let h' y := h (swapped S y); let z' : Y.Secrets := (z.1, update z.2 g ((L false).secret bit))
  let Fine i (y : (Y.keys i).Kept) := spotOf y < Y.room g ∧ Coins (Y.pieces i).length y.1 ∧ (Y.model.store false).Holds h z.1 y.2.1 ∧ statedIn y = (said (Y.model.whole false).indexLength (posted y.2.1.2)).evaluate h ∧ posted (y.2.2 0).2 = P (spotOf y)
  have none i (c : g = Y.ward i) : s₀.1.1.site i = none := Option.not_isSome_iff_eq_none.1 fun u => new (List.mem_map.2 ⟨i, (k.1.2.1 i).1.1 u, c.symm⟩)
  have start : s₀.lift g κ ν = s₀ := by
    have : (fun i => (s₀.1.1.site i).map fun u => (u.1, κ i u.2.1, u.2.2)) = s₀.1.1.site := funext fun i => by by_cases c : g = Y.ward i; exacts [by rw [none i c]; rfl, by simp [κ, filledBy, c]]
    simp only [Stand.lift, this, ← late, update_eq_self]
  have bare : firstOf (fun (_ : Fin (Y.room g)) _ => (Option.none : Option Digest)) = fun _ => Option.none := funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl
  have keeps i y : (κ i y).2.1 = y.2.1 := by simp only [κ, filledBy]; split <;> rfl
  have back : (fun y => h (swapped S (swapped S y))) = h := funext fun y => congrArg h (swapped_back y)
  rw [World.steps_at, World.steps_at]; conv_rhs => rw [← start]
  refine mirrored_steps (W := ((eager x g P₀ md z' any U).world a).at h') (W' := ((wardVeil good shown md z any pub s₀).world ((rowAt L bit).layer ((Y.wardRow g).rowTells (x.2 g, fun _ => ()))) a').at h) (ψ := fun u => u.1.2.2.lift g κ ν) (ok := fun _ => True)
    (Inv := fun u => ∃ s count log heard, u = ((S, P, s), (r, count, fun _ _ => Option.none, log), heard) ∧ Tied g Fine s.1.1 count) (fun _ => rfl) ?_ ?_ ?_ (fun _ _ _ => trivial) D n v _ ⟨_, _, _, _, rfl, k, fun _ _ => rfl, fun i _ _ _ c e => nomatch (none i c).symm.trans e⟩
  · rintro _ y ⟨s, count, log, heard, rfl, tied⟩
    simp only [World.at, Veil.world, Star.Layer.world, run_ask, Program.layer, rowProgram, bare, Option.or_none]
    exact .sure' rfl ⟨_, _, _, _, rfl, tied⟩
  swap
  · rintro _ t y ⟨s, count, log, heard, rfl, tied⟩
    simp only [World.at, Veil.world, wardVeil, Option.elim, Program.layer, rowProgram, bare, Ride.run_map, Star.values_none, PMF.map_comp]
    exact ⟨(PMF.map_comp ..).trans (part_lift t y), fun _ m => let ⟨_, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ ⟨_, _, _, _, rfl, tied.part m⟩⟩
  rintro _ b - ⟨s, count, log, heard, rfl, tied⟩
  have there : (s.1.1.late g).isSome := (tied.1.2.2 g).2 (.inr rfl)
  have made i link μ : ∀ y ∈ ((copiesBy g md z (shell any P) s i link μ).run h').support, Y.files (κ i y) = Y.files y ∧ (g = Y.ward i → spotOf y = s.1.1.next g link ∧ (spotOf y < Y.room g → Fine i y)) := fun y m => by
    by_cases c : g = Y.ward i; swap; · exact ⟨by simp only [κ, filledBy, dif_neg c], (absurd · c)⟩
    subst c
    simp only [copiesBy, dif_pos, Ride.run_bind, run_step, PMF.pure_bind, h', Stand.model, Avoids.named swapped_renames ((fine ..).2 _).1, Only.named swapped_renames Guard.only_said] at m
    obtain ⟨a, u, m⟩ := (PMF.mem_support_bind_iff ..).1 m; cases (PMF.mem_support_pure_iff ..).1 m
    simp only [κ, filledBy, dif_pos, Fine, spotOf, shell, if_pos, List.length_replicate]
    exact ⟨rfl, fun _ => ⟨trivial, fun lt => ⟨lt, by simp [Coins, drawString], blank ▸ ((fine ..).2 _).2 a u, rfl, rfl⟩⟩⟩
  rcases called : (wardVeil good shown md z any pub s₀).call (S, P, s) b with _ | b'
  · simp only [World.at, Veil.world, called, Option.elim, Program.layer, rowProgram, bare, Ride.run_map, Star.values_none]
    simp only [wardVeil, Ride.run_map, through_run, PMF.map_comp, Option.bind_none, Option.getD_none]
    refine ⟨(PMF.map_comp ..).trans (turn_lift keeps there (fun i link μ => ⟨?_, fun y m => (made i link μ y m).1⟩) fun i t y o m e site a => ?_), fun _ m => let ⟨_, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ ⟨_, _, _, _, rfl, tied.turn (good.room _) (fun i link μ y m => (made i link μ y m).2) m⟩⟩
    · by_cases c : g = Y.ward i
      · subst c; simp only [copiesBy, dif_pos, Ride.run_bind, run_step, PMF.pure_bind, PMF.map_bind, RandomizedOracleAlgorithm.run, PMF.pure_map, lift_next, κ, filledBy, spotOf, shell, if_pos, List.length_replicate]; rfl
      · rw [show κ i = id from funext fun _ => dif_neg c, PMF.map_id]; simp only [copiesBy, dif_neg c, if_neg c]; unfold besides; simp only [z', update_of_ne (Ne.symm c)]; rfl
    by_cases c : g = Y.ward i
    · have fine := (tied.2.2 i t y o c site).1.1
      simp only [wardVeil, e, dif_pos c, site, Option.bind_some, dif_pos (And.intro a (And.intro fine.1 fine.2.1))] at called; cases called
    simp only [κ, filledBy, dif_neg c, at', z', h', update_of_ne (Ne.symm c)]
  obtain ⟨move, l⟩ := b
  have called' := called
  simp only [wardVeil] at called'; split at called'; swap; · cases called'
  rename_i i m; split at called'; swap; · cases called'
  obtain ⟨⟨t, y, o⟩, site, e⟩ := Option.bind_eq_some_iff.1 called'; split at e <;> cases e
  rename_i c a; subst c
  obtain ⟨⟨fine, spent, few⟩, -⟩ := tied.2.2 i t y o rfl site
  obtain ⟨μ, late⟩ := Option.isSome_iff_exists.1 there
  let e : Fin (Y.room (Y.ward i)) := ⟨_, a.2.1⟩
  have lt : count e < bounds.serves := (few e rfl).trans_lt (lt_of_lt_of_le a.1 (good.serves i))
  obtain ⟨-, holds, T, junk⟩ := Lode.rows_hold L _ _ (good.guard _) mem e
  have filled : κ i y = (y.1, y.2.1, fun _ => U e) := by simp only [κ, filledBy, dif_pos, allOf, dif_pos a.2.1]; rfl
  have law := Guard.rebuilt_any (k := 0) (z := Y.at' z i) pub (good.keys i) (swapped_renames (S := S)) (Y.at' z' i) (y.1, y.2.1, fun _ => U e) blank rfl fine.2.2.1 (by simp only [z', update_self]; exact holds) (r e).2.2 junk
    ⟨y, posted (y.2.2 0).2, statedIn y, S (e, false), S (e, true)⟩ ⟨rfl, rfl, fine.2.2.2.2.trans (by simp only [P, allOf, dif_pos a.2.1]; rfl)⟩ fine.2.2.2.1 (eS ▸ rfl) (eS ▸ rfl) (swapped_hits apart e _) m
  have laid j u d told : update (fun _ _ => Option.none : Fin (Y.room (Y.ward i)) → VerifiableInference.Table) j ((Y.wardRow (Y.ward i)).fitting (fun _ => Option.none, []) u d [] told).2.2.1 = fun _ _ => Option.none :=
    update_eq_self_iff.2 (congrArg (programAll _) (List.flatMap_eq_nil_iff.2 fun _ _ => rfl))
  have quiet := (good.desk i).quiet m
  simp only [World.at, Veil.world, called, Option.elim, Program.layer, rowProgram, rowTells, Prod.map, if_pos lt, e, VerifiableInference.Batch.corrupted, List.filter_nil, List.map_nil, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, Star.Layer.world, layerBy]
  erw [turn_serve rfl (congrArg (Option.map _) site) (μ := ν) (by simp [Stand.lift]) a.1]
  simp only [laid, bare, Star.values_none, wardVeil, Ride.run_bind, through_run, turn_serve (b := ⟨.inl ⟨i, some m⟩, l⟩) rfl site late a.1, Option.bind_some, Option.map_some, Option.getD_some, back, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
  replace law := (row_draft (u' := (L false).secret bit) (by simp only [z', update_self]) quiet (r e) _ a.2.2 fun f s => (Guard.rebuilt (k := 0) (fun k => ((good.keys i).formed k).form) (Y.at' z i) ⟨y, posted (y.2.2 0).2, statedIn y, S (e, false), S (e, true)⟩ m f s).run h).symm.trans law
  rw [← filled] at law; rw [← law]
  have next o' n : Tied (Y.ward i) Fine (s.1.1.serving i t y o' n) (update count e (count e + 1)) := ?_
  · simp only [lift_fits keeps, keeps]
    exact .two (fun _ _ => rfl) fun _ _ => ⟨_, _, _, _, rfl, next ..⟩
  have still := (tied.1.turned (g := Y.ward i) site y o').2 n
  have same : (s.1.1.serving i t y o' n).spent (Y.ward i) = s.1.1.spent (Y.ward i) := by unfold Ground.spent; rw [still.2]
  refine tied.set rfl still.1 (same ▸ fun _ => id) (fun j => ?_) fun _ => ⟨⟨fine, same ▸ spent, fun j u => ?_⟩, .inr ⟨_, _, site⟩⟩
  · by_cases c : j = e; exacts [.inr ⟨rfl, c ▸ rfl⟩, .inl (update_of_ne c ..)]
  obtain rfl : j = e := Fin.ext u
  have := few e rfl
  simpa [sinceLink] using this
theorem said_run (r) : (wardSaid fun e => (r e : (Y.wardRow g).Kept).shown.2).run h = .pure (saidAt h r) := by simp only [wardSaid, Ride.run_bind, each_sure, PMF.pure_bind]; rfl
theorem late_free (late : s.1.1.late g = some ν) (μ v a sched D n w) : let c := layerBy x P₀ (copiesBy g md z v) z; ((c.world a).steps sched D n w s).run h = ((c.world a).steps sched D n w (s.lift g (fun _ => id) μ)).run h := by
  intro c; rw [World.steps_at, World.steps_at]
  refine mirrored_steps (W := (c.world a).at h) (W' := (c.world a).at h) (ψ := Stand.lift g (fun _ => id) μ) (ok := fun _ => True) (Inv := fun s => (s.1.1.late g).isSome) (fun _ => rfl) (fun s y k => ?_) (fun s b _ k => ⟨turn_lift (fun _ _ => rfl) k (fun i link ν => ⟨?_, fun _ _ => rfl⟩) fun _ _ _ _ _ _ _ _ => rfl, fun r m => ?_⟩)
    (fun s t y k => ⟨part_lift .., fun r m => ?_⟩) (fun _ _ _ => trivial) D n w s (late ▸ rfl)
  · simp only [World.at, Star.Layer.world, run_ask]; exact .sure' rfl k
  · rw [PMF.map_id]; simp only [copiesBy, lift_next]; split <;> rfl
  · obtain e | ⟨i, μ, y, -, -, e⟩ | ⟨i, t, y, o, -, e | ⟨_, _, -, -, e⟩ | ⟨_, _, _, -, -, e⟩⟩ := turn_mem m <;> rw [e] <;> try exact k
    by_cases c : g = Y.ward i <;> simp [Ground.joining, c, k]
  replace m : r ∈ ((Stand.part x s t y).run h).support := m
  obtain e | ⟨i, turns, y', own, n, l, e, u⟩ := Stand.part_eq (s := s) x t y
  · rw [e s rfl rfl fun _ => rfl] at m; cases (PMF.mem_support_pure_iff ..).1 m; exact k
  rw [u s y' rfl rfl e] at m; obtain ⟨_, -, rfl⟩ := mem_map_run m; exact k
section
variable [At.Given]
variable (once) in
/-- Statements of the row meet, or the table holds one. -/
def meetError (n : ℕ) : ℝ≥0∞ := (n * 2 * (n * 2) * (2 * strand once.start At.size) : ℕ) * (1 / 2 ^ 256)
variable (moves) in
abbrev rowError {y} (L : Y.Lone x g bounds sizes once asks y) (b q : ℕ) := Kits.At.error (Lode.toy L (Y.firsts (some g) - 1) (Y.links (some g))) (fun _ => { bounds with spare := 0 }) (larger sizes once) moves once.start asks b (q + 4 * Y.room g)
include good fine in
/-- **One master**: from its birth on, its word may be blank. -/
theorem hop (two : 2 ≤ once.start) (L' : Y.Lone x g bounds sizes once asks (x.2 g)) (blank : z.1 = Y.model.blank) (k : s.1.1.Sound none) (new : g ∉ s.1.1.joined.map Y.ward) {b q p seen n} (most : bounds.serves ≤ b) (few : n ≤ b) {D : Adversary (Y.facing P₀)} (bound : D.Bounded q p seen) (a : RA (Commitment × P₀ × Y.Stand)) (sched v E) :
    let W y := (master Tail ((Y.guard g).part false).anchor.2.leaves).bind fun ν => ((layerAt x P₀ md (z.1, update z.2 g y)).world a).steps sched D n v (s.lift g (fun _ => id) ν)
    Chance (W (x.2 g)) E ≤ Chance (W (Y.guard g).blank) E + (rowError moves L' b (q + n * cost sizes once asks) + rowError moves L b (q + n * cost sizes once asks) + 2 * meetError once (Y.room g)) := by
  intro W
  let ν : Master Tail := (Classical.arbitrary _, fun _ => [], []); let s₀ := s.lift g (fun _ => id) ν
  obtain ⟨any, -⟩ := (((Y.guard g).make Y.trees Y.leaves false (x.2 g) ν).run fun _ => default).support_nonempty; obtain ⟨pub⟩ := good.pub (good.model.store false) Y.model.blank
  have sound μ : (s.lift g (fun _ => id) μ).1.1.Sound (some g) ∧ (s.lift g (fun _ => id) μ).1.1.late g = some μ := ⟨⟨k.1.same rfl rfl fun i => by simp [Stand.lift], k.2.1, fun j => by
    by_cases c : j = g; exacts [by simp [Stand.lift, c], by simpa [Stand.lift, c, Ne.symm c] using k.2.2 j]⟩, by simp [Stand.lift]⟩
  let w := wardVeil good v.published md z any pub s₀; let c bit := (rowAt L bit).layer ((Y.wardRow g).rowTells (x.2 g, fun _ => ())); let first bit := (rowAt L bit).begin ((Y.wardRow g).rowTells (x.2 g, fun _ => ()))
  let root y u := lift (w.start y u) fun r => w.tree sched D n v r.2.2
  let B bit := (first bit).bind fun u => (root u.1 u.2.1).out ((c bit).world (first bit)) n u.2.2
  have near : Chance (B false) E ≤ Chance (B true) E + _ := At.tree_near (Lode.row_programsAt L _ _ (good.guard g) (good.guardBlind g) two L' ((Nat.sub_add_cancel (good.room (some g))).symm ▸ good.covers.2 g) most (q + n * cost sizes once asks + 4 * Y.room g) p) root few (fun y u =>
    have t σ := Veil.tree_ok (wardFair good v.published z any pub s₀ fine) (sched := sched) (fun _ _ _ => trivial) D n v σ _ _ _ 0 bound nofun
    ⟨lift_batches (fun _ => (t _).1) _, (lift_bounded (fun _ => (t _).2) _ _ (qb_done (ManyProofsKit.qb_bind (qb_each fun _ => FewAlg.queryBound (few_statement ..)) fun _ => qb_done (qb_each fun _ => FewAlg.queryBound (few_statement ..)) _) _)).mono
      (by dsimp only; omega) le_rfl⟩) E
  have side bit : Chance (W ((L false).secret bit)) E ≤ Chance (B bit) E + meetError once (Y.room g) ∧ Chance (B bit) E ≤ Chance (W ((L false).secret bit)) E + meetError once (Y.room g) := by
    let z' : Y.Secrets := (z.1, update z.2 g ((L false).secret bit))
    let d := (rowsAt L bit).bind fun r => (wardSaid fun e => (r e).shown.2).bind fun S => .done (r, S)
    let A (u : (Fin (Y.room g) → (Y.wardRow g).Kept) × (Fin (Y.room g) × Bool → Bytes)) := ((eager x g P₀ md z' any fun e => (u.1 e).2.1).world a).steps sched D n v s₀
    let A' (u : (Fin (Y.room g) → (Y.wardRow g).Kept) × (Fin (Y.room g) × Bool → Bytes)) := (w.world (c bit) (first bit)).steps sched D n v ((u.2, fun e => posted (allOf g any (fun e => (u.1 e).2.1) e).2, s₀), (u.1, fun _ => 0, fun _ _ => none, []), [])
    have law h : d.run h = ((rowsAt L bit).run h).map fun r => (r, saidAt h r) := by simp only [d, Ride.run_bind, said_run, PMF.pure_bind]; rfl
    have key := pickedAt (ι := fun u => swapped u.2) (fun _ => swapped_renames) (d := d) (fun h => (Lode.rows_avoid L _ _ (good.guard g) bit).bind fun _ _ => ((Avoids.each fun _ => .step Guard.only_said).bind fun _ _ => (Avoids.each fun _ => .step Guard.only_said).map _).map _)
      (Fine := fun u => Clean u.2) (fun _ k => k.table) (a := A) (b := A') (fun h u m clean => by
        rw [law] at m; obtain ⟨r, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
        exact mirror good _ z any pub s₀ fine L bit blank m' clean.1 (sound ν).1 (sound ν).2 new ..) E
    have rare : Chance d {u | ¬Clean u.2} ≤ meetError once (Y.room g) := namings_apart (Lode.toyGood L (good.guard g) (good.guardBlind g) two _ _) (fun _ => bit) (At.seen Closes) (by simp [At.seen]) fun h => by
      rw [law, rowsAt, Lode.rows_eq, Ride.run_map, PMF.map_comp, event_map']
      refine event_mono _ fun y _ => mt fun ⟨one, off⟩ => ?_
      have ends q : ∃ a : Bytes, a.length = 64 ∧ saidAt h (fun e => Lode.keptOf L (y e).1 (y e).2) q = a ++ digestBytes (h (naming y q)) := by
        obtain ⟨e, _ | _⟩ := q <;> simp only [saidAt, cond, said, statementOf, evaluate_bind, evaluate_pure] <;> exact ⟨_, by simp [length_digestBytes], rfl⟩
      refine ⟨⟨fun q => let ⟨_, l, e⟩ := ends q; (congrArg List.length e).trans (by simp [l, length_digestBytes]), fun q q' e => ?_⟩, fun q => let ⟨_, _, e⟩ := ends q; ⟨_, _, e, off q⟩⟩
      obtain ⟨_, l, u⟩ := ends q; obtain ⟨_, l', u'⟩ := ends q'
      exact one (digestBytes_injective (List.append_inj (u.symm.trans (Eq.trans e u')) (l.trans l'.symm)).2)
    have one {α : Type} {a b : RA α} {E} (e : ∀ h, a.run h = b.run h) : Chance a E = Chance b E := MeasureTheory.lintegral_congr fun h => by rw [e]
    rw [one (a := W _) (b := d.bind A) fun h => ?_, one (a := B bit) (b := d.bind A') fun h => ?_]
    · exact ⟨key.1.trans (add_le_add le_rfl rare), key.2.trans (add_le_add le_rfl rare)⟩
    · have bare : firstOf (fun (_ : Fin (Y.room g)) _ => (none : Option Digest)) = fun _ => none := funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl
      simp only [B, root, lift_out, fun σ s => w.tree_out (c bit) sched (first bit) (first bit) D n n v σ s le_rfl]
      simp only [A', first, c, w, Program.begin, Program.layer, rowProgram, wardVeil, bare, Star.values_none, Ride.run_bind, law, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, RandomizedOracleAlgorithm.run, said_run, allOf, apply_dite (fun a : Y.Copy g => posted a.2), comp_def]
      rfl
    rw [Ride.run_bind _ _ d, law, PMF.bind_map]
    refine Eq.trans ?_ ((congrArg (PMF.bind · fun U => (((eager x g P₀ md z' any U).world a).steps sched D n v s₀).run h) (Lode.rows_law L _ _ bit).symm).trans (PMF.bind_map ..))
    rw [Ride.run_bind, PMF.bind_bind]
    refine congrArg _ (funext fun μ => (made_ahead g md z' μ any (good.room _) a sched D n v (sound μ).1 (sound μ).2 new).trans ?_)
    refine congrArg₂ _ (by unfold copyAt; simp only [z', update_self]) (funext fun U => (late_free z' (sound μ).2 ν ..).trans ?_)
    simp [s₀, Stand.lift]
  exact (side false).1.trans ((add_le_add (near.trans (add_le_add (side true).2 le_rfl)) le_rfl).trans_eq (by rw [two_mul, add_assoc, add_assoc, add_left_comm (meetError ..)]; rfl))
end
omit good in
theorem bare_sound (μ) : Ground.Sound (Y := Y) ⟨μ, fun _ => none, [], fun _ => none, [], 0, fun _ => 0, []⟩ none := ⟨⟨⟨List.nodup_nil, Nat.zero_le _, Nat.zero_le _⟩, fun _ => ⟨by simp, Nat.zero_le _⟩, rfl⟩, by simp [Fits], by simp⟩
omit good in
theorem turn_same {z z' : Y.Secrets} (k : s.1.1.Sound none) (e : z.1 = z'.1) (same : ∀ i, b.mode = .inr i ∧ Y.Fits (s.1.1.joined ++ [i]) ∨ i ∈ s.1.1.joined → z.2 (Y.ward i) = z'.2 (Y.ward i)) : (layerAt x P₀ md z).batch s b = (layerAt x P₀ md z').batch s b := by
  obtain ⟨⟨i, move⟩ | i, l⟩ := b <;> unfold layerAt besides <;> simp only [layerBy, Stand.turn, at', e]
  · rcases u : s.1.1.site i with _ | y; · rfl
    rw [same i (.inr ((k.1.2.1 i).1.1 (u ▸ rfl)))]
  exact ite_congr rfl (fun c => by rw [same i (.inl ⟨rfl, c⟩)]) fun _ => rfl
variable {good} {b q p N : ℕ} {ε : ℝ≥0∞} (two : 2 ≤ once.start) (most : bounds.serves ≤ b)
  (small : ∀ [At.Given] Q, At.size + Q ≤ N → ∀ g y (L : Y.Lone x g bounds sizes once asks y), Y.room g ≤ Y.copies → rowError moves L b Q + meetError once (Y.room g) ≤ Y.room g * ε + 2 * At.law At.stuck)
include good two most small
include fine in
theorem steps_le (a₀ : RA (Commitment × P₀ × Y.Stand)) (sched E) (D : Adversary (Y.facing P₀)) : let W z := (layerAt x P₀ md z).world a₀; ∀ n v (s : Y.Stand) z l q' p' seen, D.Bounded q' p' seen → n ≤ b → l.length + (q' + n * cost sizes once asks) ≤ N → s.1.1.Sound none → z.1 = Y.model.blank →
    let born := (s.1.1.joined.map Y.ward).toFinset; (∀ g, z.2 g = if g ∈ born then (Y.guard g).blank else x.2 g) → chanceAt l ((W z).steps sched D n v s) E ≤ chanceAt l ((W Y.blank).steps sched D n v s) E +
      ((Y.copies - ∑ g ∈ born, Y.room g : ℕ) * (2 * ε) + ((Y.masters - born.card) * 4 : ℕ) * stuckAt l) := by
  intro W
  induction D with
  | «stop» => intros; simp only [World.steps]; exact le_self_add
  | sample c _ ih =>
    intro n v s z l q' p' seen u c d k e born f; simp only [World.steps, bind]
    refine At.after_step (P := fun _ => True) (fun r l' _ le => ?_) (.sample _ .done) 0 l (fun _ => trivial) (fun _ => trivial) le_rfl
    exact ih r _ _ _ _ _ _ _ _ (u r) c (by omega) k e f
  | query y _ ih =>
    intro n v s z l q' p' seen u c d k e born f; simp only [World.steps, bind]
    refine At.after_step (P := (·.2 = s)) ?_ (ask ((Y.program x).laid s.1 y) y s) 1 l ?_ ?_ le_rfl
    · rintro ⟨r, _⟩ l' rfl le; exact ih r _ _ _ _ _ _ _ _ (u.2 r) c (by have := u.1; omega) k e f
    all_goals cases (Y.program x).laid s.1 y; exacts [fun _ => by trivial, by trivial]
  | askPart t y _ ih =>
    intro n v s z l q' p' seen u c d k e born f
    have := Stand.part_sound (x := x) (g := Y.ward good.some.1.some) k t y
    simp only [World.steps, bind]
    refine At.after_step (fun r l' m le => ?_) (s.part x t y) 0 l this.1 this.2 le_rfl
    simpa only [m.2.1] using ih r.1 _ _ r.2 _ _ _ _ _ (u.2.2 _) c (by omega) m.1.1 e (m.2.1 ▸ f)
  | nextBatch next ih =>
    rintro (_ | n) v s z l q' p' seen u c d k e born f; · simp only [World.steps]; exact le_self_add
    rcases called : sched v with _ | w; · simp only [World.steps, called]; exact le_self_add
    have rest z (born' : Finset Y.Guard) (e : z.1 = Y.model.blank) (f : ∀ g, z.2 g = if g ∈ born' then (Y.guard g).blank else x.2 g) (sub : born ⊆ born') (now : ∀ i, w.mode = .inr i → Y.Fits (s.1.1.joined ++ [i]) → born' = insert (Y.ward i) born)
        (same : born' = born ∨ ∃ i, w.mode = .inr i ∧ Y.Fits (s.1.1.joined ++ [i])) : chanceAt l ((W z).steps sched (.nextBatch next) (n + 1) v s) E ≤ chanceAt l ((W Y.blank).steps sched (.nextBatch next) (n + 1) v s) E +
          ((Y.copies - ∑ g ∈ born', Y.room g : ℕ) * (2 * ε) + ((Y.masters - born'.card) * 4 : ℕ) * stuckAt l) := by
      let T := s.turn x w (fun i link ν => (s.model md link).bind (besides Y.blank.2 i link ν)) fun i y m => (Y.keys i).draft (Y.at' Y.blank i) y ⟨0, m⟩
      have alike : (W z).batch s w = T := turn_same (P₀ := P₀) (z := z) (z' := Y.blank) k e fun i m => (f _).trans (if_pos (m.elim (fun m => now i m.1 m.2 ▸ Finset.mem_insert_self ..) fun m => sub (List.mem_toFinset.2 (List.mem_map_of_mem m))))
      simp only [World.steps, called, bind, alike]
      refine At.after_step (fun r l' m le => ?_) T _ l (turn_asks (copies_asks good _ fine) fun _ _ _ => draft_asks good _ _ _ _) (Stand.turn_sound (x := x) (s := s) (b := w) k) le_rfl
      obtain rfl : born' = (r.2.1.1.joined.map Y.ward).toFinset := by
        have fits := m.1.2.1
        obtain ⟨o, no⟩ | ⟨i, o, o'⟩ := m.2.2; · rw [o]; exact same.resolve_right no
        rw [now i o (o' ▸ fits), o']; simp [born]
      exact ih _ _ _ _ _ _ _ _ _ (u _) (by omega) (by rw [Nat.succ_mul] at d; omega) m.1 e f
    by_cases birth : ∃ i, w.mode = .inr i ∧ Y.Fits (s.1.1.joined ++ [i]) ∧ Y.ward i ∉ born; swap
    · exact rest z born e f le_rfl (fun i m m' => (Finset.insert_eq_of_mem (by_contra fun n => birth ⟨i, m, m', n⟩)).symm) (.inl rfl)
    obtain ⟨i, mode, fits, new⟩ := birth; obtain ⟨_, members⟩ := w; subst mode
    have none : s.1.1.late (Y.ward i) = none := Option.not_isSome_iff_eq_none.1 fun m => new (by simpa [born] using (k.2.2 _).1 m)
    have first z : (W z).steps sched (.nextBatch next) (n + 1) v s = (master Tail ((Y.guard (Y.ward i)).part false).anchor.2.leaves).bind fun ν => (W z).steps sched (.nextBatch next) (n + 1) v (s.lift (Y.ward i) (fun _ => id) ν) := by
      simp only [W, World.steps, called, Star.Layer.world, layerBy, Stand.turn, Stand.lift, if_pos fits, none, update_self, Option.elim, bind, Ride.assoc, Ground.joining, update_idem, id, Prod.mk.eta, Option.map_id']; rfl
    let _ : At.Given := ⟨l⟩
    have lone y is : Y.Lone x (Y.ward i) bounds sizes once asks y := fun link => (good.guardLone ⟨i, rfl⟩ y is link).some
    have sums : ∑ g ∈ insert (Y.ward i) born, Y.room g ≤ Y.copies ∧ (insert (Y.ward i) born).card ≤ Y.masters := by
      rw [show insert (Y.ward i) born = ((s.1.1.joined ++ [i]).map Y.ward).dedup.toFinset by ext; simp [born, or_comm], List.sum_toFinset _ (List.nodup_dedup _), List.toFinset_card_of_nodup (List.nodup_dedup _)]
      exact ⟨le_of_eq_of_le (by simp only [room, Nat.sub_add_cancel (good.room _)]) fits.2.2.2, fits.2.2.1⟩
    have one := hop good z fine (lone _ (.inr rfl)) two (lone _ (.inl rfl)) e k (mt List.mem_toFinset.2 new) most c u a₀ sched v E
    have last := rest (z.1, update z.2 (Y.ward i) (Y.guard _).blank) (insert (Y.ward i) born) e (fun g => by by_cases c : g = Y.ward i; exacts [by subst c; simp, by simp [c, f]]) (Finset.subset_insert ..) (by rintro _ ⟨⟩ _; rfl) (.inr ⟨i, rfl, fits⟩)
    rw [Finset.sum_insert new, Finset.card_insert_of_notMem new] at sums last
    have price y is := small _ d _ y (lone y is) (le_self_add.trans sums.1)
    dsimp only at one
    rw [← first, ← first, update_eq_self_iff.2 ((f _).trans (if_neg new)).symm, two_mul, add_add_add_comm] at one
    refine one.trans ((add_le_add last (add_le_add (price ..) (price ..))).trans_eq ?_)
    rw [show Y.copies - ∑ g ∈ born, Y.room g = Y.copies - (Y.room (Y.ward i) + ∑ g ∈ born, Y.room g) + Y.room (Y.ward i) by omega, show Y.masters - born.card = Y.masters - (born.card + 1) + 1 by omega]
    generalize Y.room _ = c, Y.copies - _ = c', Y.masters - _ = c''
    push_cast; ring
/-- After a first step that picks what is published, the weights' master and how their copies are made. -/
theorem picked_le {first : RA (P₀ × Master Tail × {md : Y.Maker // md.Good once})} {c} (few : first.QueryBound c) (le : c + (q + b * cost sizes once asks) ≤ N) {admits} (run : Run (Y.facing P₀) ⟨admits, b, q, p⟩) (a₀ : RA (Commitment × P₀ × Y.Stand)) (E) :
    let W z := first.bind fun u => ((layerAt x P₀ u.2.2.1 z).world a₀).steps run.scheduler (run.adversary default u.1) run.batchCount { commitment := default, published := u.1 } ((⟨u.2.1, fun _ => none, [], fun _ => none, [], 0, fun _ => 0, []⟩, fun _ _ => none), [])
    VerifiableInference.Prob (W (Y.model.blank, x.2)) E ≤ VerifiableInference.Prob (W Y.blank) E + (Y.copies * (2 * ε) + Y.masters / 2 ^ 248) := by
  have plain {α : Type} (a : RA α) (E) : VerifiableInference.Prob a E = chanceAt [] a E := by rw [chanceAt, @At.prob_eq_lrun ⟨[]⟩, HashCore.ZK.prob_eq_lrun]; rfl
  intro W; rw [plain, plain]
  refine (At.after_step (P := fun _ => True) (N := c) (c := Y.copies * (2 * ε)) (k := (Y.masters * 4 : ℕ)) (fun u l _ short => ?_) first c [] few (bind_pure (m := RandomizedOracleAlgorithm) first ▸ At.always_bind (P := fun _ => True) (f := .done) (fun _ => trivial) first) (Nat.zero_add _).le).trans (add_le_add le_rfl (add_le_add le_rfl ?_))
  · exact steps_le (good := good) u.2.2.2 two most small a₀ run.scheduler E _ _ _ _ (Y.model.blank, x.2) l _ _ _ (run.bounded ..) run.few
      (by have := Nat.mul_le_mul_right (cost sizes once asks) run.few; dsimp only at this ⊢; omega) (bare_sound _) rfl (by simp)
  have : stuckAt [] ≤ 1 / 2 ^ 250 := le_of_eq_of_le (congrArg (· At.stuck) (show @At.law ⟨[]⟩ = uniformRandomOracle from MeasureTheory.Measure.map_id)) endRule_rare.choose_spec.2.1
  refine (mul_le_mul_right this _).trans_eq ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]; simp; ring
/-- **Step C**: beside blank weights all safeguards may be blank. -/
theorem guards (le : q + b * cost sizes once asks ≤ N) : Below ((Y.program (Y.model.blank, x.2)).world (Y.tells x)) ((Y.program Y.blank).world (Y.tells x)) ⟨Y.takes, b, q, p⟩ (Y.copies * (2 * ε) + Y.masters / 2 ^ 248) := fun run E => by
  let md : Y.Maker := fun μ link _ => Y.model.make Y.trees Y.leaves link Y.model.blank μ
  let a₀ : RA (Commitment × Unit × Y.Stand) := (Y.program x).begin (Y.tells x)
  have := picked_le (good := good) two most small (first := (master Tail (Y.model.part false).anchor.2.leaves).bind fun μ => .done ((), μ, ⟨md, fun _ _ _ => ⟨good.model.asks .., fun _ => ⟨(good.model.avoids ..).1, fun _ => good.model.holds⟩⟩⟩)) (qb_done (master_still _) _) (by omega) run a₀ E
  extract_lets W at this
  suffices one : ∀ w, ((Y.program (Y.model.blank, w)).world (Y.tells x)).experiment run.scheduler run.adversary run.batchCount = W (Y.model.blank, w) by rw [blank, one, one]; exact this
  have same {l c c' t a a' D n v} (s : Y.Stand) (e : c = c') : ((Star.Layer.mk Y.Stand l c t).world a).steps run.scheduler D n v s = ((Star.Layer.mk Y.Stand l c' t).world a').steps run.scheduler D n v s := e ▸ steps_start ..
  refine fun w => (Ride.assoc ..).trans ((Ride.assoc ..).trans ((Ride.assoc ..).trans (Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun μ => ?_))))))
  exact same _ (batch_eq x (Y.model.blank, w)).symm
omit good two most small in
/-- The program's world with all copies of the weights made and shown at the start. -/
def earlyAt (x z : Y.Secrets) (any : Y.Print) : World RA (Y.facing (Unit × (Fin Y.size → Y.Print))) := let c U := layerAt x (Unit × (Fin Y.size → Y.Print)) (fun _ _ e => .done (wide any U e)) z
  (Star.Layer.mk (Y.Stand × (Fin Y.size → Y.Print)) (fun s => (c s.2).laid s.1) (fun s b => ((c s.2).batch s.1 b).bind fun y => .done (y.1, y.2, s.2)) fun s t a => ((c s.2).part s.1 t a).bind fun y => .done (y.1, y.2, s.2)).world
    ((master Tail (Y.model.part false).anchor.2.leaves).bind fun μ => (each (gen z.1 μ)).bind fun U => .done (default, ((), U), ((⟨μ, fun _ => none, [], fun _ => none, [], 0, fun _ => 0, []⟩, fun _ _ => none), []), U))
/-- **Step C**, with these copies shown. -/
theorem guardsEarly (le : Y.size * (4 * once.start + 7) + (q + b * cost sizes once asks) ≤ N) (any admits) : Below (earlyAt x (Y.model.blank, x.2) any) (earlyAt x Y.blank any) ⟨admits, b, q, p⟩ (Y.copies * (2 * ε) + Y.masters / 2 ^ 248) := fun run E => by
  let redo link (μ : Master Tail) (d : Y.model.Drawn × Salts) : RA Y.Print := ((filled (Y.model.part link)).salted.release [] ((Y.model.prover link Y.model.blank μ.1 d.1).salted (μ.onto d.2))).asExperimentStep.bind fun a => .done (d, a)
  let md (U : Fin Y.size → Y.Print) : Y.Maker := fun μ link e => if ∀ i, ((wide any U e).1.2 i).length = 32 then redo (Y.firsts none - 1 < e) μ (wide any U e).1 else Y.model.make Y.trees Y.leaves link Y.model.blank μ
  have fine U : (md U).Good once := fun μ link e => by
    simp only [md]; split; swap; · exact ⟨good.model.asks .., fun _ => ⟨(good.model.avoids ..).1, fun _ => good.model.holds⟩⟩
    refine ⟨qb_done (FewAlg.queryBound (Counted.mono (few_made (P := (filled (Y.model.part _)).salted) (a := once.start) (n := once.start) (good.model.plain _).1
      (fun y m => ((good.model.plain _).2.2.2 y m).2.2) [] fun _ v c _ _ _ => let ⟨_, _, w⟩ := good.model.neat _ Y.model.blank μ.1 (wide any U e).1.1; few_run ((w v).2 c).2.2 ..) (fun _ _ => trivial) (by omega) : Few _ _ Any)) _, fun h => ⟨(Avoids.step (good.model.only Keys.lets.1 _ (fun y u => (good.model.begins _ y u).1) _ _ _ _ _)).map _, fun a m => ?_⟩⟩
    rw [step_map, PMF.mem_support_pure_iff] at m; subst m; exact good.model.holdsAt _ _ _ _ ‹_›
  let a₀ : RA (Commitment × (Unit × (Fin Y.size → Y.Print)) × Y.Stand) := (earlyAt x x any).start.bind fun y => .done (y.1, y.2.1, y.2.2.1)
  have := picked_le (good := good) two most small (first := (master Tail (Y.model.part false).anchor.2.leaves).bind fun μ => (each (gen Y.model.blank μ)).bind fun U => .done (((), U), μ, ⟨md U, fine U⟩))
    (ManyProofsKit.qb_bind (master_still _) fun _ => qb_done (qb_each fun _ => good.model.asks _ _ _) _) (by omega) run a₀ E
  extract_lets W at this
  suffices one : ∀ w, VerifiableInference.Prob ((earlyAt x (Y.model.blank, w) any).experiment run.scheduler run.adversary run.batchCount) E = VerifiableInference.Prob (W (Y.model.blank, w)) E by rw [blank, one, one]; exact this
  refine fun w => MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · E) ?_
  simp only [W, World.experiment, bind, Ride.run_bind, World.steps_at]
  simp only [earlyAt, Star.Layer.world, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  refine congrArg _ (funext fun μ => bind_on fun U made => ?_)
  have redone link e (lt : e < Y.size) : (md U μ link e).run h = .pure (wide any U e) := by
    have m := mem_each made ⟨e, lt⟩; have long := (good.model.holds m).2.2.1
    obtain ⟨d, -, m⟩ := mem_bind m; rw [step_map, PMF.mem_support_pure_iff] at m
    simp only [md, wide, dif_pos lt, if_pos long, redo, step_map]; rw [m]
  refine mirrored_steps (W := ((layerAt x _ (md U) (Y.model.blank, w)).world a₀).at h) (W' := (earlyAt x (Y.model.blank, w) any).at h) (ψ := (·.1)) (ok := fun _ => True) (Inv := fun u => u.2 = U ∧ u.1.1.1.Sound none ∧ u.1.1.1.first = μ) (fun _ => rfl) ?_ ?_ ?_ (fun _ _ _ => trivial) _ _ _ _ ⟨rfl, bare_sound _, rfl⟩
  · rintro ⟨s, _⟩ y k; simp only [World.at, earlyAt, Star.Layer.world, run_ask]; exact .sure' rfl k
  · rintro ⟨s, _⟩ b - ⟨rfl, k, e⟩
    simp only [World.at, earlyAt, Star.Layer.world, layerBy, Ride.run_map]
    refine ⟨(PMF.map_comp ..).trans ((PMF.map_id _).trans ?_), fun _ m => let ⟨r, m, c⟩ := (PMF.mem_support_map_iff ..).1 m; have := always_at (Stand.turn_sound k) r m; c ▸ ⟨rfl, this.1, this.2.1.trans e⟩⟩
    have room := good.room none
    obtain ⟨⟨i, move⟩ | i, l⟩ := b <;> simp only [Stand.turn, Stand.model, cond] <;> split <;> try rfl
    · split; swap; · rfl
      cases move; swap; · rfl
      rename_i y _ _ site _ allows
      have := (k.1.links site allows y).2
      simp only [Ride.run_bind, show s.1.1.first = μ from e, redone true _ (show Y.firsts none + s.1.1.links < _ - 1 + 1 + _ by dsimp only at this; omega)]; rfl
    have lt : s.1.1.joined.length < Y.firsts none := by have := ((‹Y.Fits _›).2.1 none).1; simp at this; omega
    simp only [Ride.run_bind, show s.1.1.first = μ from e, redone false _ (show s.1.1.joined.length < _ - 1 + 1 + _ by omega)]; rfl
  rintro ⟨s, _⟩ t y ⟨rfl, k, e⟩
  simp only [World.at, earlyAt, Star.Layer.world, layerBy, Ride.run_map]
  exact ⟨(PMF.map_comp ..).trans (PMF.map_id _), fun _ m => let ⟨r, m, c⟩ := (PMF.mem_support_map_iff ..).1 m; have := always_at (Stand.part_sound (g := Y.ward good.some.1.some) k t y).2 r m; c ▸ ⟨rfl, this.1.1, this.2.2.2.trans e⟩⟩
end FlashProve.Compiler.Yard
