-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardBorn.lean: the program's turns with copies and drafts as parameters; the copies on one safeguard's master may be made ahead; steps under a table that grows. After KL/YardAhead. -/
import KL.YardAhead
import KL.YardNames
import KL.AfterFleet
import KL.KeysSeldom
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Prob Ride Counted Star Kits Keys Function
open RandomizedOracleAlgorithm (each)
open HashCore.ZK (lrun askL ovr)
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
namespace Star.At
variable {A B : Type}
abbrev chanceAt (l : Entries) (a : RA A) := @Chance ⟨l⟩ _ a
abbrev stuckAt (l : Entries) := @law ⟨l⟩ stuck
/-- What holds after a step, under each longer table, holds before it. -/
theorem after_step {P : A → Prop} {f g : A → RA B} {E c k N} (next : ∀ r l, P r → l.length ≤ N → chanceAt l (f r) E ≤ chanceAt l (g r) E + (c + k * stuckAt l)) :
    ∀ (a : RA A) n l, a.QueryBound n → a.Always P → l.length + n ≤ N → chanceAt l (a.bind f) E ≤ chanceAt l (a.bind g) E + (c + k * stuckAt l)
  | .done _, _, _, _, u, le => next _ _ u (le_self_add.trans le)
  | .query .., 0, _, b, _, _ => b.elim
  | .sample _ a, n, l, b, u, le => by
    have ih i := after_step next (a i) n l (by cases n <;> exact b i) (u i) le
    simp only [chanceAt, @prob_eq_lrun ⟨l⟩] at ih ⊢
    exact (event_bind ..).trans_le ((expect_more fun i _ => ih i).trans_eq (congrArg (· + _) (event_bind ..).symm))
  | .query y a, n + 1, l, b, u, le => by
    have meas := endRule_rare.choose_spec.1
    have mean l : stuckAt l = ∫⁻ h, stuck.indicator (1 : Hash → ℝ≥0∞) (ovr (l.lookup ·) h) ∂uniformRandomOracle := (MeasureTheory.lintegral_indicator_one meas).symm.trans (MeasureTheory.lintegral_map (measurable_one.indicator meas) (HashCore.ZK.measurable_ovr _))
    have more z (m : z ∈ (askL (l.lookup ·) y).support) : z.2 = (((y, z.1) :: l).lookup ·) := funext fun x => by
      unfold askL at m; split at m <;> rename_i u
      · cases (PMF.mem_support_pure_iff ..).1 m; by_cases c : x = y; exacts [by simpa [c] using u, by simp [List.lookup_cons, beq_false_of_ne c]]
      · obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; by_cases c : x = y; exacts [by simp [c], by simp [List.lookup_cons, c, beq_false_of_ne c]]
    have same := After.anew (measurable_one.indicator meas) (.query y .done) (l.lookup ·)
    erw [expect_bind, Twin2.AtStart.answer_eq] at same
    have ih d := after_step next (a d) n ((y, d) :: l) (b d) (u d) (by simp; omega)
    simp only [chanceAt, @prob_eq_lrun ⟨_⟩, mean] at ih ⊢
    refine (event_bind ..).trans_le ((expect_mono_support _ fun z m => (congrArg (fun T => eventProbability (lrun ((a z.1).bind f) T) E) (more z m)).trans_le (ih z.1)).trans_eq ?_)
    rw [expect_add, expect_add, expect_const]
    refine congrArg₂ _ (Eq.symm ((event_bind ..).trans ((expect_mono_support _ fun z m => by rw [more z m]; rfl).antisymm (expect_mono_support _ fun z m => by rw [more z m]; rfl)))) (congrArg _ ?_)
    erw [← same]
    simp only [expect, mul_left_comm _ k, ENNReal.tsum_mul_left]
    exact congrArg _ ((expect_mono_support _ fun z m => by rw [← more z m]; exact (expect_pure ..).ge).antisymm (expect_mono_support _ fun z m => by rw [← more z m]; exact (expect_pure ..).le))
theorem always_bind {P : B → Prop} {f : A → RA B} (k : ∀ r, (f r).Always P) : ∀ a : RA A, (a.bind f).Always P
  | .done r => k r
  | .query _ a | .sample _ a => fun d => always_bind k (a d)
end Star.At
namespace Yard
open Star.At (always_bind)
variable {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail} {h : Hash}
variable (Y) in
abbrev Drafts (i : Y.Site) : Type := List (Draft (Y.keys i).Outcome × Option (List Bytes))
variable (Y) in
abbrev Stand : Type := (Y.Ground Y.Drafts × (ℕ → VerifiableInference.Table)) × List (Option (List Report))
variable (Y) in
abbrev facing (P : Type) : Interface := { Y.face with Published := P }
variable (Y) in
/-- How copies of the weights are made: by master, kind and number. -/
abbrev Maker : Type := Master Tail → Bool → ℕ → RA Y.Print
def Stand.model (s : Y.Stand) (md : Y.Maker) (link : Bool) : RA Y.Print := md s.1.1.first link (bif link then Y.firsts none + s.1.1.links else s.1.1.joined.length)
variable (x : Y.Secrets) (s : Y.Stand) (b : Batch Y.face.Mode)
/-- The end of a turn without a batch. -/
def Stand.shows (file : Y.face.BatchFile) (σ : Y.Ground Y.Drafts) : Shown Y.face × Y.Stand := ((b.mode, file, b.corrupted.zipIdx.map fun member => (member.1, none)), (σ, s.1.2), s.2 ++ [(Y.tells x b).2])
def Stand.fits (i) (turns : List Served) (y : (Y.keys i).Kept) (own : Y.Drafts i) (m : (Y.desk i).Mode) (d : Draft (Y.keys i).Outcome) : Shown Y.face × Y.Stand := let u := (Y.keys i).fitting (s.1.2 (s.1.1.copy i), own) ⟨0, m⟩ d b.corrupted ((Y.tells x b).1.getD default)
  ((b.mode, .inl (some (.inl u.1)), b.corrupted.zipIdx.map fun member => (member.1, some (u.2.1 member.2))), (s.1.1.serving i turns y u.2.2.2 own.length, update s.1.2 (s.1.1.copy i) u.2.2.1), s.2 ++ [(Y.tells x b).2])
variable (mk : ∀ i, Bool → Master Tail → RA (Y.keys i).Kept) (draft : ∀ i, (Y.keys i).Kept → (Y.desk i).Mode → RA (Draft (Y.keys i).Outcome))
/-- A turn of the program's world. -/
def Stand.turn : RA (Shown Y.face × Y.Stand) := let σ := s.1.1; match b.mode with
  | .inr i => if Y.Fits (σ.joined ++ [i]) then ((σ.late (Y.ward i)).elim (master Tail ((Y.guard (Y.ward i)).part false).anchor.2.leaves) .done).bind fun ν => (mk i false ν).bind fun y =>
      .done (s.shows x b (.inr (some (y.2.1.2.commitment, files Y y))) (σ.joining i ν y [])) else .done (s.shows x b (.inr none) σ.passing)
  | .inl ⟨i, move⟩ => match σ.site i, σ.late (Y.ward i) with
    | some (turns, y, own), some ν => if (Y.budget i).Allows turns move then match move with
        | none => (mk i true ν).bind fun y' => .done (s.shows x b (.inl (some (.inr (files Y y')))) (σ.linking i turns y' own))
        | some m => (draft i y m).bind fun d => .done (s.fits x b i turns y own m d)
      else .done (s.shows x b (.inl none) (σ.refusing i turns y own))
    | _, _ => .done (s.shows x b (.inl none) σ.passing)
def Stand.part : ℕ → Unit → RA (Option Y.face.Part × Y.Stand) := ((Y.program x).layer (Y.tells x)).part s
def layerBy (P : Type) (mk : Y.Stand → ∀ i, Bool → Master Tail → RA (Y.keys i).Kept) (z : Y.Secrets) : Star.Layer (Y.facing P) :=
  ⟨Y.Stand, fun s => (Y.program x).laid s.1, fun s b => s.turn x b (mk s) fun i y m => (Y.keys i).draft (Y.at' z i) y ⟨0, m⟩, Stand.part x⟩
abbrev layerAt (P : Type) (md : Y.Maker) (z : Y.Secrets) := layerBy x P (fun s i link ν => (s.model md link).bind (besides z.2 i link ν)) z
theorem batch_eq (z) : ((Y.program z).layer (Y.tells x)).batch = (layerAt x Unit (fun μ link _ => Y.model.make Y.trees Y.leaves link z.1 μ) z).batch := by
  refine funext₂ fun s ⟨move, l⟩ => ?_
  obtain ⟨i, move⟩ | i := move <;> simp only [Program.layer, layerBy, program, Ground.turn, Stand.turn, copiesOn]
  · rcases s.1.1.site i with _ | ⟨t, y, o⟩; · rfl
    rcases s.1.1.late _ with _ | ν; · rfl
    dsimp only; split; swap; · rfl
    cases move <;> simp only [Ride.assoc, besides] <;> rfl
  split; swap; · rfl
  simp only [Ride.assoc, besides]; rfl
variable {s} in
theorem Stand.part_eq (t a) : (∀ s' : Y.Stand, s'.1.1.who = s.1.1.who → s'.2 = s.2 → (∀ i, (s'.1.1.site i).isSome = (s.1.1.site i).isSome) → s'.part x t a = .done (none, s')) ∨ ∃ i turns y own number reports, s.1.1.site i = some (turns, y, own) ∧
    ∀ (s' : Y.Stand) y', s'.1.1.who = s.1.1.who → s'.2 = s.2 → s'.1.1.site i = some (turns, y', own) → s'.part x t a = ((Y.keys i).opening (s'.1.2 (s'.1.1.upon.getD t 0), own) number reports).bind fun u =>
      .done (u.1, ({ s'.1.1 with site := update s'.1.1.site i (some (turns, y', u.2.2)) }, update s'.1.2 (s'.1.1.upon.getD t 0) u.2.1), s'.2) := by
  simp only [Stand.part, Program.layer, program]
  rcases u : s.2[t]? with _ | _ | reports
  · exact .inl fun s' _ e _ => by rw [e, u]; rfl
  · exact .inl fun s' _ e _ => by rw [e, u, ← e]; cases s'.1.1.who[t]?.join <;> rfl
  rcases v : s.1.1.who[t]?.join with _ | ⟨i, number⟩; · exact .inl fun s' c e _ => by rw [e, u, c, v, ← e]; rfl
  rcases w : s.1.1.site i with _ | ⟨turns, y, own⟩
  · exact .inl fun s' c e k => by rw [e, u, c, v, ← e]; simp only [Option.elim, Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 ((k i).trans (w ▸ rfl)))]; rfl
  exact .inr ⟨i, _, _, _, number, reports, w, fun s' y' c e k => by rw [e, u, c, v, ← e]; simp only [Option.elim, k, Ride.assoc]; rfl⟩
variable (σ : Y.Ground Y.Drafts) (g : Y.Guard)
/-- The sites fit, and the masters of their safeguards are there; that of g may be there ahead. -/
def Ground.Sound (ahead : Option Y.Guard) : Prop := σ.Sane ∧ Y.Fits σ.joined ∧ ∀ j, (σ.late j).isSome ↔ j ∈ σ.joined.map Y.ward ∨ j ∈ ahead
def Ground.own : List Y.Site := σ.joined.filter fun i => ∀ j ∈ some g, Y.ward i = j
/-- The number of the next copy on the master of g. -/
def Ground.next (link : Bool) : ℕ := bif link then Y.firsts (some g) + ((σ.own g).map σ.linksOf).sum else (σ.own g).length
def Ground.spent (e : ℕ) : Prop := e < σ.next g false ∨ Y.firsts (some g) ≤ e ∧ e < σ.next g true
variable (Y) in
abbrev room : ℕ := Y.firsts (some g) - 1 + 1 + Y.links (some g)
variable {σ g} {ahead : Option Y.Guard}
theorem Ground.next_same {σ' : Y.Ground Y.Drafts} (a : σ'.joined = σ.joined) (c : ∀ i, (σ'.site i).map (·.1.count .link) = (σ.site i).map (·.1.count .link)) : σ'.next g = σ.next g := by
  unfold next own linksOf; simp only [a, c]
namespace Ground.Sound
variable (k : σ.Sound ahead)
include k
theorem same {σ' : Y.Ground Y.Drafts} (a : σ'.joined = σ.joined) (b : σ'.links = σ.links) (l : ∀ j, (σ'.late j).isSome = (σ.late j).isSome) (c : ∀ i, (σ'.site i).map (·.1.count .link) = (σ.site i).map (·.1.count .link)) :
    σ'.Sound ahead ∧ σ'.next g = σ.next g := ⟨⟨k.1.same a b c, a ▸ k.2.1, fun j => by rw [l, a]; exact k.2.2 j⟩, next_same a c⟩
theorem turned {i turns y own} (e : σ.site i = some (turns, y, own)) (y' own') : let Same (σ' : Y.Ground Y.Drafts) := σ'.Sound ahead ∧ σ'.next g = σ.next g; Same (σ.refusing i turns y' own') ∧ ∀ n, Same (σ.serving i turns y' own' n) :=
  ⟨k.same rfl rfl (fun _ => rfl) (k.1.kept (s := .refused) e nofun _ _), fun _ => k.same rfl rfl (fun _ => rfl) (k.1.kept (s := .batch) e nofun _ _)⟩
theorem few : σ.next g false ≤ Y.firsts (some g) := (k.2.1.2.1 (some g)).1
theorem joins {i} (fits : Y.Fits (σ.joined ++ [i])) (ν y) : let σ' := σ.joining i ν y []; σ'.Sound ahead ∧ σ.site i = none ∧ σ'.next g true = σ.next g true ∧ σ'.next g false = σ.next g false + if Y.ward i = g then 1 else 0 := by
  obtain ⟨a, -, new⟩ := k.1.joins fits ν y []
  have old j (m : j ∈ σ.own g) : (σ.joining i ν y []).linksOf j = σ.linksOf j := by simp only [linksOf, joining, update_of_ne (show j ≠ i by rintro rfl; exact new (List.mem_of_mem_filter m))]
  have more : (σ.joining i ν y []).own g = σ.own g ++ if Y.ward i = g then [i] else [] := by simp only [own, joining, List.filter_append]; split <;> simp [*]
  refine ⟨⟨a, fits, fun j => ?_⟩, Option.not_isSome_iff_eq_none.1 (mt (k.1.2.1 i).1.1 new), ?_, ?_⟩
  · by_cases c : j = Y.ward i; exacts [by simp [joining, c], by simpa [joining, c] using k.2.2 j]
  · simp only [next, cond, more, List.map_append, List.sum_append, List.map_congr_left old]; split <;> simp [linksOf, joining]
  · simp only [next, cond, more, List.length_append]; split <;> rfl
theorem links {i turns y own} (e : σ.site i = some (turns, y, own)) (a : turns.count .link < (Y.budget i).links) (y') : let σ' := σ.linking i turns y' own
    σ'.Sound ahead ∧ σ'.next g false = σ.next g false ∧ (σ'.next g true = σ.next g true + if Y.ward i = g then 1 else 0) ∧ σ'.next g true ≤ Y.firsts (some g) + Y.links (some g) := by
  have sane := (k.1.links e a y').1
  have mem : i ∈ σ.joined := (k.1.2.1 i).1.1 (by rw [e]; rfl)
  have now j : (σ.linking i turns y' own).linksOf j = σ.linksOf j + if j = i then 1 else 0 := by by_cases c : j = i; exacts [by subst c; simp [linksOf, linking, e], by simp [linksOf, linking, c]]
  refine ⟨⟨sane, k.2⟩, rfl, ?_, Nat.add_le_add_left ((List.sum_le_sum fun j _ => (sane.2.1 j).2).trans (k.2.1.2.1 (some g)).2) _⟩
  have count (l : List Y.Site) : (l.map fun j => if j = i then 1 else 0).sum = l.count i := by induction l with | nil => rfl | cons j l ih => by_cases c : j = i <;> simp [c, ih, add_comm]
  simp only [next, cond, funext now, List.sum_map_add, count, Nat.add_assoc]; congr 2
  split; exacts [List.count_eq_one_of_mem (k.1.1.1.filter _) (List.mem_filter.2 ⟨mem, by simpa⟩), List.count_eq_zero_of_not_mem fun m => ‹¬_› (by simpa using (List.mem_filter.1 m).2)]
end Ground.Sound
variable {x s b mk draft}
/-- A turn keeps the counts; a site joins only at a turn that names it. -/
theorem Stand.turn_sound (k : s.1.1.Sound ahead) : (s.turn x b mk draft).Always fun r => let σ := r.2.1.1; σ.Sound ahead ∧ σ.first = s.1.1.first ∧
    ((σ.joined = s.1.1.joined ∧ ¬∃ i, b.mode = .inr i ∧ Y.Fits (s.1.1.joined ++ [i])) ∨ ∃ i, b.mode = .inr i ∧ σ.joined = s.1.1.joined ++ [i]) := by
  have pass : s.1.1.passing.Sound ahead := k
  obtain ⟨⟨i, move⟩ | i, l⟩ := b <;> simp only [Stand.turn]
  · split; swap; · exact ⟨pass, rfl, .inl ⟨rfl, nofun⟩⟩
    rename_i turns y own ν e _
    split; swap; · exact ⟨(k.turned (g := Y.ward i) e _ _).1.1, rfl, .inl ⟨rfl, nofun⟩⟩
    cases move
    exacts [always_bind (fun _ => by exact ⟨(k.links (g := Y.ward i) e ‹_› _).1, rfl, .inl ⟨rfl, nofun⟩⟩) _, always_bind (fun _ => by exact ⟨((k.turned (g := Y.ward i) e _ _).2 _).1, rfl, .inl ⟨rfl, nofun⟩⟩) _]
  split; exacts [always_bind (fun _ => always_bind (fun _ => by exact ⟨(k.joins (g := Y.ward i) ‹_› ..).1, rfl, .inr ⟨i, rfl, rfl⟩⟩) _) _, ⟨pass, rfl, .inl ⟨rfl, by rintro ⟨_, ⟨⟩, _⟩; contradiction⟩⟩]
theorem Stand.part_sound (k : s.1.1.Sound ahead) (t a) : (s.part x t a).QueryBound 0 ∧ (s.part x t a).Always fun r => let σ := r.2.1.1; (σ.Sound ahead ∧ σ.next g = s.1.1.next g) ∧ σ.joined = s.1.1.joined ∧ σ.late = s.1.1.late ∧ σ.first = s.1.1.first := by
  obtain e | ⟨i, turns, y, own, n, l, e, u⟩ := Stand.part_eq (s := s) x t a
  · rw [e s rfl rfl fun _ => rfl]; exact ⟨trivial, ⟨k, rfl⟩, rfl, rfl, rfl⟩
  rw [u s y rfl rfl e]
  exact ⟨qb_done (Guard.opening_quiet ..) _, always_bind (fun _ => by exact ⟨k.same rfl rfl (fun _ => rfl) fun j => by by_cases c : j = i; exacts [by subst c; simp [e], by simp [c]], rfl, rfl, rfl⟩) _⟩
variable (Y g) in
abbrev Copy : Type := ((Y.guard g).store false).Made
variable {P : Type} (md : Y.Maker) (z : Y.Secrets) (g)
/-- Copies, with those on the master of g from a list, by number and the statement of the weights' copy. -/
def copiesBy (v : ℕ → Bytes → Y.Copy g) (s : Y.Stand) (i : Y.Site) (link : Bool) (ν : Master Tail) : RA (Y.keys i).Kept := if e : g = Y.ward i then
  (s.model md link).bind fun a => (said (Y.model.whole false).indexLength (posted a.2)).asExperimentStep.bind fun M => (drawString (Y.pieces i)).asExperimentStep.bind fun u => .done (u, a, fun _ => (e ▸ v (s.1.1.next g link) M : Y.Copy (Y.ward i)))
  else (s.model md link).bind (besides z.2 i link ν)
variable (ν : Master Tail) (any : Y.Copy g)
def copyAt (e : Fin (Y.room g)) : RA (Y.Copy g) := (Y.guard g).make Y.trees Y.leaves (Y.firsts (some g) - 1 < e.1) (z.2 g) ν
def allOf (U : Fin (Y.room g) → Y.Copy g) (e : ℕ) : Y.Copy g := if lt : e < Y.room g then U ⟨e, lt⟩ else any
variable (x P) in
abbrev eager (U : Fin (Y.room g) → Y.Copy g) := layerBy x P (copiesBy g md z fun e _ => allOf g any U e) z
/-- **The copies on one master may be made ahead.** -/
theorem made_ahead (room : 0 < Y.firsts (some g)) (a sched D n v) (k : s.1.1.Sound (some g)) (late : s.1.1.late g = some ν) (new : g ∉ s.1.1.joined.map Y.ward) : (((layerAt x P md z).world a).steps sched D n v s).run h =
    ((each (copyAt g z ν)).run h).bind fun U => (((eager x g P md z any U).world a).steps sched D n v s).run h := by
  let Ω := Y.Stand × (Fin (Y.room g) → Y.Copy g)
  let W : World PMF (Y.facing P) := ⟨Ω, .pure (default, v.published, s, fun _ => any), (((layerAt x P md z).world a).at h).draw, fun u y => ((((layerAt x P md z).world a).query u.1 y).run h).map fun r => (r.1, r.2, u.2),
    fun u b => (((eager x g P md z any u.2).batch u.1 b).run h).map fun r => (r.1, r.2, u.2), fun u t y => ((u.1.part x t y).run h).map fun r => (r.1, r.2, u.2)⟩
  let rest (σ : Y.Ground Y.Drafts) (T : Fin (Y.room g) → Y.Copy g) := Spokes.fill h (fun e => if σ.spent g e then some (T e) else none) (copyAt g z ν)
  let Φ (u : Ω) : PMF Ω := (rest u.1.1.1 u.2).map (u.1, ·)
  let Inv (u : Ω) := u.1.1.1.Sound (some g) ∧ u.1.1.1.late g = some ν
  have still {A : Type} (u : Ω) (p : PMF (A × Y.Stand)) (same : ∀ r ∈ p.support, (r.2.1.1.Sound (some g) ∧ r.2.1.1.next g = u.1.1.1.next g) ∧ r.2.1.1.late g = some ν) {q} (e : ∀ U, q (u.1, U) = p.map fun r => (r.1, r.2, U)) : Spread (·.1) Φ Inv u p q := by
    refine ⟨p.map fun r => (r.1, r.2, u.2), by exact Eq.symm ((PMF.map_comp ..).trans (PMF.map_id _)), ?_, fun _ m => let ⟨r, m, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ ⟨(same r m).1.1, (same r m).2⟩⟩
    simp only [Φ, PMF.bind_map, comp_def, e, PMF.map_comp]
    exact (PMF.bind_comm ..).trans (bind_on fun r m => by
      rw [show rest r.2.1.1 = rest u.1.1.1 by simp only [rest, show r.2.1.1.spent g = u.1.1.1.spent g by unfold Ground.spent; rw [(same r m).1.2]]]; rfl)
  have fresh (u : Ω) i link (e : g = Y.ward i) (lt : u.1.1.1.next g link < Y.room g) (kind : decide (Y.firsts (some g) - 1 < u.1.1.1.next g link) = link) (free : ¬u.1.1.1.spent g (u.1.1.1.next g link)) (f : (Y.keys i).Kept → Shown Y.face × Y.Stand)
      (same : ∀ y, ((f y).2.1.1.Sound (some g) ∧ (f y).2.1.1.late g = some ν) ∧ ∀ j, (f y).2.1.1.spent g j ↔ j = u.1.1.1.next g link ∨ u.1.1.1.spent g j) {q}
      (v : ∀ U, q (u.1, U) = (((copiesBy g md z (fun e _ => allOf g any U e) u.1 i link ν).bind fun y => .done (f y)).run h).map fun r => (r.1, r.2, U)) :
      Spread (·.1) Φ Inv u ((((u.1.model md link).bind (besides z.2 i link ν)).bind fun y => .done (f y)).run h) q := by
    subst e
    refine ⟨(((u.1.model md link).bind (besides z.2 i link ν)).run h).map fun y => ((f y).1, (f y).2, update u.2 ⟨_, lt⟩ (y.2.2 0)), (Ride.run_map ..).trans (Eq.symm (PMF.map_comp ..)), ?_, fun _ m => let ⟨y, _, e⟩ := (PMF.mem_support_map_iff ..).1 m; e ▸ (same y).1⟩
    simp only [Φ, PMF.bind_map, comp_def, v, PMF.map_comp, copiesBy, besides, dif_pos, allOf, dif_pos lt, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
    refine (PMF.bind_comm ..).trans (congrArg _ (funext fun c => ?_))
    refine (Spokes.lazily_fill (α := fun _ => Y.Copy _) _ _ ⟨_, lt⟩ fun y U => PMF.pure (let w := f (_, c, fun _ => y); (w.1, w.2, U))).trans ?_
    rw [lazily, Ride.run_map, PMF.bind_map, if_neg free, Option.elim, copyAt, kind]
    refine congrArg _ (funext fun y => congrArg (fun o => (Spokes.fill h o (copyAt _ z ν)).map fun U => let w := f (_, c, fun _ => y); (w.1, w.2, U)) (funext fun j => ?_))
    by_cases c : j = ⟨_, lt⟩; exacts [by subst c; simp [(same _).2], by simp [(same _).2, c, show j.1 ≠ _ from fun e => c (Fin.ext e)]]
  rw [World.steps_at]
  refine (spread_steps (W := ((layerAt x P md z).world a).at h) (W' := W) (ψ := (·.1)) (Φ := Φ) (Inv := Inv) (fun _ => rfl) (fun u y i => still u _ (fun r m => ?_) fun _ => rfl) (fun u b ⟨k, late⟩ => ?_)
    (fun u t y i => still u _ (fun r m => (always_at (Stand.part_sound i.1 t y).2 r m).imp_right fun e => (congrFun e.2.1 g).trans i.2) fun _ => rfl) D n v (s, fun _ => any) ⟨k, late⟩).trans ?_
  · cases (PMF.mem_support_pure_iff ..).1 (run_ask .. ▸ show r ∈ ((ask _ y u.1).run h).support from m); exact ⟨⟨i.1, rfl⟩, i.2⟩
  · have few := k.few (g := g)
    have sure r (same : (r.2.1.1.Sound (some g) ∧ r.2.1.1.next g = u.1.1.1.next g) ∧ r.2.1.1.late g = some ν) : ∀ r' ∈ ((.done r : RA (Shown Y.face × Y.Stand)).run h).support, (r'.2.1.1.Sound (some g) ∧ r'.2.1.1.next g = u.1.1.1.next g) ∧ r'.2.1.1.late g = some ν :=
      fun _ m => (PMF.mem_support_pure_iff ..).1 m ▸ same
    obtain ⟨⟨i, move⟩ | i, l⟩ := b <;> simp only [W, World.at, Star.Layer.world, layerBy, Stand.turn]
    · rcases e : u.1.1.1.site i with _ | ⟨turns, y, own⟩; · exact still u _ (sure _ ⟨⟨k, rfl⟩, late⟩) fun _ => by simp only [e]
      rcases e' : u.1.1.1.late (Y.ward i) with _ | μ; · exact still u _ (sure _ ⟨⟨k, rfl⟩, late⟩) fun _ => by simp only [e, e']
      dsimp only
      split; swap; · exact still u _ (sure _ ⟨(k.turned e _ _).1, late⟩) fun _ => by simp only [e, e', if_neg ‹_›]
      rename_i allows
      obtain _ | m := move; swap
      · exact still u _ (fun _ m => let ⟨_, _, c⟩ := mem_map_run m; c ▸ ⟨(k.turned e _ _).2 _, late⟩) fun _ => by simp only [e, e', if_pos allows]
      have l y' := k.links (g := g) e allows y'
      by_cases c : g = Y.ward i
      · obtain rfl : μ = ν := Option.some.inj (e'.symm.trans (c ▸ late))
        simp only [if_pos c.symm] at l; have := l y
        have up : Y.firsts (some g) ≤ u.1.1.1.next g true := Nat.le_add_right ..
        exact fresh u i true c (by show _ < _ - 1 + 1 + _; omega) (decide_eq_true (by omega)) (by unfold Ground.spent; omega) _ (fun y' => ⟨⟨(l y').1, late⟩, fun j => by
          have := l y'; simp only [Ground.spent, Stand.shows]; omega⟩) fun _ => by simp only [e, e', if_pos allows]
      · simp only [if_neg (Ne.symm c)] at l
        exact still u _ (fun _ m => let ⟨y', _, c⟩ := mem_map_run m; c ▸ ⟨⟨(l y').1, funext fun | false => (l y').2.1 | true => (l y').2.2.1⟩, late⟩) fun _ => by simp only [e, e', if_pos allows, copiesBy, dif_neg c]
    split; swap; · exact still u _ (sure _ ⟨⟨k, rfl⟩, late⟩) fun _ => by simp only [if_neg ‹_›]
    rename_i fits
    have j μ y := k.joins (g := g) fits μ y
    by_cases c : g = Y.ward i
    · have e' : u.1.1.1.late (Y.ward i) = some ν := c ▸ late
      simp only [if_pos c.symm] at j
      have lt : u.1.1.1.next g false < Y.firsts (some g) := by have := (fits.2.1 (some g)).1; simp [List.filter_append, c.symm] at this; simpa [Ground.next, Ground.own] using this
      rw [e']
      exact fresh u i false c (by show _ < _ - 1 + 1 + _; omega) (decide_eq_false (by omega)) (by unfold Ground.spent; omega) _ (fun y => ⟨⟨(j ν y).1, by simp [Stand.shows, Ground.joining, c]⟩, fun _ => by
        have := j ν y; simp only [Ground.spent, Stand.shows]; omega⟩) fun _ => by simp only [e', if_pos fits]; rfl
    simp only [if_neg (Ne.symm c)] at j
    refine still u _ (fun _ m => ?_) fun _ => by simp only [if_pos fits, copiesBy, dif_neg c]
    obtain ⟨μ, -, m⟩ := mem_bind m; obtain ⟨y, -, rfl⟩ := mem_map_run m
    exact ⟨⟨(j μ y).1, funext fun | false => (j μ y).2.2.2 | true => (j μ y).2.2.1⟩, (update_of_ne c ..).trans late⟩
  have none : s.1.1.own g = [] := List.filter_eq_nil_iff.2 fun i m c => new (List.mem_map.2 ⟨i, m, by simpa using c⟩)
  simp only [Φ, rest, PMF.bind_map, Ground.spent, Ground.next, none, cond, List.length_nil, List.map_nil, List.sum_nil, Nat.not_lt_zero, false_or, add_zero, show ∀ a e : ℕ, ¬(a ≤ e ∧ e < a) by omega, if_false]
  refine congrArg _ (funext fun U => Eq.symm ((World.steps_at ..).trans (Eq.symm ?_)))
  have keep {A : Type} {T} (e : T = U) (p : PMF (A × Y.Stand)) : Mirrors (·.1) (·.2 = U) (p.map fun r => (r.1, r.2, T)) p := ⟨(PMF.map_comp ..).trans (PMF.map_id _), fun _ m => let ⟨_, _, c⟩ := (PMF.mem_support_map_iff ..).1 m; c ▸ e⟩
  exact mirrored_steps (W := ((eager x g P md z any U).world a).at h) (W' := W) (ψ := (·.1)) (Inv := (·.2 = U)) (ok := fun _ => True) (fun _ => rfl) (fun u y e => keep e _)
    (fun u b _ e => by subst e; exact keep rfl _) (fun u t y e => keep e _) (fun _ _ _ => trivial) D n v (s, U) rfl
end Yard
end FlashProve.Compiler
