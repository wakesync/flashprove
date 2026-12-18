-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardRow.lean: the kits of KL/YardToy as a row of copies with one list of turns. -/
import KL.YardToy
import KL.KeysGuard
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Counted Star Kits Keys Function
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
variable {V Report Tail : Type}
namespace Keys
section
variable {I J : Interface}
/-- Below without error, at each hash function. -/
def Each (W W' : World RA I) (limits : Limits I.Mode) : Prop := ∀ (run : Run I limits) h E, eventProbability ((W.experiment run.scheduler run.adversary run.batchCount).run h) E ≤ eventProbability ((W'.experiment run.scheduler run.adversary run.batchCount).run h) E + 0
theorem Each.of_along {W W' : World RA I} {limits : Limits I.Mode} (k : ∀ h, ∃ R, Along (W.at h) (W'.at h) (fun b => limits.admits b.mode (b.members.map (·.1))) R ∧ ∀ n ≤ limits.batches,
    Lift (W.start.run h) (W'.start.run h) (fun c a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ R n limits.queries c a.2.2 b.2.2) 0) : Each W W' limits := fun run h E => by
  obtain ⟨R, a, b⟩ := k h
  rw [World.experiment_at, World.experiment_at]; exact a.experiment run (b _ run.few) E
theorem Each.below {W W' : World RA I} {limits} (k : Each W W' limits) : Below W W' limits 0 := fun run E => prob_le fun h => k run h E
theorem Each.belowAt [Star.At.Given] {W W' : World RA I} {limits} (k : Each W W' limits) : Star.At.Below W W' limits 0 := fun run E => (MeasureTheory.lintegral_mono fun h => (k run h E).trans_eq (add_zero _)).trans le_self_add
variable (ρ : Renaming I J) {limits : Limits J.Mode} {X Y X' Y' : Type}
theorem Renaming.nearAt [Star.At.Given] {W W' : World RA I} {admits admits' b q p ε} (near : W.NearAt W' ⟨admits, b, q, p⟩ ε) (fits : ∀ m l, admits' m l → admits (ρ.mode m) l) : Star.At.Below (ρ.world W) (ρ.world W') ⟨admits', b, q, p⟩ ε := fun run E => by
  have out (W) : (W.start.bind fun s => (ρ.tree run.scheduler (run.adversary s.1 (ρ.published s.1 s.2.1)) run.batchCount { commitment := s.1, published := ρ.published s.1 s.2.1 }).out W run.batchCount s.2.2) =
      (ρ.world W).experiment run.scheduler run.adversary run.batchCount := (congrArg _ (funext fun s => ρ.tree_out ..)).trans (by symm; exact Ride.assoc ..)
  rw [← out, ← out]
  exact Star.At.tree_near near (fun c x => ρ.tree run.scheduler (run.adversary c (ρ.published c x)) run.batchCount { commitment := c, published := ρ.published c x }) run.few
    (fun c x => ρ.tree_ok _ (fun v b m => fits _ _ (run.fits v b m)) _ _ _ _ _ _ (run.bounded ..)) E
theorem services_each {s : Service J} {s' : Service I} (R : Hash → ℕ → s.State → s'.State → Prop)
    (start : ∀ h, ∀ i ≤ limits.batches, Lift (s.start.run h) (s'.start.run h) (fun c u v => u.1 = v.1 ∧ u.2.1 = ρ.published v.1 v.2.1 ∧ R h i u.2.2 v.2.2 ∧ c = 0) 0)
    (batch : ∀ h i σ σ' m l, R h (i + 1) σ σ' → Lift ((s.batch σ m l).run h) ((s'.batch σ' (ρ.mode m) l).run h) (fun c u v => u.1 = ρ.file v.1 ∧ u.2.1 = ρ.package ∘ v.2.1 ∧ R h i u.2.2 v.2.2 ∧ c = 0) 0)
    (part : ∀ h i σ σ' t a, R h i σ σ' → Lift ((s.part σ t a).run h) ((s'.part σ' t (ρ.ask a)).run h) (fun c u v => u.1 = v.1.map ρ.part ∧ R h i u.2 v.2 ∧ c = 0) 0) : Each s.world (ρ.world s'.world) limits := .of_along fun h => by
  refine ⟨fun i _ c σ σ' => R h i σ σ' ∧ c = 0, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun i le => .of (PMF.bind_pure _).symm (Ride.run_bind ..) ((start h i le).bind fun _ _ _ e => .pure e)⟩
  · rintro _ _ _ _ _ _ ⟨r, rfl⟩; exact .pure ⟨rfl, r, rfl⟩
  · rintro _ _ _ _ _ b - ⟨r, rfl⟩
    refine .of (Ride.run_bind ..) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) ((batch _ _ _ _ _ _ r).bind ?_)
    rintro _ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟨⟩, ⟨⟩, e⟩
    exact .pure ⟨Prod.ext rfl (Prod.ext rfl (by symm; exact List.map_map)), e⟩
  · rintro _ _ _ _ _ _ _ ⟨r, rfl⟩
    exact .of (PMF.bind_pure _).symm (Ride.run_bind ..) ((part _ _ _ _ _ _ r).bind fun _ _ _ e => .pure e)
theorem programs_each {P : Program I X Y} {P' : Program J X' Y'} {told told'} (f : X' → X) (f' : Y' → Y) (tells : ∀ b : Batch J.Mode, told ⟨ρ.mode b.mode, b.members⟩ = Prod.map f f' (told' b)) (R : Hash → ℕ → P.State → P'.State → Prop)
    (laid : ∀ h i σ σ', R h i σ σ' → P.laid σ = P'.laid σ')
    (start : ∀ h, ∀ i ≤ limits.batches, Lift (P.start.run h) (P'.start.run h) (fun c v u => v.1 = u.1 ∧ ρ.published v.1 v.2.1 = u.2.1 ∧ R h i v.2.2 u.2.2 ∧ c = 0) 0)
    (batch : ∀ h i σ σ' m l a, R h (i + 1) σ σ' → Lift ((P.batch σ (ρ.mode m) l (f a)).run h) ((P'.batch σ' m l a).run h) (fun c v u => ρ.file v.1 = u.1 ∧ ρ.package ∘ v.2.1 = u.2.1 ∧ R h i v.2.2 u.2.2 ∧ c = 0) 0)
    (part : ∀ h i σ σ' t a y, R h i σ σ' → Lift ((P.part σ t (ρ.ask a) (f' y)).run h) ((P'.part σ' t a y).run h) (fun c v u => v.1.map ρ.part = u.1 ∧ R h i v.2 u.2 ∧ c = 0) 0) :
    Each (ρ.world (P.world told)) (P'.world told') limits := .of_along fun h => by
  refine ⟨fun i _ c σ σ' => R h i σ.1 σ'.1 ∧ σ.2 = σ'.2.map f' ∧ c = 0, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun i le => .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (Ride.run_bind ..)
    ((start h i le).bind fun _ _ _ e => .pure ⟨e.1, e.2.1, e.2.2.1, rfl, e.2.2.2⟩)⟩
  · rintro _ _ _ σ σ' y ⟨r, e, rfl⟩
    exact .of (run_ask ..) (run_ask ..) (.pure ⟨congrArg (fun T : VerifiableInference.Table => (T y).getD (h y)) (laid _ _ _ _ r), r, e, rfl⟩)
  · rintro _ _ _ ⟨_, _⟩ ⟨_, l⟩ b - ⟨r, ⟨⟩, rfl⟩
    refine .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (Ride.run_bind ..) ?_
    rw [tells]
    refine (batch _ _ _ _ _ _ _ r).bind ?_
    rintro _ ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟨⟩, ⟨⟩, e⟩
    exact .pure ⟨Prod.ext rfl (Prod.ext rfl List.map_map), e.1, (List.map_append (l₂ := [_])).symm, e.2⟩
  · rintro _ _ _ ⟨σ, _⟩ ⟨σ', l⟩ t a ⟨r, ⟨⟩, rfl⟩
    simp only [World.at, Renaming.world, Layer.world, Program.layer, List.getElem?_map]
    cases l[t]?; · exact .pure ⟨rfl, r, rfl, rfl⟩
    refine .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (Ride.run_bind ..) ((part _ _ _ _ _ _ _ r).bind fun _ _ _ e => .pure ⟨e.1, e.2.1, rfl, e.2.2⟩)
end
variable (K : Keys V Report) (n : ℕ)
/-- A turn names a copy and a mode, or nothing. All first files are shown at the start. -/
abbrev rowFace : Interface := { K.face with Mode := Option (Fin n × K.Mode), Published := Fin n → Posted × (Fin K.n → Posted), BatchFile := Option K.face.BatchFile, Package := Option K.face.Package }
variable {n} (start : RA (Fin n → K.Kept)) (most : ℕ)
def rowService (x : K.Secrets) : Service (K.rowFace n) where
  State := (Fin n → K.Kept) × (Fin n → ℕ) × List (Option K.face.Part)
  start := start.bind fun y => .done (default, fun e => (y e).shown.2, y, fun _ => 0, [])
  batch σ move l := let no := .done (none, fun _ => none, σ.1, σ.2.1, σ.2.2 ++ [none])
    move.elim no fun u => if σ.2.1 u.1 < most then ((K.service x).batch (σ.1 u.1, []) u.2 l).bind fun z => .done (some z.1, fun j => some (z.2.1 j), σ.1, update σ.2.1 u.1 (σ.2.1 u.1 + 1), σ.2.2 ++ [z.2.2.2.head?]) else no
  part σ t _ := .done (σ.2.2[t]?.join, σ)
def rowProgram (z : K.Secrets) : Program (K.rowFace n) (Option (List Bool × List ℕ)) (Option (List Report)) where
  State := (Fin n → K.Kept) × (Fin n → ℕ) × (Fin n → VerifiableInference.Table) × List (Option (Fin n × Draft K.Outcome × Option (List Bytes)))
  laid σ := firstOf σ.2.2.1
  start := start.bind fun y => .done (default, fun e => (y e).shown.2, y, fun _ => 0, fun _ _ => none, [])
  batch σ move l told := let no := .done (none, fun _ => none, σ.1, σ.2.1, σ.2.2.1, σ.2.2.2 ++ [none])
    match move, told with
    | some u, some told => if σ.2.1 u.1 < most then (K.draft z (σ.1 u.1) u.2).bind fun d => let w := K.fitting (σ.2.2.1 u.1, []) u.2 d l told
      .done (some w.1, fun j => some (w.2.1 j), σ.1, update σ.2.1 u.1 (σ.2.1 u.1 + 1), update σ.2.2.1 u.1 w.2.2.1, σ.2.2.2 ++ [some (u.1, d, none)]) else no
    | _, _ => no
  part σ t _ told := match σ.2.2.2[t]?.join, told with
    | some u, some reports => (K.opening (σ.2.2.1 u.1, [u.2]) 0 reports).bind fun w => .done (w.1, σ.1, σ.2.1, update σ.2.2.1 u.1 w.2.1, σ.2.2.2.set t (w.2.2.head?.map (u.1, ·)))
    | _, _ => .done (none, σ)
def rowTells (x : K.Secrets) (b : Batch (K.rowFace n).Mode) : Option (List Bool × List ℕ) × Option (List Report) := b.mode.elim (none, none) fun u => (K.told x ⟨u.2, b.members⟩).map some some
def rowTakes (move : (K.rowFace n).Mode) (l : List ClientRequest) : Prop := move.elim (l = []) fun u => K.admits u.2 l
/-- The copy of a turn and the number of its batch. -/
def rowSpot (who : List (Fin n)) (turns : Fin n → List Served) (t : ℕ) : Option (Fin n × ℕ) := who[t]?.bind fun e => (batchAt (turns e) ((who.take t).count e)).map (e, ·)
omit K in
theorem batchAt_lt {l : List Served} {i i' j} (e : batchAt l i = some j) : (j < l.count .batch ∧ i < l.length) ∧ (batchAt l i' = some j → i = i') := by
  have one {i j} (e : batchAt l i = some j) : (l.take (i + 1)).count .batch = j + 1 ∧ (l.take i).count .batch = j ∧ i < l.length := by
    unfold batchAt at e; split at e <;> cases e
    rename_i c; exact ⟨by rw [List.take_succ, c]; simp, rfl, (List.getElem?_eq_some_iff.1 c).1⟩
  have mono {a b} (le : a ≤ b) : (l.take a).count .batch ≤ (l.take b).count .batch := ((List.take_sublist_take_left le).count_le _)
  have a := one e
  refine ⟨⟨by have := (List.take_sublist (i + 1) l).count_le Served.batch; omega, a.2.2⟩, fun e' => ?_⟩
  have b := one e'
  rcases lt_trichotomy i i' with c | c | c; exacts [by have := mono (show i + 1 ≤ i' from c); omega, c, by have := mono (show i' + 1 ≤ i from c); omega]
omit K in
theorem rowSpot_some {who : List (Fin n)} {turns t e j} : rowSpot who turns t = some (e, j) ↔ who[t]? = some e ∧ batchAt (turns e) ((who.take t).count e) = some j := by
  unfold rowSpot; cases who[t]?; · simp
  refine ⟨fun u => ?_, by rintro ⟨⟨⟩, a⟩; exact congrArg (Option.map _) a⟩
  obtain ⟨_, a, ⟨⟩⟩ := Option.map_eq_some_iff.1 u; exact ⟨rfl, a⟩
omit K in
theorem rowSpot_inj {who : List (Fin n)} {turns t t' p} (a : rowSpot who turns t = some p) (b : rowSpot who turns t' = some p) : t = t' := by
  obtain ⟨e, j⟩ := p; rw [rowSpot_some] at a b
  have same := (batchAt_lt a.2).2 b.2
  have less {s s'} (u : who[s]? = some e) (lt : s < s') : (who.take s).count e < (who.take s').count e :=
    lt_of_lt_of_le (by rw [List.take_succ, u]; simp) ((List.take_sublist_take_left (show s + 1 ≤ s' from lt)).count_le e)
  rcases lt_trichotomy t t' with c | c | c; exacts [absurd same (less a.1 c).ne, c, absurd same (less b.1 c).ne']
omit K in
theorem rowSpot_more {who : List (Fin n)} {turns} (len : ∀ e, (turns e).length = who.count e) (e s t) :
    rowSpot (who ++ [e]) (update turns e (turns e ++ [s])) t = if t = who.length then (if s = .batch then some (e, (turns e).count .batch) else none) else rowSpot who turns t := by
  rcases lt_trichotomy t who.length with c | rfl | c
  · rw [if_neg c.ne, rowSpot, rowSpot, List.getElem?_append_left c, List.take_append_of_le_length c.le]
    refine Option.bind_congr fun i u => congrArg _ ?_
    by_cases same : i = e; swap; · rw [update_of_ne same]
    subst same
    have lt : (who.take t).count i < (turns i).length := by
      rw [len]; exact lt_of_lt_of_le (by rw [List.take_succ, u]; simp) ((List.take_sublist (t + 1) who).count_le i)
    rw [update_self, batchAt, batchAt, List.getElem?_append_left lt, List.take_append_of_le_length lt.le]
  · simp [rowSpot, batchAt, ← len]
  · rw [if_neg c.ne', rowSpot, rowSpot, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none c.le]; rfl
omit K in
/-- The list of turns shows what the copies hold. -/
def Lists {α β : Type} (φ : Fin n → α → β) (who : List (Fin n)) (turns : Fin n → List Served) (held : Fin n → List α) (c : Fin n → ℕ) (log : List (Option β)) : Prop :=
  (∀ e, (turns e).length = who.count e ∧ .link ∉ turns e ∧ c e = (turns e).count .batch ∧ (held e).length = c e) ∧ log.length = who.length ∧ ∀ t, log[t]?.join = (rowSpot who turns t).bind fun p => (held p.1)[p.2]?.map (φ p.1)
section
variable {α β : Type} {φ : Fin n → α → β} {who turns held c log} (k : Lists φ who turns held c log)
omit K
include k
theorem Lists.allows {γ : Type} (e) (m : γ) : LinkBudget.Allows ⟨0, most⟩ (turns e) (some m) ↔ c e < most := by
  rw [(k.1 e).2.2.1, LinkBudget.Allows, List.takeWhile_eq_self_iff.2 fun x m => decide_eq_true (by rintro rfl; exact (k.1 e).2.1 (List.mem_reverse.1 m)), List.count_reverse]
theorem Lists.refused (e) : Lists φ (who ++ [e]) (update turns e (turns e ++ [.refused])) held c (log ++ [none]) := by
  refine ⟨fun i => ?_, by simp [k.2.1], fun t => ?_⟩
  · by_cases u : i = e
    · subst u; have := k.1 i; simpa using this
    · have := k.1 i; simpa [u, Ne.symm u, List.count_singleton] using this
  rw [rowSpot_more fun e => (k.1 e).1]; split
  · subst t; simp [← k.2.1]
  · rw [← k.2.2]; rename_i ne; rcases lt_or_gt_of_ne ne with u | u
    · rw [List.getElem?_append_left (k.2.1 ▸ u)]
    · rw [List.getElem?_eq_none (by simp [k.2.1]; omega), List.getElem?_eq_none (k.2.1 ▸ u.le)]
theorem Lists.served (e a) : Lists φ (who ++ [e]) (update turns e (turns e ++ [.batch])) (update held e (held e ++ [a])) (update c e (c e + 1)) (log ++ [some (φ e a)]) := by
  refine ⟨fun i => ?_, by simp [k.2.1], fun t => ?_⟩
  · by_cases u : i = e
    · subst u; have := k.1 i; simpa using this
    · have := k.1 i; simpa [u, Ne.symm u, List.count_singleton] using this
  rw [rowSpot_more fun e => (k.1 e).1]; split
  · subst t; simp [← k.2.1, ← (k.1 e).2.2.1, ← (k.1 e).2.2.2]
  · rename_i ne
    rw [show (log ++ [some (φ e a)])[t]? = log[t]? by
      rcases lt_or_gt_of_ne ne with u | u; exacts [List.getElem?_append_left (k.2.1 ▸ u), (List.getElem?_eq_none (by simp [k.2.1]; omega)).trans (List.getElem?_eq_none (k.2.1 ▸ u.le)).symm], k.2.2]
    refine Option.bind_congr fun ⟨i, j⟩ u => ?_
    by_cases same : i = e; swap; · simp only [update_of_ne same]
    subst same; simp only [update_self]
    rw [List.getElem?_append_left (by rw [(k.1 i).2.2.2, (k.1 i).2.2.1]; exact (batchAt_lt (i' := 0) (rowSpot_some.1 u).2).1.1)]
theorem Lists.set {t e j} (p : rowSpot who turns t = some (e, j)) (a) : Lists φ who turns (update held e ((held e).set j a)) c (log.set t (some (φ e a))) := by
  have lt : j < (held e).length := by rw [(k.1 e).2.2.2, (k.1 e).2.2.1]; exact (batchAt_lt (i' := 0) (rowSpot_some.1 p).2).1.1
  refine ⟨fun i => ?_, by simp [k.2.1], fun s => ?_⟩
  · by_cases u : i = e
    · subst u; simpa using k.1 i
    · simpa [u] using k.1 i
  by_cases same : s = t
  · subst same; rw [p, List.getElem?_set_self (k.2.1 ▸ (List.getElem?_eq_some_iff.1 (rowSpot_some.1 p).1).1)]; simp [lt]
  rw [List.getElem?_set_ne (Ne.symm same), k.2.2]
  refine Option.bind_congr fun ⟨i, j'⟩ u => ?_
  by_cases c : i = e; swap; · simp only [update_of_ne c]
  subst c; simp only [update_self]
  rw [List.getElem?_set_ne (by rintro rfl; exact same (rowSpot_inj u p))]
end
end Keys
namespace Lode
variable {A : Lode Tail} {name : ℕ} {B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report} {vo : Report → Option V} {trees leaves : ℕ} {x z : A.Root} {bounds sizes once asks}
  (g : ∀ link, LoneGood (A.store link) name B vo [] trees leaves x z bounds sizes once asks) [Fintype Tail] [Nonempty Tail] (f l : ℕ) {h : Hash}
abbrev keys (_ : ∀ link, LoneGood (A.store link) name B vo [] trees leaves x z bounds sizes once asks) := lone (A.store false) name B vo [] trees leaves
def keptOf (r : A.Drawn × Salts) (k : Life.Kept) : (keys g).Kept := ([], (r, k.2.1), fun _ => (((), KL.upper r.2), k.2.2))
/-- All copies, each with an empty one, at the secret x or (with the bit) z. -/
def rows (b : Bool) : RA (Fin (f + 1 + l) → (keys g).Kept) := (toy g f l).masters.bind fun μ => (each fun e => ((toy g f l).life e).begin b (μ ∘ (toy g f l).of e)).bind fun y => .done fun e => keptOf g (y e).1 (y e).2
def rowNames : Renaming (toy g f l).face ((keys g).rowFace (f + 1 + l)) := ⟨fun m => m.elim ⟨⟨0, by show 0 < f + 1 + l; omega⟩, none⟩ fun u => ⟨u.1, some u.2.2⟩,
  fun _ p e => let f := (p e).2.headD CodeToy.Argument.noFiles; (((p e).1, f.weights, f.names), fun _ => (f.safeguardCommitment, f.safeguardWeights, f.safeguardNames)), (·.bind (·.getLeft?)), id, id, id⟩
variable {moves : ℕ} (good : A.Good trees leaves (bounds.opens * bounds.serves) bounds.abort once moves)
include good
theorem lengths_eq (link) : (life g link).lengths = (keys g).lengths 0 := Prod.ext ((good.copied link).1.2.2.2.trans (good.copied false).1.2.2.1.symm) rfl
omit good in
theorem string_nil {link b μ y} (m : y ∈ (((life g link).begin b μ).run h).support) : y.2.1 = [] := by
  obtain ⟨r, -, m⟩ := mem_bind m; rw [step_map, PMF.mem_support_pure_iff] at m; subst m
  simp only [Life.made, evaluate_bind, evaluate_pure]; rfl
theorem row_serves {b q p} : Each ((keys g).rowService (rows g f l false) bounds.serves (x, fun _ => ())).world ((rowNames g f l).world ((toy g f l).service fun _ => false).world) ⟨(keys g).rowTakes, b, q, p⟩ := by
  refine services_each _ (fun h _ σ σ' => ∃ (kept : Fin (f + 1 + l) → Life.Kept) (r : Fin (f + 1 + l) → A.Drawn × Salts) (turns : Fin (f + 1 + l) → List Served) (held : Fin (f + 1 + l) → List (keys g).face.Part) (who : List (Fin (f + 1 + l))), σ' = (fun e => (kept e, turns e, none, r e, held e), who) ∧ σ.1 = (fun e => keptOf g (r e) (kept e)) ∧ (∀ e, (kept e).1 = []) ∧
    Lists (fun _ => id) who turns held σ.2.1 σ.2.2) (fun h i le => ?_) ?_ ?_
  · simp only [rowService, rows, Kits.service, Kits.together, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine .both fun μ _ => ?_
    erw [each_map (h := h) (h' := h) _ fun e => Ride.run_map ..]
    rw [PMF.bind_map]
    exact .both fun y m => .pure ⟨rfl, rfl, ⟨_, _, _, _, _, rfl, rfl, fun e => string_nil g (mem_each m e), fun _ => ⟨rfl, List.not_mem_nil, rfl, rfl⟩, rfl, fun _ => rfl⟩, rfl⟩
  · rintro h i ⟨_, c, log⟩ _ m r' ⟨kept, r, turns, held, who, rfl, ⟨⟩, nil, k⟩
    have moved (e : Fin (f + 1 + l)) (t a) : update (fun e : Fin (f + 1 + l) => ((kept e, turns e, none, r e, held e) : (((toy g f l).life e).service false (((toy g f l).life e).any)).State)) e (kept e, t, none, r e, a) = fun i => (kept i, update turns e t i, none, r i, update held e a i) :=
      funext fun i => by by_cases u : i = e; exacts [by subst u; simp; try rfl, by simp [u]; try rfl]
    have no (e) := k.refused e; have same e : update held e (held e) = held := update_eq_self ..
    obtain _ | ⟨e, j, m⟩ := m
    · simp only [rowService, rowNames, Kits.service, Kits.together, Service.all, Life.service, Option.elim, bind, pure, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .pure ⟨rfl, rfl, ⟨kept, r, _, held, _, Prod.ext ((moved ..).trans (by rw [same]; try rfl)) rfl, rfl, nil, no _⟩, rfl⟩
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    simp only [rowService, rowNames, Kits.service, Kits.together, Service.all, Life.service, Option.elim, bind, pure, Ride.run_bind]
    by_cases a : c e < bounds.serves; swap
    · erw [if_neg a, if_neg (mt (k.allows _ e m).1 a)]
      simp only [RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .pure ⟨rfl, rfl, ⟨kept, r, _, held, _, Prod.ext ((moved ..).trans (by rw [same]; try rfl)) rfl, rfl, nil, no _⟩, rfl⟩
    erw [if_pos a, if_pos ((k.allows _ e m).2 a)]
    simp only [Keys.service, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine .both fun tape _ => ?_
    erw [lengths_eq g good, nil e]
    exact .pure ⟨rfl, rfl, ⟨kept, r, _, _, _, Prod.ext (moved ..) rfl, rfl, nil, k.served e _⟩, rfl⟩
  · rintro h i ⟨_, c, log⟩ _ t _ ⟨kept, r, turns, held, who, rfl, ⟨⟩, nil, k⟩
    simp only [rowService, rowNames, Kits.service, Kits.together, Service.all, Life.service, bind, pure, RandomizedOracleAlgorithm.run, k.2.2 t, rowSpot]
    cases who[t]?; · exact Lift.pure ⟨rfl, ⟨kept, r, turns, held, who, rfl, rfl, nil, k⟩, rfl⟩
    rename_i e
    simp only [Option.elim, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    erw [Node.part_eq]; simp only [PMF.pure_bind]
    refine Lift.of rfl (PMF.pure_bind ..) (Lift.pure ⟨?_, ⟨kept, r, turns, held, who, Prod.ext (update_eq_self ..) rfl, rfl, nil, k⟩, rfl⟩)
    simp only [Ride.look, Option.bind_some]; cases batchAt (turns e) ((who.take t).count e) <;> simp
def lift {link} (d : Draft (Σ m, ((life g link).node.protocol m).Outcome)) : Draft (keys g).Outcome := ⟨d.files, d.root, ⟨⟨(0 : Fin 1), d.outcome.1⟩, d.outcome.2⟩, d.slot⟩
theorem row_drafts {b q p} : Each ((rowNames g f l).world ((toy g f l).program.world (leakOfAll fun e => ((toy g f l).life e).node.tells false))) (((keys g).rowProgram (rows g f l true) bounds.serves (z, fun _ => ())).world ((keys g).rowTells (x, fun _ => ()))) ⟨(keys g).rowTakes, b, q, p⟩ := by
  let D := Draft (Σ m, (B.Q m).Outcome) × Option (List Bytes)
  let φ (e : Fin (f + 1 + l)) (a : D) : Fin (f + 1 + l) × Draft (keys g).Outcome × Option (List Bytes) := (e, lift g (link := f < e.1) a.1, a.2)
  refine programs_each _ id id (by rintro ⟨_ | _, _⟩ <;> rfl) (fun h _ σ σ' => ∃ (kept : Fin (f + 1 + l) → Life.Kept) (r : Fin (f + 1 + l) → A.Drawn × Salts) (turns : Fin (f + 1 + l) → List Served) (held : Fin (f + 1 + l) → List D) (who : List (Fin (f + 1 + l))), σ = (fun e => (kept e, σ'.2.2.1 e, turns e, (none, r e), held e), who) ∧ σ'.1 = (fun e => keptOf g (r e) (kept e)) ∧ (∀ e, (kept e).1 = []) ∧
    Lists φ who turns held σ'.2.1 σ'.2.2.2) (by rintro _ _ _ _ ⟨_, _, _, _, _, rfl, -⟩; rfl) (fun h i le => ?_) ?_ ?_
  · simp only [rowProgram, rows, Kits.program, Kits.programs, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine .both fun μ _ => ?_
    erw [each_map (h := h) (h' := h) _ fun e => Ride.run_map ..]
    rw [PMF.bind_map]
    exact .both fun y m => .pure ⟨rfl, rfl, ⟨_, _, _, _, _, rfl, rfl, fun e => string_nil g (mem_each m e), fun _ => ⟨rfl, List.not_mem_nil, rfl, rfl⟩, rfl, fun _ => rfl⟩, rfl⟩
  · rintro h i _ ⟨_, c, T, log⟩ m r' told ⟨kept, r, turns, held, who, rfl, ⟨⟩, nil, k⟩
    have moved (e : Fin (f + 1 + l)) (u t a) : update (fun e : Fin (f + 1 + l) => ((kept e, T e, turns e, (none, r e), held e) : (((toy g f l).life e).program (((toy g f l).life e).any)).State)) e (kept e, u, t, (none, r e), a) = fun i => (kept i, update T e u i, update turns e t i, (none, r i), update held e a i) :=
      funext fun i => by by_cases u : i = e; exacts [by subst u; simp; try rfl, by simp [u]; try rfl]
    have no (e) := k.refused e; have same e : update held e (held e) = held := update_eq_self ..; have same' e : update T e (T e) = T := update_eq_self ..
    obtain _ | ⟨e, j, m⟩ := m
    · simp only [rowProgram, rowNames, Kits.program, Kits.programs, Program.all, Life.program, Option.elim, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .pure ⟨rfl, rfl, ⟨kept, r, _, held, _, Prod.ext ((moved ..).trans (by rw [same, same']; try rfl)) rfl, rfl, nil, no _⟩, rfl⟩
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) ..
    obtain _ | told := told
    · simp only [rowProgram, rowNames, Kits.program, Kits.programs, Program.all, Life.program, Option.elim, id, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .pure ⟨rfl, rfl, ⟨kept, r, _, held, _, Prod.ext ((moved ..).trans (by rw [same, same']; try rfl)) rfl, rfl, nil, no _⟩, rfl⟩
    simp only [rowProgram, rowNames, Kits.program, Kits.programs, Program.all, Life.program, Option.elim, id, Ride.run_bind]
    by_cases a : c e < bounds.serves; swap
    · erw [if_neg a, if_neg (mt (k.allows _ e m).1 a)]
      simp only [RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .pure ⟨rfl, rfl, ⟨kept, r, _, held, _, Prod.ext ((moved ..).trans (by rw [same, same']; try rfl)) rfl, rfl, nil, no _⟩, rfl⟩
    erw [if_pos a, if_pos ((k.allows _ e m).2 a)]
    have d : ((keys g).draft (z, fun _ => ()) (keptOf g (r e) (kept e)) ⟨(0 : Fin 1), m⟩).run h = ((((toy g f l).life e).draft (kept e) (r e) m).run h).map (lift g) := by
      simp only [Keys.draft, Life.draft, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
      refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => ?_))
      erw [lengths_eq g good, nil e]; rfl
    simp only [Ride.run_bind, d, PMF.bind_map, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, comp_def]
    refine .both fun d _ => .pure ?_
    have both : ∀ (s : List ℕ) (c) {β} (F : ℕ → β), (s.filterMap fun i => if lt : i < c then some (⟨i, lt⟩ : Fin c) else none).map (F ·.1) = (s.filter (· < c)).map F := fun s c _ F => by
      induction s with
      | nil => rfl
      | cons i s ih => by_cases lt : i < c <;> simp [lt, ih]
    have fit : ((toy g f l).life e).node.fitted m d r' told = ((r'.zip told.1).zip (told.2.filter (· < (B.Q m).slots))).map fun ((r, passes), slot) => (slot, if passes then (keys g).core.fit ⟨(0 : Fin 1), m⟩ (lift g d) slot r.prompt r.output else none) := by
      rw [← List.map_id (List.filter _ _), ← both _ _ id, List.zip_map_right, List.map_map]; rfl
    simp only [fit]
    exact ⟨rfl, rfl, ⟨kept, r, _, _, _, Prod.ext (moved ..) rfl, rfl, nil, k.served e (d, none)⟩, trivial⟩
  · rintro h i _ ⟨_, c, T, log⟩ t _ reports ⟨kept, r, turns, held, who, rfl, ⟨⟩, nil, k⟩
    have moved (e : Fin (f + 1 + l)) (u a) : update (fun e : Fin (f + 1 + l) => ((kept e, T e, turns e, (none, r e), held e) : (((toy g f l).life e).program (((toy g f l).life e).any)).State)) e (kept e, u, turns e, (none, r e), a) = fun i => (kept i, update T e u i, turns i, (none, r i), update held e a i) :=
      funext fun i => by by_cases u : i = e; exacts [by subst u; simp; try rfl, by simp [u]; try rfl]
    have stay : ∃ (kept' : Fin (f + 1 + l) → Life.Kept) (r' : Fin (f + 1 + l) → A.Drawn × Salts) (turns' : Fin (f + 1 + l) → List Served) (held' : Fin (f + 1 + l) → List D) (who' : List (Fin (f + 1 + l))), ((fun e => (kept e, T e, turns e, (none, r e), held e), who) : (toy g f l).program.State) = (fun e => (kept' e, T e, turns' e, (none, r' e), held' e), who') ∧
      (fun e => keptOf g (r e) (kept e)) = (fun e => keptOf g (r' e) (kept' e)) ∧ (∀ e, (kept' e).1 = []) ∧ Lists φ who' turns' held' c log := ⟨kept, r, turns, held, who, rfl, rfl, nil, k⟩
    have look := k.2.2 t
    simp only [rowProgram, rowNames, Kits.program, Kits.programs, Program.all, Life.program, Node.program, Node.bitCheck, id, look]
    cases w : who[t]? with
    | none => simp only [rowSpot, w]; exact .pure ⟨rfl, stay, rfl⟩
    | some e =>
    simp only [Option.elim, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    cases a : batchAt (turns e) ((who.take t).count e) with
    | none => simp only [rowSpot, w, a, Option.bind, Option.map, RandomizedOracleAlgorithm.run, PMF.pure_bind]; exact .pure ⟨rfl, by erw [update_eq_self]; exact stay, rfl⟩
    | some j =>
    have p := rowSpot_some.2 ⟨w, a⟩
    have lt : j < (held e).length := by rw [(k.1 e).2.2.2, (k.1 e).2.2.1]; exact (batchAt_lt (i' := 0) a).1.1
    rw [p]; simp only [Option.bind_some, List.getElem?_eq_getElem lt, Option.map_some]
    obtain _ | reports := reports
    · simp only [RandomizedOracleAlgorithm.run, PMF.pure_bind]; exact .pure ⟨rfl, by erw [update_eq_self]; exact stay, rfl⟩
    have set := k.set p
    dsimp only; erw [List.getElem?_eq_getElem lt]
    have self : (held e).set j (held e)[j] = held e := List.set_getElem_self ..
    generalize (held e)[j] = u at self ⊢; obtain ⟨d, _ | files⟩ := u
    · simp only [φ, Keys.opening, List.getElem?_cons_zero, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .both fun _ _ => .pure ⟨rfl, ⟨kept, r, turns, _, who, Prod.ext (moved ..) rfl, rfl, nil, set _⟩, rfl⟩
    · simp only [φ, Keys.opening, List.getElem?_cons_zero, RandomizedOracleAlgorithm.run, PMF.pure_bind]
      exact .pure ⟨rfl, ⟨kept, r, turns, _, who, Prod.ext (moved e (T e) (held e)) rfl, rfl, nil, by have := set (d, Option.some files); rw [self] at this; exact this⟩, rfl⟩
variable (blind : ∀ m y d t, B.attempts m y (A.put t d, ()) = B.attempts m y (d, ())) (some : 2 ≤ once.start)
include blind some
/-- **Alone, as a row.** -/
theorem row_alone (covers : A.CoversBy x z (f + 1) l) {b} (most : bounds.serves ≤ b) (q p) : let K := keys g
    Below (K.rowService (rows g f l false) bounds.serves (x, fun _ => ())).world ((K.rowProgram (rows g f l true) bounds.serves (z, fun _ => ())).world (K.rowTells (x, fun _ => ()))) ⟨K.rowTakes, b, q, p⟩
      ((toy g f l).error (fun _ => { bounds with spare := 0 }) (larger sizes once) moves once.start asks b q) := by
  have := ((row_serves g f l good).below.trans ((rowNames g f l).near (toy_below g good blind some f l covers most q p).near (by rintro (_ | _) _ <;> exact id))).trans (row_drafts g f l good).below
  rwa [zero_add, add_zero] at this
theorem row_aloneAt [Star.At.Given] (covers : A.CoversBy x z (f + 1) l) {b} (most : bounds.serves ≤ b) (q p) : let K := keys g
    Star.At.Below (K.rowService (rows g f l false) bounds.serves (x, fun _ => ())).world ((K.rowProgram (rows g f l true) bounds.serves (z, fun _ => ())).world (K.rowTells (x, fun _ => ()))) ⟨K.rowTakes, b, q, p⟩
      (Kits.At.error (toy g f l) (fun _ => { bounds with spare := 0 }) (larger sizes once) moves once.start asks b q) := by
  have := ((row_serves g f l good).belowAt.trans ((rowNames g f l).nearAt (toy_belowAt g good blind some f l covers most q p).near (by rintro (_ | _) _ <;> exact id))).trans (row_drafts g f l good).belowAt
  rwa [zero_add, add_zero] at this
/-- **The programs at x and at z are near**, under a table. -/
theorem row_programsAt [Star.At.Given] (g' : ∀ link, LoneGood (A.store link) name B vo [] trees leaves x x bounds sizes once asks) (covers : A.CoversBy x z (f + 1) l) {b} (most : bounds.serves ≤ b) (q p) :
    let K := keys g; let W bit y := (K.rowProgram (rows g f l bit) bounds.serves (y, fun _ => ())).world (K.rowTells (x, fun _ => ()))
    (W false x).NearAt (W true z) ⟨K.rowTakes, b, q, p⟩ (Kits.At.error (toy g' f l) (fun _ => { bounds with spare := 0 }) (larger sizes once) moves once.start asks b q + Kits.At.error (toy g f l) (fun _ => { bounds with spare := 0 }) (larger sizes once) moves once.start asks b q) := fun run =>
  (Extending.triangle _ _ _).trans (add_le_add ((distance_comm ..).trans_le ((row_aloneAt g' f l good blind some (coversBy_self _ _ _) most q p).near run)) ((row_aloneAt g f l good blind some covers most q p).near run))
end Lode
end FlashProve.Compiler
