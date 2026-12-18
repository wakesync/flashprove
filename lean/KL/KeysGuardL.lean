-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysGuardL.lean: KL/KeysGuard with links. -/
import KL.KeysSeldom
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys.Guard
open VerifiableInference Ride Counted Star Kits Function
open KL (mergeSalts merge_table)
open RandomizedOracleAlgorithm (each)
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
variable {V Report : Type} {h : Hash} {K : Keys V Report} {k : Fin K.n} (R : K.Links) (budget : LinkBudget) (form : ∀ k m, List Bytes → Bytes → Data → Data → Rounds ℕ ((K.desk k).Q m).Outcome) (x z : K.Secrets)
  (any : Pub K.model K.model.blank) (spare : (K.desk k).Mode × (K.guard k).Made)
structure Rest (K : Keys V Report) where
  turns : List Served
  list : List (Bytes × Bytes)
  first : Bytes
  all : ℕ → K.Kept
def without (y : K.Kept) : K.Kept := (y.1, y.2.1, update y.2.2 k spare.2)
def held (y : K.Kept) (p : (toy K k).Files) : DA (Held K) := do pure ⟨y, p.1, ← said K.model.part.indexLength (posted y.2.1.2), ← said (K.guard k).part.indexLength p.1, ← said 0 (p.2 0)⟩
/-- The party makes all copies but those of safeguard k at its start. It calls the toy at every turn. -/
def veilLinked : Veil (toy K k).linked K.linked where
  State := (Held K × K.Drafts × List (List Report)) × Rest K
  start _ p := (aheadOf (K.begin z) (fun y _ => R.relink z y) budget.links).bind fun f => (held (without spare (f 0)) p).asExperimentStep.bind fun σ =>
    .done ((f 0).shown.1, ((f 0).shown.2.1, update (f 0).shown.2.2 k p.1), (σ, (fun _ => none, []), []), ⟨[], [(σ.G, σ.D)], σ.D, fun i => without spare (f i)⟩)
  laid σ := σ.1.2.1.1
  name σ := namedBy true σ.2.list σ.2.first
  call σ b := some ⟨b.mode.map fun m => ⟨0, (atK K k m).getD spare.1, .of any σ.1.1.kept.2.1 σ.1.1.M⟩, []⟩
  batch σ b o := o.elim (.done ((b.mode, none, []), σ)) fun y => match b.mode, y.2.1 with
    | some m, some (.inl f) => (((atK K k m).map fun m => rebuilt form z σ.1.1 m f.1.batch f.2.2).getD (through (namedBy true σ.2.list σ.2.first) (K.draft z σ.1.1.kept m))).bind fun d =>
      let b' : Batch K.Mode := ⟨m, b.members⟩; let u := K.fitting σ.1.2.1 m d b'.corrupted (K.told x b').1
      .done ((b.mode, some (.inl u.1), b'.corrupted.zipIdx.map fun member => (member.1, some (u.2.1 member.2))), (σ.1.1, u.2.2, σ.1.2.2 ++ [(K.told x b').2]), { σ.2 with turns := σ.2.turns ++ [.batch] })
    | _, some (.inr p) => let y := σ.2.all (σ.2.turns.count .link + 1); (held y p).asExperimentStep.bind fun s =>
      .done ((b.mode, some (.inr (y.shown.2.1, update y.shown.2.2 k p.1)), b.corrupted.map (·, none)), (s, σ.1.2), { σ.2 with turns := σ.2.turns ++ [.link], list := σ.2.list ++ [(s.G, s.D)] })
    | _, _ => .done ((b.mode, none, b.corrupted.map (·, none)), σ.1, { σ.2 with turns := σ.2.turns ++ [.refused] })
  ask _ _ _ := none
  part σ t _ _ := ((batchAt σ.2.turns t).bind fun i => σ.1.2.2[i]?.map (i, ·)).elim (.done (none, σ)) fun u => (K.opening σ.1.2.1 u.1 u.2).bind fun r => .done (r.1, (σ.1.1, r.2, σ.1.2.2), σ.2)
theorem few_held (y p) : Few (held (k := k) y p) 6 Any := Counted.step (few_statement ..) (fun _ _ => Counted.step (few_statement ..) (fun _ _ => Counted.step (few_statement ..) (fun _ _ => done trivial) (by omega)) (by omega)) (by omega)
theorem guards_first (y : (K.guard k).Root) (z : ∀ j, (K.guard j).Root) (n) : (R.guards (update z k y) n).run h =
    ((aheadOf ((K.guard k).make K.trees K.leaves y) (fun a _ => (R.guard k).relink K.trees K.leaves y a) n).run h).bind fun r => ((R.guards z n).run h).map fun g i => update (g i) k (r i) := by
  have same {n} {α : Type} {f g : Fin n → RA α} (e : ∀ i, (g i).run h = (f i).run h) : (each g).run h = (each f).run h := (each_map (fun _ => id) fun i => (e i).trans (PMF.map_id _).symm).trans (PMF.map_id _)
  simp only [aheadOf, Ride.run_bind]
  rw [each_first (g := fun j => (K.guard j).make K.trees K.leaves (z j)) k fun j ne => by rw [update_of_ne ne], update_self]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, comp_def, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.pure_map]
  refine congrArg _ (funext fun r => (congrArg _ (funext fun g => ?_)).trans (PMF.bind_comm ..))
  rw [same (f := fun _ => ((R.guard k).relink K.trees K.leaves y r).bind fun a => (each fun j => (R.guard j).relink K.trees K.leaves (z j) (g j)).bind fun b => .done (update b k a)) fun i => by
    rw [each_first (g := fun j => (R.guard j).relink K.trees K.leaves (z j) (g j)) k fun j ne => by rw [update_of_ne ne, update_of_ne ne], update_self, update_self, Ride.run_bind]; simp only [Ride.run_map], each_pair]
  simp only [PMF.bind_bind, PMF.bind_map, comp_def, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.pure_map]
  exact congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg PMF.pure (funext fun i => by split <;> rfl)))
theorem _root_.FlashProve.Compiler.Keys.Mirrors.sure' {A S S' : Type} {ψ : S' → S} {Inv} {a : A × S'} {b} (e : Prod.map id ψ a = b) (i : Inv a.2) : Mirrors ψ Inv (.pure a) (.pure b) :=
  ⟨(PMF.pure_map ..).trans (congrArg _ e), fun _ u => (PMF.mem_support_pure_iff ..).1 u ▸ i⟩
theorem _root_.FlashProve.Compiler.Keys.Mirrors.beside {Ω B A S S' : Type} {ψ : S' → S} {Inv} {μ : PMF Ω} {ν : PMF B} {f : Ω → B → A × S'} {g : B → A × S} (e : ∀ ω b, Prod.map id ψ (f ω b) = g b) (i : ∀ ω b, Inv (f ω b).2) :
    Mirrors ψ Inv (μ.bind fun ω => ν.bind fun b => .pure (f ω b)) (ν.bind fun b => .pure (g b)) := by simpa only [PMF.bind_const] using Mirrors.two (μ := μ) (ν := fun _ => ν) e i
variable {R budget form x z}
section
variable {bounds sizes once asks} (good : K.Good x bounds sizes once asks)
include good
theorem rebuilt_any {ι} (r : Renames First ι) (z' : K.Secrets) (y : K.Kept) (blank : z'.1 = K.model.blank) (first : z.1 = z'.1) (a : K.model.Holds h z'.1 y.2.1) (g : (K.guard k).Holds h (z'.2 k) (y.2.2 k)) (hol : Fin 1 → (empty K.model.part.copy.1).Made) {T} (junk : (hol 0).2.trees 1 = [(K.model.part.copy.1, T)])
    (σ : Held K) (kept : σ.kept.1 = y.1 ∧ σ.kept.2.1 = y.2.1 ∧ σ.real = posted (y.2.2 k).2) (M : σ.M = (said K.model.part.indexLength (posted y.2.1.2)).evaluate h)
    (G : σ.G = (said (K.guard k).part.indexLength (posted (y.2.2 k).2)).evaluate h) (D : σ.D = (said 0 (posted (hol 0).2)).evaluate h) (hit : Hits ι true σ.M σ.G σ.D) (m) :
    ((((toy K k).draft (z'.2 k, fun _ => ()) (y.1, y.2.2 k, hol) ⟨0, m, .of any y.2.1 σ.M⟩).run h).bind fun d =>
      (rebuilt (fun k => (good.formed k).form) z σ m d.files.batch fun slot => ((d.slot slot).requestSeal, (d.slot slot).nameSeal, (d.slot slot).verdictSeal)).run h) = (K.draft z' y ⟨k, m⟩).run (fun y => h (ι y)) := by
  obtain ⟨⟨s, a', gs⟩, _, _, _, _⟩ := σ; obtain ⟨z₁, z₂⟩ := z; obtain ⟨_, z'⟩ := z'
  obtain ⟨rfl, rfl, rfl⟩ := kept; subst blank first M G D
  have fit : K.model.Fit K.model.blank y.2.1.1.1 (y.2.1.2.data 1) := a.1
  have read : dataIn (K.guard k).part.indexLength (posted (y.2.2 k).2) = (y.2.2 k).2.data 1 := g.2.1
  have quiet := (good.desk k).quiet m
  have table : (withSalts (.done ()) K.trees K.leaves 40).run h = (saltLaw K.trees K.leaves 40).map ((), ·) := ((run_quiet _ _ _ (withSalts_noQuery (program := .done ()) trivial ..)).trans (drawn_withSalts ..)).trans (PMF.pure_bind ..)
  rw [Pub.of, dif_pos ⟨fit, length_said ..⟩, draft_law (K := toy K k) (by exact quiet), draft_law (m := ⟨k, m⟩) quiet, PMF.bind_bind]
  refine congrArg _ (funext fun t => (PMF.bind_bind ..).trans (.trans (congrArg _ (funext fun σ => PMF.bind_map ..)) (remix (merge_table _) (merge_list _ 32 (· % 4 = 3)) fun σ u drawn => ?_)))
  let seals := (List.range (K.protocol ⟨k, m⟩).slots).map fun slot => (List.range 3).flatMap fun kind => digestBytes (digestIn (drawn (4 * slot + kind)) 0)
  have key (s : Salts) := mend_any good true r (K.model.blank, z') y ⟨k, m⟩ (t, mergeSalts s σ) [] a g
    (by rintro ⟨_ | n, i⟩ ne; exacts [absurd rfl ne, (length_tableOver u).trans (if_neg (Nat.succ_ne_zero n))]) (K.guard k).part K.model.part.copy.1 _ (hol 0).2 junk (fun _ => ⟨[], [], [], [], [], [], [], [], []⟩) seals false rfl hit
  have anew (fresh : ℕ → Bytes) : ((List.range (K.protocol ⟨k, m⟩).slots).map fun slot => (List.range 3).flatMap fun kind => digestBytes (digestIn (@ite _ ((4 * slot + kind) % 4 = 3) (Classical.propDecidable _) (fresh (4 * slot + kind)) (drawn (4 * slot + kind))) 0)) = seals :=
    List.map_congr_left fun slot _ => List.flatMap_congr fun kind m => by rw [if_neg (by have := List.mem_range.1 m; omega)]
  simp only [comp_def, rebuilt, Ride.run_bind, run_step, PMF.pure_bind, read]
  erw [(key σ).2.2.2]
  simp only [Option.elim, Ride.run_bind, run_step, PMF.pure_bind, table, list_law, PMF.bind_map, comp_def]
  refine congrArg _ (funext fun s => congrArg (PMF.bind _) (funext fun fresh => congrArg PMF.pure ?_))
  obtain ⟨a₁, b₁, -, c₁⟩ := key s
  have lv : (((List.range (K.protocol ⟨k, m⟩).slots).mapM fun slot => hash (tagged 22 (digestBytes (digestIn (drawn (4 * slot + 0)) 0) ++ digestBytes (digestIn (drawn (4 * slot + 1)) 0) ++ digestBytes (digestIn (drawn (4 * slot + 2)) 0)))) >>= levels).evaluate h = _ :=
    Eq.trans (by simp only [writeOn, evaluate_bind, evaluate_pure, seals, List.mapM_map, comp_def]; simp [List.range_succ]) (congrArg (·.1) a₁)
  have equal := (key σ).2.2.2.symm.trans c₁
  unfold drafted; dsimp only at anew ⊢
  rw [anew fresh]
  erw [lv, b₁, (Prod.mk.inj equal).1, Option.some.inj (Prod.mk.inj equal).2]
  refine congrArg (Draft.mk _ _ _) (funext fun slot => ?_)
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; rfl
theorem few_rebuilt (σ m file seals) : (rebuilt (k := k) (fun k => (good.formed k).form) z σ m file seals).QueryBound (asks + 1 + (2 * sizes.slots + asks + 5)) := by
  refine ManyProofsKit.qb_bind (FewAlg.queryBound (few_mend fun _ => (good.formed k).costs ..)) fun r => ?_
  rcases r.2 with _ | o; · exact through_asks _ (few_draft good ..)
  have small := ((good.desk k).plain m).2.2.1
  exact qb_mono _ (ManyProofsKit.qb_bind (n := 0) (FewAlg.queryBound (Q := Any) (n := 2 * sizes.slots) (Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun l e => few_le (few_levels _ l) (by simp at e ⊢; omega)) (by simp; omega))) fun _ =>
    ManyProofsKit.qb_bind (n := 0) (withSalts_noQuery (program := .done ()) trivial ..) fun _ => qb_done (Twin2.drawList_quiet ..) _) (by omega)
include any in
theorem loneGood (y) (is : y = x.2 k ∨ y = (K.guard k).blank) : Nonempty (LoneGood (K.guard k) K.model.part.copy.1 (desk K k) K.verdictOf K.pieces K.trees K.leaves (x.2 k) y bounds sizes once asks) :=
  have ne := good.names.1; have name := good.names.2 k
  have g := (good.desk k).fixing (g := K.model.part.copy.1) (copies' := (toy K k).copies 0) (join := fun (_ : Pub K.model K.model.blank) y => (K.model.blank, y.1)) (draw := fun π e => (π.1.1, e.1)) (data := fun π a => (π.1.2.1, a))
    (head := (·.1.2.2)) (admits := fun _ l => l = []) (Runs' := fun v => (v.x.1 = x.2 k ∧ (desk K k).admits v.batch.mode (v.batch.members.map (·.1)) ∨ v.x.1 = y ∧ v.batch.members = []) ∧
      Coins K.pieces.length v.string ∧ (K.guard k).Fit v.x.1 v.d.1 v.a ∧ v.b = ([], [])) (fun π => (K.model.copy K.model.blank π.1.1).2)
    (fun _ _ _ => by simp [Keys.copies, Store.copy, List.lookup_cons, name, beq_false_of_ne ne.symm]) (fun _ _ _ n c => by simp [Keys.copies, Store.copy, List.lookup_cons, beq_false_of_ne c])
    fun v ⟨r, c, f, _⟩ => ⟨.inr ⟨r.elim (fun r => .inl (Prod.ext rfl r.1)) fun r => is.imp (fun e => Prod.ext rfl (r.1.trans e)) fun e => Prod.ext rfl (r.1.trans e), r.elim (fun r => List.map_eq_nil_iff.1 r.2) (·.2)⟩, c, v.batch.mode.2.2.1, f⟩
  ⟨⟨good.guard k, g.some, name ▸ ne.symm, good.pieces, (good.some k).map (·, any)⟩⟩
/-- A draft asks one first state, which ends in the safeguard's statement. -/
theorem draft_names {ι ι'} (r : Renames First ι) (r' : Renames First ι') (z y) (m : K.Mode) (same : ∀ data, ι' (first (data ++ (y.said (some m.1)).evaluate h)) = ι (first (data ++ (y.said (some m.1)).evaluate h))) :
    (K.draft z y m).run (fun y => h (ι' y)) = (K.draft z y m).run fun y => h (ι y) := by
  let h' y := h (ι y); let ok y := ι' y = ι y
  have off y (n : ¬First y) : ok y := (r'.off y n).trans (r.off y n).symm
  have l : Lets' h' ok := have l := (lets (h := h')).1; ⟨fun _ e => off _ (l.even _ e), fun _ m _ => off _ (l.use _ m _), fun _ _ m _ => off _ (l.inner _ _ m _), fun _ _ m _ => off _ (l.cell _ _ m _)⟩
  refine Avoids.run (h := h') (ok := ok) (fun y e => congrArg h e) ((Avoids.quiet (withSalts_noQuery ((good.desk m.1).quiet _) ..)).bind fun t _ => (Avoids.quiet (Twin2.drawList_quiet ..)).bind fun _ _ => (Avoids.step ?_).map _)
  refine (only_mapM fun _ _ => l.tagged 22 _).bind ((l.levelsAbove _ _ (by simp)).bind ((l.statement _ _ _ _).bind ((l.statement _ _ _ _).bind ((l.write (fun c => (Fixed.even ((good.desk m.1).turn _ _ _ _ _ _ _ _ c).1).salted _) (fun o => ?_) _ _).bind (only_pure _)))))
  rw [show (K.protocol m).label = "batch" from ((good.desk m.1).plain _).1, ← List.append_assoc, Only.named r (lets.1.statement _ _ _ _), Only.named r (lets.1.statement _ _ _ _)]
  exact same _
end
variable {bounds sizes once asks opens} (g : R.Good budget x bounds sizes once asks opens)
def toyAt (v : Ahead K × Hollows K.model.part.copy.1) (i : ℕ) : (toy K k).Kept := ((v.1.kept i).1, (v.1.kept i).2.2 k, v.2.1 i)
def heldAt (v : Ahead K × Hollows K.model.part.copy.1) (i : ℕ) : Held K := ⟨without spare (v.1.kept i), posted ((v.1.kept i).2.2 k).2, v.1.said i none, v.1.said i (some k), v.2.2 i⟩
def restAt (budget : LinkBudget) (v : Ahead K × Hollows K.model.part.copy.1) (t : List Served) : Rest K := ⟨t, (listOf budget v (some k)).take (t.count .link + 1), v.2.2 0, fun i => without spare (v.1.kept i)⟩
variable (R budget x k) in
abbrev toyEarly (y : (K.guard k).Root) := let S := loneLinks (R.guard k) K.model.part.copy.1 (desk K k) K.verdictOf K.pieces K.trees K.leaves
  (toy K k).madeEarly budget (x.2 k, fun _ => ()) (y, fun _ => ()) (aheadOf ((toy K k).begin (y, fun _ => ())) (fun u _ => S.relink (y, fun _ => ()) u) budget.links)
variable (R budget form x z) in
abbrev veiled (y : (K.guard k).Root) := let c := ((toy K k).program (y, fun _ => ())).layer ((toy K k).told (x.2 k, fun _ => ()))
  (veilLinked R budget form x z any spare).world (early c (fun u σ => ((u, σ.1.2), σ.2)) (·.shown.2) budget) (toyEarly k R budget x y).start
theorem shown_without (y : K.Kept) : update (without spare y).shown.2.2 k (posted (y.2.2 k).2) = y.shown.2.2 := funext fun j => by
  by_cases c : j = k; exacts [by subst c; rw [update_self]; rfl, by simp only [update_of_ne c, without, Kept.shown]]
theorem hitsAt {z v n} (made : Made budget v h z) (new : ¬v.1.Meets budget (some k)) (le : n ≤ budget.links) : let σ := heldAt spare v n; Hits (namesOf budget v (some k)) true σ.M σ.G σ.D :=
  made.hits (side := some k) (M := v.1.said n none) (G := v.1.said n (some k)) new le ⟨(made.long le).2 _, (made.long le).2 _⟩ rfl
theorem said_eq (y : K.Kept) : y.said none = said K.model.part.indexLength (posted y.2.1.2) ∧ ∀ j, y.said (some j) = said (K.guard j).part.indexLength (posted (y.2.2 j).2) := ⟨rfl, fun _ => rfl⟩
theorem reorder {α β γ δ ε : Type} (T : PMF α) (H : PMF β) (A : PMF γ) (G : PMF δ) (f : α → β → γ → δ → PMF ε) : (T.bind fun a => H.bind fun b => A.bind fun c => G.bind (f a b c)) = A.bind fun c => T.bind fun a => G.bind fun d => H.bind fun b => f a b c d :=
  (congrArg _ (funext fun _ => (PMF.bind_comm ..).trans (congrArg _ (funext fun _ => PMF.bind_comm ..)))).trans (PMF.bind_comm ..)
section
variable (y : (K.guard k).Root) (v : Ahead K × Hollows K.model.part.copy.1)
def raise (u : (veiled R budget form x z any spare y).State) : (K.madeEarly budget x (z.1, update z.2 k y) (.done v.1.kept)).State := (u.2.1, (v.1.kept, 0), (v.1.kept (u.2.1.count .link), u.1.1.2.1), u.1.1.2.2)
def Fine (h : Hash) (u : (veiled R budget form x z any spare y).State) : Prop := ∃ t drafts reports toys heard,
  u = (((heldAt spare v (t.count .link), drafts, reports), restAt spare budget v t), t, (toyAt v, 0), (toyAt v (t.count .link), fun _ => none, toys), heard) ∧ t.count .link ≤ budget.links ∧ Made budget v h (z.1, update z.2 k y) ∧ ¬v.1.Meets budget (some k)
end
include g
theorem late_batch (blank : z.1 = K.model.blank) (y v) (s : (veiled R budget (fun k => (g.keys.formed k).form) x z any spare y).State) (fine : Fine any spare y v h s) (move members) (ok : K.takes move (List.map (·.1) members)) : Mirrors (raise any spare y v) (Fine any spare y v h)
    (((veiled R budget (fun k => (g.keys.formed k).form) x z any spare y).batch s ⟨move, members⟩).run h) (((K.madeEarly budget x (z.1, update z.2 k y) (.done v.1.kept)).batch (raise any spare y v s) ⟨move, members⟩).run fun y => h (namesOf budget v (some k) y)) := by
  obtain ⟨t, drafts, reports, toys, heard, rfl, le, made, new⟩ := fine
  let z' : K.Secrets := (z.1, update z.2 k y); have r := namesOf_renames budget v (some k)
  unfold raise
  simp only [veiled, madeEarly, Veil.world, Star.Layer.world, early, renewing, veilLinked, Option.elim]
  have allow (f : K.Mode → (toy K k).Mode) : budget.Allows t (move.map f) ↔ budget.Allows t move := by cases move <;> rfl
  by_cases a : budget.Allows t move; swap
  · erw [if_neg (mt (allow _).1 a), if_neg a]
    have count : (t ++ [Served.refused]).count .link = t.count .link := by simp
    cases move <;> exact Mirrors.sure' (by simp only [Prod.map, count]; rfl) ⟨t ++ [.refused], _, _, _, _, by simp only [restAt, count]; rfl, count ▸ le, made, new⟩
  erw [if_pos ((allow _).2 a), if_pos a]
  obtain _ | ⟨j, m⟩ := move
  · have count : (t ++ [Served.link]).count .link = t.count .link + 1 := by simp
    have le' : t.count .link + 1 ≤ budget.links := a
    simp only [Option.map, RandomizedOracleAlgorithm.bind, Ride.run_bind, RandomizedOracleAlgorithm.run]
    erw [values_none, Ride.run_bind, run_step, PMF.pure_bind, PMF.pure_bind]
    have e : (held (without spare (v.1.kept (t.count .link + 1))) (toyAt (k := k) v (t.count .link + 1)).shown.2).evaluate h = heldAt spare v (t.count .link + 1) := by
      simp only [held, heldAt, evaluate_bind, evaluate_pure, (made.said _ le').1, (made.said _ le').2]; rfl
    refine Mirrors.sure' ?_ ⟨t ++ [.link], drafts, reports, toys, heard, ?_, count ▸ le', made, new⟩ <;> simp only [restAt] <;> erw [e]
    · simp only [Prod.map, id, count]; erw [shown_without]; rfl
    simp only [heldAt, count, listOf, ← List.map_take, List.take_range, Nat.min_eq_left (Nat.succ_le_succ le'), Nat.min_eq_left (Nat.succ_le_succ le), List.range_succ (n := t.count .link + 1), List.map_append, List.map_cons, List.map_nil]; rfl
  have count : (t ++ [Served.batch]).count .link = t.count .link := by simp
  have laid m d : ((toy K k).fitting (fun _ => none, toys) m d (VerifiableInference.Batch.corrupted ⟨m, []⟩) ((toy K k).told (x.2 k, fun _ => ()) ⟨m, []⟩).1).2.2.1 = fun _ => none := congrArg (programAll _) (List.flatMap_eq_nil_iff.2 fun _ _ => rfl)
  simp only [Option.map, Program.layer, program, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, laid, values_none, List.map_map]
  have kept := made.kept (t.count .link)
  by_cases c : j = k
  · subst c
    have law := rebuilt_any (z := z) any g.keys r z' (v.1.kept (t.count .link)) blank rfl kept.2.1 (kept.2.2 j) (v.2.1 (t.count .link)) (made.junk _).choose_spec (heldAt spare v (t.count .link)) ⟨rfl, rfl, rfl⟩ (by simp only [heldAt, (made.said _ le).1, said_eq]) (by simp only [heldAt, (made.said _ le).1, said_eq]) (by simp only [heldAt, (made.said _ le).2])
      (hitsAt spare made new le) m
    simp only [z', update_self] at law
    simp only [atK, dite_true, Option.getD_some]
    erw [← law]
    exact .two (fun _ _ => by simp only [Prod.map, count]; rfl) fun _ _ => ⟨t ++ [.batch], _, _, _, _, by simp only [restAt, count]; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext (laid ..) rfl)) rfl))), count ▸ le, made, new⟩
  have o : K.draft z (without spare (v.1.kept (t.count .link))) ⟨j, m⟩ = K.draft z' (v.1.kept (t.count .link)) ⟨j, m⟩ := by simp only [draft, prover, without, z', update_of_ne c]
  have names : Renames First (namedBy true ((listOf budget v (some k)).take (t.count .link + 1)) (v.2.2 0)) :=
    namesBy _ (made.long (Nat.zero_le _)).1 fun u m => let ⟨i, m, e⟩ := List.mem_map.1 (List.mem_of_mem_take m); e ▸ (made.long (Nat.lt_succ_iff.1 (List.mem_range.1 m))).1
  have law := draft_names (h := h) g.keys r names z' (v.1.kept (t.count .link)) ⟨j, m⟩ fun data => made.early (side := some k) fun ⟨_, e, n, lt, le', is⟩ => new ⟨n, by omega, le', .inr ⟨_, le, j, by simpa using c, nofun, by
    rw [← is, ← first_inj e, (made.said _ le).1]; exact List.drop_left' (by have := (made.long le).2 (some j); rw [(made.said _ le).1] at this; simp [this])⟩⟩
  simp only [atK, dif_neg c, Option.getD_none, through_run, heldAt, restAt, o]
  erw [law]
  exact Mirrors.beside (fun _ _ => by simp only [Prod.map, count]; rfl) fun _ _ => ⟨t ++ [.batch], _, _, _, _, by simp only [restAt, heldAt, count]; exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext (Prod.ext rfl (Prod.ext (laid ..) rfl)) rfl))), count ▸ le, made, new⟩
theorem late_part (blank : z.1 = K.model.blank) (y v) (s : (veiled R budget (fun k => (g.keys.formed k).form) x z any spare y).State) (fine : Fine any spare y v h s) (i) : Mirrors (raise any spare y v) (Fine any spare y v h)
    (((veiled R budget (fun k => (g.keys.formed k).form) x z any spare y).part s i ()).run h) (((K.madeEarly budget x (z.1, update z.2 k y) (.done v.1.kept)).part (raise any spare y v s) i ()).run fun y => h (namesOf budget v (some k) y)) := by
  obtain ⟨t, drafts, reports, toys, heard, rfl, le, made, new⟩ := fine
  let z' : K.Secrets := (z.1, update z.2 k y); have r := namesOf_renames budget v (some k)
  unfold raise
  simp only [veiled, madeEarly, Veil.world, Star.Layer.world, early, renewing, veilLinked, Program.layer, program, Option.elim, restAt, Ride.run_bind, values_none]
  cases batchAt t i; · exact (congrArg (Mirrors _ _ · _) (PMF.pure_bind ..)).mpr (Mirrors.sure' rfl ⟨_, _, _, _, _, rfl, le, made, new⟩)
  simp only [Option.bind_some]
  rename_i j
  cases reports[j]?; · exact (congrArg (Mirrors _ _ · _) (PMF.pure_bind ..)).mpr (Mirrors.sure' rfl ⟨_, _, _, _, _, rfl, le, made, new⟩)
  simp only [Option.map_some, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, run_quiet _ h _ (opening_quiet ..)]
  exact .of (fun _ => rfl) fun _ => ⟨_, _, _, _, _, rfl, le, made, new⟩
theorem mirrorLinked (blank : z.1 = K.model.blank) (y : (K.guard k).Root) {b q p} (run : Run K.linked ⟨K.takes, b, q, p⟩) (E) : let z' : K.Secrets := (z.1, update z.2 k y)
    let a := VerifiableInference.Prob ((veiled R budget (fun k => (g.keys.formed k).form) x z any spare y).experiment run.scheduler run.adversary run.batchCount) E
    let b := VerifiableInference.Prob ((K.madeEarly budget x z' (aheadOf (K.begin z') (fun y _ => R.relink z' y) budget.links)).experiment run.scheduler run.adversary run.batchCount) E
    let e := VerifiableInference.Prob ((R.ahead budget z').bind fun v => if v.Meets budget (some k) then .done true else flagged (K.madeEarly budget x z' (.done v.kept)) (fun σ => v.Early budget (some k) σ.1) run) {true}
    a ≤ b + e ∧ b ≤ a + e := by
  intro z'
  have key := mirrored_late (W := fun v : Ahead K × Hollows K.model.part.copy.1 => K.madeEarly budget x z' (.done v.1.kept)) (W' := veiled R budget (fun k => (g.keys.formed k).form) x z any spare y) (d := R.late budget z' _)
    (ι := fun v => namesOf budget v (some k)) (fun v => namesOf_renames ..) (fun _ => (g.late _).1) (raise any spare y)
    (fun h v => Fine any spare y v h)
    (fun v => v.1.Meets budget (some k)) (fun v σ => v.1.Early budget (some k) σ.1) (limits := ⟨K.takes, b, q, p⟩) (fun _ => ⟨rfl, fun _ => rfl⟩) (fun h => ?_) ?_ run E
  · rw [Links.drop (R := R) _ _ fun v => (K.madeEarly budget x z' (.done v.kept)).experiment run.scheduler run.adversary run.batchCount, Links.early,
      Links.drop (R := R) _ _ fun v => if v.Meets budget (some k) then .done true else flagged (K.madeEarly budget x z' (.done v.kept)) (fun σ => v.Early budget (some k) σ.1) run] at key
    exact key
  · refine ⟨fun v => PMF.pure ((v.1.kept 0).shown.1, (v.1.kept 0).shown.2, ((heldAt spare v 0, (fun _ => none, []), []), restAt spare budget v []), [], (toyAt v, 0), (toyAt v 0, fun _ => none, []), []), ?_, fun v m new => ⟨PMF.pure_map .., ?_⟩⟩; swap
    · intro _ u; rw [(PMF.mem_support_pure_iff ..).1 u]; exact ⟨[], _, _, _, _, rfl, Nat.zero_le _, (g.late _).2 v m, new⟩
    simp only [z', veiled, toyEarly, madeEarly, Veil.world, Star.Layer.world, earlyStart, early, renewing, Program.layer, program, Links.late, Ride.run_bind, Links.split, Links.ahead_eq, hollowAll_eq, veilLinked, values_none, guards_first, run_step,
      RandomizedOracleAlgorithm.run, PMF.map, PMF.bind_bind, PMF.pure_bind, comp_def]
    refine (reorder ..).trans (congrArg _ (funext fun A => congrArg _ (funext fun T => congrArg _ (funext fun G => congrArg _ (funext fun e => congrArg PMF.pure ?_)))))
    simp only [restAt, heldAt, toyAt, listOf, held, without, said_eq, Kept.shown, List.range_succ_eq_map, List.map_cons, List.count_nil, List.take_succ_cons, List.take_zero, evaluate_bind, evaluate_pure, update_self, update_idem, Nat.zero_lt_succ, if_true]
    refine Prod.ext rfl (Prod.ext (Prod.ext rfl (funext (apply_update (fun j (m : (K.guard j).Made) => posted m.2) (G 0) k (T 0))).symm) ?_)
    unfold toyAt; simp only [update_self]
  refine fun h v s fine => ⟨fun y late => ?_, fun ⟨move, members⟩ ok => late_batch any spare g blank _ v s fine move members ok, fun i _ => late_part any spare g blank _ v s fine i⟩
  · obtain ⟨t, drafts, reports, toys, heard, rfl, le, made, new⟩ := fine
    simp only [veiled, madeEarly, Veil.world, Star.Layer.world, run_ask]
    refine Mirrors.sure' (Prod.ext ?_ rfl) ⟨_, _, _, _, _, rfl, le, made, new⟩
    show ((drafts.1 y).or none).getD (h (namedBy true _ _ y)) = (drafts.1 y).getD _
    erw [made.early (side := some k) late, Option.or_none]
theorem turns : (veilLinked R budget (fun k => (g.keys.formed k).form) x z any spare).Turns false (turnCost sizes asks) (fun b => (toy K k).takes b.mode (b.members.map (·.1))) fun b => K.takes b.mode (b.members.map (·.1)) where
  batch σ b shown := by
    rcases shown with _ | ⟨_, f, _⟩; · trivial
    obtain ⟨_ | m, _⟩ := b <;> rcases f with _ | f | p <;> try trivial
    · exact qb_mono _ (qb_done (FewAlg.queryBound (few_held ..)) _) (by unfold turnCost; omega)
    · refine qb_done (qb_mono _ (p := asks + 1 + (2 * sizes.slots + asks + 5)) ?_ (by unfold turnCost; omega)) _
      rcases atK K k m with _ | m; · exact qb_mono _ (through_asks _ (few_draft g.keys ..)) (by omega)
      exact few_rebuilt g.keys _ _ _ _
    · exact qb_mono _ (qb_done (FewAlg.queryBound (few_held ..)) _) (by unfold turnCost; omega)
  part σ t _ _ := by unfold veilLinked; dsimp only; cases Option.bind _ _; exacts [trivial, qb_done (opening_quiet ..) _]
  call σ b _ := ⟨nofun, fun _ e => Option.some.inj e ▸ by cases b.mode <;> rfl⟩
  ask := nofun
end FlashProve.Compiler.Keys.Guard
namespace FlashProve.Compiler.Keys.GuardL
open VerifiableInference Ride Counted Star Kits Function Guard
variable {V Report : Type} {K : Keys V Report} {k : Fin K.n} {R : K.Links} {budget x bounds sizes once asks opens} {z : K.Secrets} (g : R.Good budget x bounds sizes once asks opens)
include g in
/-- **Step A with links.** -/
theorem step (blank : z.1 = K.model.blank) (at' : z.2 k = x.2 k) (b q p) : let z' : K.Secrets := (z.1, update z.2 k (K.guard k).blank)
    Below (K.made budget x z (K.begin z) fun y _ => R.relink z y) (K.made budget x z' (K.begin z') fun y _ => R.relink z' y) ⟨K.takes, b, q, p⟩
      (2 * linkedError bounds sizes once budget b (q + (firstCost K budget once + b * turnCost sizes asks)) + 2 * K.lateError budget sizes once asks b q) := by
  intro z'
  have good := g.keys
  obtain ⟨⟨a, _⟩, m⟩ := ((K.model.make K.trees K.leaves K.model.blank).run fun _ => default).support_nonempty
  let any : Pub K.model K.model.blank := ⟨(a.1, _, List.replicate 96 0), (good.model.made (h := fun _ => default) _ a).1, List.length_replicate⟩
  obtain ⟨junk, -⟩ := (((K.guard k).make K.trees K.leaves (x.2 k)).run fun _ => default).support_nonempty
  obtain ⟨m₀⟩ := good.some k
  let n := q + (firstCost K budget once + b * turnCost sizes asks)
  have lone (y) (is : y = x.2 k ∨ y = (K.guard k).blank) := aloneLinked (loneGood any good y is).some (g.guard k) g.room b n p
  have early (y) := ahead (((toy K k).program (y, fun _ => ())).layer ((toy K k).told (x.2 k, fun _ => ()))) budget (fun u σ => ((u, σ.1.2), σ.2)) (·.shown.2)
    (fun u _ => (loneLinks (R.guard k) K.model.part.copy.1 (Guard.desk K k) K.verdictOf K.pieces K.trees K.leaves).relink (y, fun _ => ()) u) ((toy K k).begin (y, fun _ => ())) (fun y => (y.shown.1, y.shown.2, (y, fun _ => none, []), [])) ⟨(toy K k).takes, b, n, p⟩
  have both : (toyEarly k R budget x (x.2 k)).Near (toyEarly k R budget x (K.guard k).blank) ⟨(toy K k).takes, b, n, p⟩ _ := fun run =>
    (Extending.triangle _ _ _).trans (add_le_add ((early _).2.near run) ((Extending.triangle _ _ _).trans (add_le_add ((Extending.triangle _ _ _).trans (add_le_add ((distance_comm ..).trans_le (lone _ (.inl rfl) run)) (lone _ (.inr rfl) run))) ((early _).1.near run))))
  have near := Veil.nearFrom (turns (k := k) (z := z) any (m₀, junk) g) (first := firstCost K budget once) (fun _ _ => qb_mono _ (ManyProofsKit.qb_bind (ahead_asks (c := (K.n + 2) * once.start)
    (qb_mono _ (ManyProofsKit.qb_bind (good.model.asks _) fun _ => ManyProofsKit.qb_bind (qb_each fun j => (good.guard j).asks _) fun _ => qb_done (FewAlg.queryBound (few_strings _)) _) (by have := good.pieces; nlinarith)) fun _ _ =>
    qb_mono _ (ManyProofsKit.qb_bind (g.model.asks ..) fun _ => qb_done (qb_each fun j => (g.guard j).asks ..) _) (by nlinarith)) fun _ => qb_done (FewAlg.queryBound (few_held ..)) _) (by unfold firstCost; nlinarith)) both
  have up (w : K.Secrets) := ahead ((K.program w).layer (K.told x)) budget (fun u σ => ((u, σ.1.2), σ.2)) (·.shown.2) (fun y _ => R.relink w y) (K.begin w) (fun y => (y.shown.1, y.shown.2, (y, fun _ => none, []), [])) ⟨K.takes, b, q, p⟩
  intro run E
  have first := (mirrorLinked any (m₀, junk) g blank (x.2 k) run E).2
  have last := (mirrorLinked any (m₀, junk) g blank (K.guard k).blank run E).1
  have e : (z.1, update z.2 k (x.2 k)) = z := by rw [← at', update_eq_self]
  rw [e] at first
  refine ((up z).1 run E).trans ((add_zero _).trans_le (first.trans ((add_le_add ((near run E).trans (add_le_add_left (last.trans (add_le_add ((up z').2 run E) (seldom g z' (some k) run).2)) _)) (seldom g z (some k) run).2).trans_eq ?_)))
  simp only [two_mul, zero_add, add_zero, n, made]; ring
end FlashProve.Compiler.Keys.GuardL
