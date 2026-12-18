-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LaterCompiled.lean: the compiler's simulators make a client's file late: on one copy, with links, and for copies on common masters. -/
import KL.LaterWrap
import KL.KitsLinks
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Later
open VerifiableInference Prob Function Star Kits
local notation "RA" => RandomizedOracleAlgorithm
local notation "Table" => VerifiableInference.Table
variable {Out X Report : Type}
/-- Equal but for the clients' salts. -/
def Like (a b : List (Draft Out × X)) : Prop := a.map (Prod.map bare id) = b.map (Prod.map bare id)
theorem Like.at {a b : List (Draft Out × X)} (k : Like a b) (i : ℕ) : a[i]? = none ∧ b[i]? = none ∨ ∃ d d' x, a[i]? = some (d, x) ∧ b[i]? = some (d', x) ∧ bare d = bare d' := by
  have := congrArg (·[i]?) k
  simp only [List.getElem?_map] at this
  revert this; rcases a[i]? with _ | ⟨d, x⟩ <;> rcases b[i]? with _ | ⟨d', x'⟩ <;> simp +contextual
theorem Like.set {a b : List (Draft Out × X)} (k : Like a b) {i d d' x} (e : bare d = bare d') : Like (a.set i (d, x)) (b.set i (d', x)) := by
  unfold Like at *; rw [List.map_set, List.map_set, k, Prod.map, e]; rfl
theorem Like.more {a b : List (Draft Out × X)} (k : Like a b) {d d' x} (e : bare d = bare d') : Like (a ++ [(d, x)]) (b ++ [(d', x)]) := by
  unfold Like at *; rw [List.map_append, List.map_append, k, List.map_singleton, Prod.map, e]; rfl
def shownOf (d : Draft Out) := (d.files, d.root, fun slot => let leaf := d.slot slot; (leaf.requestSeal, leaf.nameSeal, leaf.verdictSeal))
theorem saltAt_eq (files root) (o : Out) (f : ℕ → Slot) (seat : ℕ → Seat) (i s) : let d (seat : ℕ → Seat) : Draft Out := ⟨files, root, o, fun j => { f j with salt := (seat j).salt, replySalt := (seat j).replySalt }⟩
    d (update seat i { seat i with salt := s.1, replySalt := s.2 }) = saltAt (d seat) i s := congrArg (Draft.mk _ _ _) (funext fun j => by by_cases e : j = i <;> simp [salted, e])
theorem Seated.draft {W G V Y Z : Type} {p : Protocol W G V} {tape : RA X} {prover : X → p.Prover} (h : Seated tape prover) (w : p.Prover → List Bytes → RA Y) (blind : ∀ q seat, w { q with seat } = w q)
    {first : RA Z} {l : Z → _} {a : Y → _} {b : Y → _} {c : Y → Out} {s₀ s₁ s₂ s₃ : Z → ℕ → Digest} {path : Y → ℕ → _} (T) : Fresh p.slots ((tape.bind fun t => first.bind fun z => (w (prover t) (l z)).bind fun y =>
      .done (Draft.mk (a y) (b y) (c y) fun j => ⟨s₀ z j, s₁ z j, s₂ z j, s₃ z j, ((prover t).seat j).salt, ((prover t).seat j).replySalt, path y j⟩)).answeredBy Table.answer T) :=
  h.fresh (fun q => first.bind fun z => (w q (l z)).bind fun y => .done (Draft.mk (a y) (b y) (c y) fun j => ⟨s₀ z j, s₁ z j, s₂ z j, s₃ z j, (q.seat j).salt, (q.seat j).replySalt, path y j⟩)) (fun q i s => by
    simp only [Ride.assoc, reseat, blind]
    exact congrArg _ (funext fun z => congrArg _ (funext fun y => congrArg RandomizedOracleAlgorithm.done (saltAt_eq _ _ _ (fun j => ⟨s₀ z j, s₁ z j, s₂ z j, s₃ z j, [], [], path y j⟩) ..)))) T
section
variable {T : ServiceTypes} {G V Secrets : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V} (honest : Honest protocol Secrets Tape Report)
theorem bitCheck_over {d d'} (e : bare d = bare d') (T T' : Table) (reports : List Report) : let D := honest.drafter; let opened d (z : ℕ → Bytes) := (List.range (D.bitChecked d.outcome)).map fun slot => D.open d (z slot) slot (reports[slot]?.bind honest.verdictOf)
    Over ((D.salts d).answeredBy Table.answer T) ((D.salts d').answeredBy Table.answer T') fun a b => a.2 = T ∧ b.2 = T' ∧ d.files = d'.files ∧ opened d a.1.1 = opened d' b.1.1 ∧ a.1.2 = b.1.2 ∧
      ∀ y ∈ ins ((opened d a.1.1).map (·.2) ++ a.1.2), HasUse [24, 26] y := by
  intro D opened
  have law T : (D.salts d).answeredBy Table.answer T = let n := (protocol d.outcome.1).slots; (lawOf (drawList n 32)).bind fun a => (lawOf (drawList n 32)).bind fun b =>
      PMF.pure ((a, (List.range n).map fun slot => (tagged 26 (b slot ++ littleEndian 32 0), (d.slot slot).nameSeal)), T) := by
    simp only [D, Honest.drafter, bind, pure, answeredBy_bind, Twin2.answeredBy_quiet _ (fun _ _ => false) _ _ (Twin2.drawList_quiet ..), PMF.bind_map, comp_def]; rfl
  have same d z : opened (bare d) z = opened d z := rfl
  rw [show D.salts d' = D.salts d from (congrArg D.salts e.symm :), law, law]
  refine .both fun a => .both fun b => .pure ⟨rfl, rfl, (congrArg (·.files) e :), by rw [← same, e, same], rfl, ?_⟩
  simp only [ins, opened, List.map_append, List.forall_mem_append, List.forall_mem_map]
  exact ⟨fun _ _ => ⟨24, by decide, _, rfl⟩, fun _ _ => ⟨26, by decide, _, rfl⟩⟩
theorem draft_fresh {r mode} (h : Seated (honest.seededTape mode) fun t => honest.strategy mode honest.blank r t []) (T) : Fresh (protocol mode).slots ((honest.drafter.draft r mode).answeredBy Table.answer T) := by
  simp only [Honest.drafter, bind, pure, Twin2.withValues_bind, Twin2.withValues_of_quiet _ _ h.1]
  exact h.draft (fun q l => ((protocol mode).writeBatch (honest.committers mode honest.blank r) q l false).asExperimentStep.withValues unasked) (fun _ _ => rfl) T
theorem nodup (x : List X) : (x.zipIdx.map (·.2)).Nodup := by rw [List.zipIdx_map_snd]; exact List.nodup_range'

/-! ## One copy -/
def alone : Opening honest.simulator Unit Bool :=
  ⟨Points, fun σ m _ => ((honest.drafter.draft σ.2.1 m).answeredBy Table.answer σ.1).map fun z => (shownOf z.1, seat honest.drafter m (protocol m).slots z.1, z.2, σ.2.1, σ.2.2 ++ [(z.1, none)]), fun σ p => (programAll σ.1 p, σ.2)⟩
def alone_good (h : ∀ r mode, Seated (honest.seededTape mode) fun t => honest.strategy mode honest.blank r t []) : Good (alone honest) fun _ _ c => (c, List.range c.length) where
  inputs := ins
  Ahead l σ τ := Above l σ.1 τ.1 ∧ σ.2.1 = τ.2.1 ∧ Like σ.2.2 τ.2.2
  start _ := ⟨⟨rfl, nofun⟩, rfl, rfl⟩
  sealed _ _ _ r := r.1.2
  query _ _ _ y r n := (r.1.answer n).map fun _ _ k => ⟨k.1, k.2, r.2⟩
  part := by
    rintro l ⟨T, r, a⟩ ⟨T', _, b⟩ k _ t ⟨u, ⟨⟩, v⟩
    simp only [Honest.simulator, Drafter.simulatorFrom, Drafter.simulator]
    obtain ⟨e, e'⟩ | ⟨d, d', _ | x, e, e', same⟩ := v.at k <;> simp only [e, e']
    · exact .pure ⟨rfl, u, rfl, v⟩
    · refine (bitCheck_over honest same T T' t).bind ?_
      rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨⟩, ⟨⟩, f, o, ⟨⟩, w⟩
      dsimp only at o w ⊢
      rw [← f, ← o]
      exact .pure ⟨rfl, u.other w, rfl, v.set same⟩
    · exact .pure ⟨by rw [show d.files = d'.files from congrArg (·.files) same], u, rfl, v⟩
  batch := by
    rintro l ⟨T, r, a⟩ ⟨T', _, b⟩ m _ x ⟨u, ⟨⟩, v⟩
    refine .of (((u.blind (asks_unasked _)).trans (spread honest.drafter m _ (draft_fresh honest (h r m) T') _ (nodup x))).map
      (g := fun z => ((shownOf z.1.1, seat honest.drafter m (protocol m).slots z.1.1, z.1.2, r, b ++ [(z.1.1, none)]), z.2)) ?_) rfl ?_
    · rintro ⟨d, _⟩ ⟨⟨d', _⟩, _⟩ ⟨⟨_, _⟩, ⟨⟨⟩, w⟩, same, ⟨⟩, ⟨⟩⟩
      obtain ⟨p, q⟩ := fitted_eq honest.drafter m (protocol m).slots d x
      exact ⟨(congrArg shownOf same :), p, q ▸ w.more (made_sealed _ _ _ _ _), rfl, v.more same⟩
    · simp only [whole, alone, PMF.bind_map, PMF.map_bind, PMF.map_comp]; rfl
  lay _ _ _ _ _ r u := ⟨r.1.lay u, r.2⟩
  rare τ m n z u i x := let ⟨y, v, e⟩ := (PMF.mem_support_map_iff ..).1 u; e ▸ seat_rare ..
end

/-! ## With links -/
section
variable (A : Node Report)
def Near (σ τ : A.Own) : Prop := σ.1 = τ.1 ∧ σ.2.1 = τ.2.1 ∧ Like σ.2.2 τ.2.2
theorem bitCheck_near {σ τ} (k : Near A σ τ) (t told T T') : Over ((A.bitCheck σ t told).answeredBy Table.answer T) ((A.bitCheck τ t told).answeredBy Table.answer T')
    fun a b => a.2 = T ∧ b.2 = T' ∧ a.1.1.1 = b.1.1.1 ∧ Near A a.1.1.2 b.1.1.2 ∧ a.1.2 = b.1.2 ∧ ∀ y ∈ ins a.1.2, HasUse [24, 26] y := by
  unfold Node.bitCheck
  rw [← k.1]
  obtain _ | i := batchAt σ.1 t <;> obtain _ | told := told
  iterate 3 exact .pure ⟨rfl, rfl, rfl, k, rfl, nofun⟩
  obtain ⟨e, e'⟩ | ⟨d, d', _ | x, e, e', same⟩ := k.2.2.at i <;> simp only [e, e']
  · exact .pure ⟨rfl, rfl, rfl, k, rfl, nofun⟩
  · rw [answeredBy_map', answeredBy_map']
    refine (bitCheck_over A.honest same T T' told).map ?_
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨⟩, ⟨⟩, f, o, ⟨⟩, w⟩
    exact ⟨rfl, rfl, congrArg₂ (fun a b => some (a, List.map (·.1) b, told)) f o, ⟨rfl, k.2.1, (k.2.2.set same).trans (congrArg (fun b => List.map _ (τ.2.2.set i (d', some (List.map (·.1) b)))) o)⟩, congrArg (List.map (·.2) · ++ _) o, w⟩
  · exact .pure ⟨rfl, rfl, by rw [show d.files = d'.files from congrArg (·.files) same], k, rfl, nofun⟩
theorem idle {α β γ : Type} (z : γ) (x : List α) (b : β) : (draws (x.zipIdx.map fun _ => PMF.pure b)).map (z, ·) = PMF.pure (z, List.replicate x.length b) := by
  rw [show x.zipIdx.map (fun _ => PMF.pure b) = (List.replicate x.length b).map PMF.pure by simp, draws_pure, PMF.pure_map]
theorem Above.idle {l l' T T'} (k : Above l T T') (n : ∀ m ∈ l', m = []) : Above (l ++ l') T T' := by
  have := k.more (l' := l') fun m a => n m a ▸ nofun; rwa [List.flatten_eq_nil_iff.2 n] at this
theorem somes {α β : Type} {n} {f : ℕ → α} {l : List (α × β)} (k : (List.range n).map f = l.map (·.1)) : (List.range n).map (fun i => some (f i)) = (l.map (Prod.map some id)).map (·.1) := by
  simpa [comp_def] using congrArg (List.map some) k
def linked : Opening A.simulator Unit Bool :=
  ⟨Points, fun σ move _ => if A.budget.Allows σ.1 move then move.elim
      (((A.core.link σ.2.2.1 (σ.1.count .link + 1)).answeredBy Table.answer σ.2.1).map fun z => (some (.inr z.1.1), fun _ _ => PMF.pure (none, []), σ.1 ++ [.link], z.2, z.1.2, σ.2.2.2))
      fun m => ((A.core.draft σ.2.2.1 m).answeredBy Table.answer σ.2.1).map fun z =>
        (some (.inl (shownOf z.1)), fun i u => (seat A.core.toDrafter m (A.protocol m).slots z.1 i u).map (Prod.map some id), σ.1 ++ [.batch], z.2, σ.2.2.1, σ.2.2.2 ++ [(z.1, none)])
    else PMF.pure (none, fun _ _ => PMF.pure (none, []), σ.1 ++ [.refused], σ.2), fun σ p => (σ.1, programAll σ.2.1 p, σ.2.2)⟩
def linked_good (h : ∀ r m, (Seated (A.honest.seededTape m) fun t => A.honest.strategy m A.honest.blank r t []) ∧ ∀ k f, Seated (A.honest.seededTape m) fun t => (A.honest.afterLink A.later k f).strategy m A.honest.blank r t []) :
    Good (linked A) fun move _ c => move.map fun _ => (c, List.range c.length) where
  inputs := ins
  Ahead l σ τ := Above l σ.2.1 τ.2.1 ∧ Near A (σ.1, σ.2.2) (τ.1, τ.2.2)
  start _ := ⟨⟨rfl, nofun⟩, rfl, rfl, rfl⟩
  sealed _ _ _ r := r.1.2
  query _ _ _ y r n := .of ((r.1.answer n).map fun _ _ k => by exact ⟨k.1, k.2, r.2⟩) (PMF.map_comp ..) (PMF.map_comp ..)
  part l σ τ k _ t r := by
    refine .of ((bitCheck_near A r.2 k t σ.2.1 τ.2.1).map ?_) (A.bitCheck_eq (σ.1, σ.2.2) ..) (A.bitCheck_eq (τ.1, τ.2.2) ..)
    rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨⟩, ⟨⟩, a, b, ⟨⟩, c⟩
    exact ⟨a, r.1.other c, b⟩
  batch := by
    rintro l ⟨t, T, ⟨c, r⟩, a⟩ ⟨_, T', _, b⟩ move _ x ⟨u, ⟨⟩, ⟨⟩, v⟩
    erw [A.turn_eq (t, (c, r), a)]
    simp only [Node.turn, whole, linked]
    split; swap
    · erw [PMF.pure_map, PMF.pure_bind, idle]; exact .pure ⟨rfl, by simp, u.idle (by simp), rfl, rfl, v⟩
    obtain _ | m := move <;> simp only [Option.map, Option.elim, answeredBy_map', PMF.map_comp, PMF.bind_map, comp_def, idle, draws_seats]
    · refine (u.blind (asks_map _ (asks_unasked _))).map ?_
      rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟨⟩, w⟩
      exact ⟨rfl, by simp, w.idle (by simp), rfl, rfl, v⟩
    have fresh : Fresh (A.protocol m).slots ((A.core.draft (c, r) m).answeredBy Table.answer T') := by
      cases c; exacts [draft_fresh _ (h r m).1 _, draft_fresh (A.honest.afterLink A.later _ _) ((h r m).2 _ _) _]
    refine .of (((u.blind (by cases c <;> exact asks_unasked _)).trans (spread A.core.toDrafter m _ fresh _ (nodup x))).map (g := fun z => ((some (.inl (shownOf z.1.1)),
      fun i u => (seat A.core.toDrafter m (A.protocol m).slots z.1.1 i u).map (Prod.map some id), t ++ [.batch], z.1.2, (c, r), b ++ [(z.1.1, none)]), z.2.map (Prod.map some id))) ?_) rfl (by simp only [PMF.map_bind, PMF.map_comp]; rfl)
    rintro ⟨d, _⟩ ⟨⟨d', _⟩, _⟩ ⟨⟨_, _⟩, ⟨⟨⟩, w⟩, same, ⟨⟩, ⟨⟩⟩
    obtain ⟨p, q⟩ := fitted_eq A.core.toDrafter m (A.protocol m).slots d x
    exact ⟨(congrArg (some <| Sum.inl <| shownOf ·) same :), somes p, by dsimp only; erw [List.map_map (f := Prod.map some id)]; exact q ▸ w.more (made_sealed _ _ _ _ _), rfl, rfl, v.more same⟩
  lay _ _ _ _ _ r u := ⟨r.1.lay u, r.2⟩
  rare τ m n z u i x := by
    simp only [linked] at u
    split at u; swap; · cases (PMF.mem_support_pure_iff ..).1 u; exact .pure rfl
    cases m <;> obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    exacts [.pure rfl, .map (seat_rare ..)]
end

/-! ## Copies on common masters -/
variable {Tail : Type}
section
variable (A : Life Report Tail) (y : A.Begun)
def life : Opening (A.program y).simulator (Option Unit) Bool :=
  ⟨Points, fun σ move told => let o := σ.1.2.2; let no := PMF.pure (none, fun (_ : ℕ) (_ : ClientRequest × Bool) => PMF.pure (none, []), (σ.1.1, σ.1.2.1, o.1 ++ [.refused], o.2), σ.2); match move, told with
    | some m, some _ => if A.node.budget.Allows o.1 move then ((A.draft σ.1.1 o.2.1.2 m).answeredBy Table.answer σ.2).map fun z =>
        (some (.inl (shownOf z.1)), fun i u => (seat A.node.core.toDrafter m (A.Q m).slots z.1 i u).map (Prod.map some id), (σ.1.1, σ.1.2.1, o.1 ++ [.batch], o.2.1, o.2.2 ++ [(z.1, none)]), z.2) else no
    | _, _ => no, fun σ p => ((σ.1.1, programAll σ.1.2.1 p, σ.1.2.2), σ.2)⟩
def Beyond (l : List Points) (σ τ : (A.program y).State) : Prop := Above l σ.2.1 τ.2.1 ∧ σ.1 = τ.1 ∧ Near A.node σ.2.2 τ.2.2
variable {A y} {l σ τ} (k : Beyond A y l σ τ) (T : Table)
include k
theorem Beyond.part (i t) : Over (((A.program y).part σ i () t).answeredBy Table.answer T) (((A.program y).part τ i () t).answeredBy Table.answer T) fun a b => a.1.1 = b.1.1 ∧ a.2 = b.2 ∧ Beyond A y l a.1.2 b.1.2 := by
  simp only [Life.program, Node.program, answeredBy_map', PMF.map_comp]
  refine (bitCheck_near _ k.2.2 i t T T).map ?_
  rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨⟩, ⟨⟩, a, b, ⟨⟩, c⟩
  exact ⟨a, rfl, k.1.other c, k.2.1, b⟩
theorem Beyond.batch (h : ∀ r m, Seated (A.honest.seededTape m) fun t => A.honest.strategy m A.bare.blank r t []) (move) (n : Option Unit) (x : List (ClientRequest × Bool)) :
    Over (((A.program y).batch σ move (x.map (·.1)) (n.map fun _ => (x.map (·.2), List.range (x.map (·.2)).length))).answeredBy Table.answer T) (whole (life A y) (τ, T) move n x)
      fun a b => a.1.1 = b.1.1 ∧ (List.range x.length).map a.1.2.1 = b.2.map (·.1) ∧ a.2 = b.1.2.2.2 ∧ Beyond A y (l ++ b.2.map (β := Points) (·.2)) a.1.2.2 b.1.2.2.1 := by
  obtain ⟨kept, L, t, r, a⟩ := σ; obtain ⟨_, L', _, _, b⟩ := τ; obtain ⟨u, ⟨⟩, ⟨⟩, ⟨⟩, v⟩ := k
  obtain _ | m := move <;> obtain _ | n := n <;> simp only [Life.program, whole, life, Option.map]
  on_goal 4 => split
  on_goal 4 =>
    simp only [answeredBy_map', PMF.map_comp, PMF.bind_map, comp_def, draws_seats]
    refine .of ((spread A.node.core.toDrafter m _ ((h r.2 m).draft (fun q l => (writeOn (A.protocol m) A.lengths kept.2 kept.1 q l false).asExperimentStep) (fun _ _ => rfl) T) _ (nodup x)).map (g := fun z => ((some (.inl (shownOf z.1.1)),
      fun i u => (seat A.node.core.toDrafter m (A.Q m).slots z.1.1 i u).map (Prod.map some id), (kept, L', t ++ [.batch], r, b ++ [(z.1.1, none)]), z.1.2), z.2.map (Prod.map some id))) ?_) rfl (by simp only [PMF.map_bind, PMF.map_comp]; rfl)
    rintro ⟨d, _⟩ ⟨⟨d', _⟩, _⟩ ⟨same, ⟨⟩, ⟨⟩⟩
    obtain ⟨p, q⟩ := fitted_eq A.node.core.toDrafter m (A.Q m).slots d x
    exact ⟨(congrArg (some <| Sum.inl <| shownOf ·) same :), somes p, rfl,
      by dsimp only; erw [List.map_map (f := Prod.map some id)]; exact q ▸ u.more (made_sealed _ _ _ _ _), rfl, rfl, rfl, v.more same⟩
  all_goals erw [PMF.pure_bind, idle]; exact .pure ⟨rfl, by simp, rfl, u.idle (by simp), rfl, rfl, rfl, v⟩
omit k
theorem life_rare (τ m n) : ∀ z ∈ ((life A y).draft τ m n).support, ∀ i u, Rare (fun x => ins x.2) (z.2.1 i u) := fun z u i x => by
  obtain _ | m := m <;> obtain _ | n := n <;> simp only [life] at u
  on_goal 4 => split at u
  on_goal 4 => obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact .map (seat_rare ..)
  all_goals cases (PMF.mem_support_pure_iff ..).1 u; exact .pure rfl
end
variable [Fintype Tail] [Nonempty Tail] (S : Sites Report Tail)
def only (e : ℕ) (m : ℕ × Points) : Points := if m.1 = e then m.2 else []
def sites : Opening S.program.simulator Unit Bool :=
  ⟨ℕ × Points, fun σ m _ => (S.turns.pass σ.1.1 m).elim (fun u => ((life (S.life u.1) (S.life u.1).any).draft (σ.1.2.1 u.1, σ.2) u.2 (m.2.map fun _ => ())).map fun z =>
      (z.1, fun i v => (z.2.1 i v).map (Prod.map id (u.1, ·)), (S.turns.next σ.1.1 m, update σ.1.2.1 u.1 z.2.2.1, σ.1.2.2 ++ [u.1]), z.2.2.2)) fun no => PMF.pure (no.1, fun _ _ => PMF.pure (no.2, 0, []), (S.turns.next σ.1.1 m, σ.1.2), σ.2),
    fun σ m => ((σ.1.1, fun e => ((σ.1.2.1 e).1, programAll (σ.1.2.1 e).2.1 (only e m), (σ.1.2.1 e).2.2), σ.1.2.2), σ.2)⟩
theorem only_in {e m y} (k : y ∈ ins (only e m)) : y ∈ ins m.2 := by unfold only at k; split at k; exacts [k, nomatch k]
def sites_good (h : ∀ e r m, let A := S.life e; Seated (A.honest.seededTape m) fun t => A.honest.strategy m A.bare.blank r t []) : Good (sites S) fun move _ c => move.2.map fun _ => (c, List.range c.length) where
  inputs m := ins m.2
  Ahead l σ τ := (σ.1.1 = τ.1.1 ∧ σ.1.2.2 = τ.1.2.2 ∧ σ.2 = τ.2) ∧ (∀ m ∈ l, ∀ y ∈ ins m.2, HasUse [6, 23] y) ∧ ∀ e, Beyond (S.life e) (S.life e).any (l.map (only e)) (σ.1.2.1 e) (τ.1.2.1 e)
  start _ := ⟨⟨rfl, rfl, rfl⟩, nofun, fun _ => ⟨⟨rfl, nofun⟩, rfl, rfl, rfl, rfl⟩⟩
  sealed _ _ _ r := r.2.1
  query := by
    rintro l ⟨⟨w, σ, who⟩, T⟩ ⟨⟨_, τ, _⟩, _⟩ y ⟨⟨⟨⟩, ⟨⟩, ⟨⟩⟩, u, r⟩ n
    have e : S.program.laid (w, σ, who) y = S.program.laid (w, τ, who) y := congrArg (List.findSome? · _) (funext fun e => (r e).1.at' (List.forall_mem_map.2 fun m a b => n m a (only_in b)))
    simp only [Program.simulator, e]
    cases S.program.laid (w, τ, who) y
    exacts [.map (R := fun a b => a.1.1 = b.1.1 ∧ a.2 = b.2 ∧ a.1.2 = (w, σ, who) ∧ b.1.2 = (w, τ, who)) (.both fun _ => .pure ⟨rfl, rfl, rfl, rfl⟩) (by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩; exact ⟨rfl, ⟨rfl, rfl, rfl⟩, u, r⟩),
      .of (.pure (by exact ⟨rfl, ⟨rfl, rfl, rfl⟩, u, r⟩)) (PMF.pure_map ..) (PMF.pure_map ..)]
  part := by
    rintro l ⟨⟨w, σ, who⟩, T⟩ ⟨⟨_, τ, _⟩, _⟩ k _ t ⟨⟨⟨⟩, ⟨⟩, ⟨⟩⟩, u, r⟩
    simp only [Program.simulator, Sites.program, before, Kits.program, Kits.programs, Program.all]
    obtain _ | i := S.turns.place w k
    · exact .of (.pure (by exact ⟨rfl, ⟨rfl, rfl, rfl⟩, u, r⟩)) (PMF.pure_map ..) (PMF.pure_map ..)
    simp only [Option.elim_some]
    obtain _ | e := who[i]?
    · exact .of (.pure (by exact ⟨rfl, ⟨rfl, rfl, rfl⟩, u, r⟩)) (PMF.pure_map ..) (PMF.pure_map ..)
    simp only [Option.elim_some, answeredBy_map', PMF.map_comp]
    refine ((r e).part T _ t).map fun a b k => ⟨k.1, ⟨rfl, rfl, k.2.1⟩, u, fun j => ?_⟩
    by_cases c : j = e
    · subst c; simpa using k.2.2
    · simpa [c] using r j
  batch := by
    rintro l ⟨⟨w, σ, who⟩, T⟩ ⟨⟨_, τ, _⟩, _⟩ m _ x ⟨⟨⟨⟩, ⟨⟩, ⟨⟩⟩, u, r⟩
    simp only [Program.simulator, Sites.program, before, Kits.program, Kits.programs, Program.all, whole, sites]
    obtain ⟨e, v⟩ | no := S.turns.pass w m; swap
    · erw [PMF.pure_map, PMF.pure_bind, idle]
      exact .pure ⟨rfl, by simp, ⟨rfl, rfl, rfl⟩, List.forall_mem_append.2 ⟨u, by simp [ins]⟩, fun e => ⟨by erw [List.map_append]; exact (r e).1.idle (by simp [only]), (r e).2⟩⟩
    simp only [Sum.elim_inl, answeredBy_map', PMF.map_comp, PMF.bind_map, comp_def, draws_seats]
    have := (r e).batch T (h e) v (m.2.map fun _ => ()) x
    rw [Option.map_map] at this
    refine .of (this.map (g := fun z => ((z.1.1, fun i v => (z.1.2.1 i v).map (Prod.map id (e.val, ·)), (S.turns.next w m, update τ e z.1.2.2.1, who ++ [e]), z.1.2.2.2), z.2.map (Prod.map id (e.val, ·)))) fun a b k => ?_) rfl
      (by simp only [whole, PMF.map_bind, PMF.map_comp]; rfl)
    refine ⟨k.1, k.2.1.trans (by simp only [List.map_map]; rfl), ⟨rfl, rfl, k.2.2.1⟩, List.forall_mem_append.2 ⟨u, List.forall_mem_map.2 (List.forall_mem_map.2 fun z s => k.2.2.2.1.2 _ (List.mem_append_right _ (List.mem_map_of_mem s)))⟩, fun j => ?_⟩
    by_cases c : j = e
    · subst c; erw [List.map_append]; simp only [only, comp_def, List.map_map, update_self, Prod.map, if_true]; exact k.2.2.2
    · dsimp only; erw [update_of_ne c, update_of_ne c, List.map_append]; exact ⟨(r j).1.idle (by simp [only, Fin.val_ne_of_ne (Ne.symm c)]), (r j).2⟩
  lay l m l' σ τ r u := ⟨r.1, fun x a => r.2.1 x (by simp only [List.mem_append, List.mem_cons] at a ⊢; tauto), fun e => ⟨by
    erw [List.map_append]; exact Above.lay (by have := (r.2.2 e).1; erw [List.map_append] at this; exact this) (List.forall_mem_map.2 fun x a y b c => u x a y (only_in b) (only_in c)), (r.2.2 e).2⟩⟩
  rare τ m n z u i x := by
    simp only [sites] at u
    revert u; cases S.turns.pass τ.1.1 m <;> intro u
    · obtain ⟨y, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact .map (life_rare _ _ _ y v _ _)
    · cases (PMF.mem_support_pure_iff ..).1 u; exact .pure rfl
end FlashProve.Compiler.Later
