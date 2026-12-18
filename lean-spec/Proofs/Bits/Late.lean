-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Bits.Asking

/-! Zero knowledge under late corruptions for the service with bits, also if a public rule refuses some asks. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Bits
open Statements Proofs.Late Proofs.Wrapper
open FlashProve (Posting.Tree)
open FlashProve.Compiler (Ride.assoc)
open FlashProve.Compiler.Later (asking opens package part_some batch_eq toldByAsk)
variable {I : Interface} {A B C Out : Type}

/-- The service answers an ask only if the modes so far allow it. -/
@[reducible] def masked (live : List I.Mode → ℕ → Prop) (Y : Service I) : Service I where
  State := Y.State × List I.Mode
  start := Y.start >>= fun x => pure (x.1, x.2.1, x.2.2, [])
  batch s mode requests := Y.batch s.1 mode requests >>= fun x => pure (x.1, x.2.1, x.2.2, s.2 ++ [mode])
  ask s b what := if live s.2 b then Y.ask s.1 b what >>= fun x => pure (x.1, x.2, s.2) else pure (none, s)

/-- Two services make the same steps at a hash function. -/
structure Alike (Y Y' : Service I) (h : Hash) (R : Y.State → Y'.State → Prop) : Prop where
  start : Lift (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ R x.2.2 y.2.2) (Y.start.run h) (Y'.start.run h)
  batch : ∀ s s' mode requests, R s s' → Lift (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ R x.2.2 y.2.2) ((Y.batch s mode requests).run h) ((Y'.batch s' mode requests).run h)
  ask : ∀ s s' b what, R s s' → Lift (fun x y => x.1 = y.1 ∧ R x.2 y.2) ((Y.ask s b what).run h) ((Y'.ask s' b what).run h)

abbrev lateWorld (Y : Service I) := Y.keeping.world.withCorruptions fun state b i _ => pure (state.2[b]?.map (· i), state)

theorem Alike.steps {Y Y' : Service I} {h R} (c : Alike Y Y' h R) (sched) (D : Adversary I.withCorruptions) : ∀ n v s s' kept past, R s s' →
    ((lateWorld Y).steps sched D n v ((s, kept), past)).run h = ((lateWorld Y').steps sched D n v ((s', kept), past)).run h := by
  induction D with
  | stop => intros; rfl
  | query x next ih => exact fun n v s s' kept past r => ih _ _ _ _ _ _ _ r
  | sample x next ih => exact fun n v s s' kept past r => congrArg (PMF.bind _) (funext fun d => ih _ _ _ _ _ _ _ r)
  | ask i a next ih =>
    intro n v s s' kept past r
    rw [World.steps, World.steps]
    by_cases lt : i < past.length
    · refine (congrArg (RandomizedAlgorithm.run h) ((congrArg (· >>= _) (if_pos lt)).trans ((bind_assoc ..).trans (bind_assoc ..)))).trans
        (Eq.trans ?_ (congrArg (RandomizedAlgorithm.run h) ((congrArg (· >>= _) (if_pos lt)).trans ((bind_assoc ..).trans (bind_assoc ..)))).symm)
      refine (RandomizedAlgorithm.run_bind ..).trans (Eq.trans (c.ask _ _ i a r _ _ _ ?_) (RandomizedAlgorithm.run_bind ..).symm)
      rintro ⟨_, _⟩ ⟨_, _⟩ ⟨⟨⟩, r⟩; exact ih _ _ _ _ _ _ _ r
    · refine (congrArg (RandomizedAlgorithm.run h) (congrArg (· >>= _) (if_neg lt))).trans (Eq.trans ?_ (congrArg (RandomizedAlgorithm.run h) (congrArg (· >>= _) (if_neg lt))).symm)
      exact ih _ _ _ _ _ _ _ r
  | nextBatch next ih =>
    rintro (_ | n) v s s' kept past r
    · rfl
    rw [World.steps, World.steps]
    obtain _ | ⟨mode | ⟨j, i⟩, members⟩ := sched v
    · rfl
    · refine (congrArg (RandomizedAlgorithm.run h) (((bind_assoc ..).trans (bind_assoc ..)).trans (bind_assoc ..))).trans
        (Eq.trans ?_ (congrArg (RandomizedAlgorithm.run h) (((bind_assoc ..).trans (bind_assoc ..)).trans (bind_assoc ..))).symm)
      refine (RandomizedAlgorithm.run_bind ..).trans (Eq.trans (c.batch _ _ mode _ r _ _ _ ?_) (RandomizedAlgorithm.run_bind ..).symm)
      rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟨⟩, ⟨⟩, r⟩; exact ih _ _ _ _ _ _ _ r
    · conv_lhs => enter [2]; dsimp only; enter [1]; dsimp only [lateWorld, World.withCorruptions]
      conv_rhs => enter [2]; dsimp only; enter [1]; dsimp only [lateWorld, World.withCorruptions]
      cases past[j]? <;> exact ih _ _ _ _ _ _ _ r

theorem late_of_alike {Y Y' : Service I} (c : ∀ h, ∃ R, Alike Y Y' h R) {S : LateSimulator I A B} {leak limits ε} (z : LateZeroKnowledgeBy S Y' leak limits ε) :
    LateZeroKnowledgeBy S Y leak limits ε := fun k le turns run few => by
  have e h : ((lateWorld Y).experiment run.scheduler run.adversary run.batchCount).run h = ((lateWorld Y').experiment run.scheduler run.adversary run.batchCount).run h := by
    obtain ⟨R, c⟩ := c h
    refine (congrArg (RandomizedAlgorithm.run h) ((bind_assoc ..).trans (bind_assoc ..))).trans (Eq.trans ?_ (congrArg (RandomizedAlgorithm.run h) ((bind_assoc ..).trans (bind_assoc ..))).symm)
    refine (RandomizedAlgorithm.run_bind ..).trans (Eq.trans (c.start _ _ _ ?_) (RandomizedAlgorithm.run_bind ..).symm)
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟨⟩, ⟨⟩, r⟩; exact c.steps _ _ _ _ _ _ _ _ r
  have : Prob ((lateWorld Y).experiment run.scheduler run.adversary run.batchCount) = Prob ((lateWorld Y').experiment run.scheduler run.adversary run.batchCount) := by
    funext E; simp only [Prob, e]
  refine (z k le turns run few).imp_left fun near => ?_
  exact (congrArg (statisticalDistance · _) this).trans_le near

theorem alike_masked (Y : Service I) (h) : Alike Y (masked (fun _ _ => True) Y) h fun s s' => s = s'.1 := by
  have same {α β : Type} {R : α → β → Prop} (a : RandomizedAlgorithm α) {f : α → β} (k : ∀ x, R x (f x)) : Lift R (a.run h) ((a >>= fun x => pure (f x)).run h) := fun _ u w e => by
    rw [RandomizedAlgorithm.run_bind, PMF.bind_bind]
    exact congrArg _ (funext fun x => (e _ _ (k x)).trans (PMF.pure_bind ..).symm)
  refine ⟨same _ fun _ => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ _ _ rfl; exact same _ fun _ => ⟨rfl, rfl, rfl⟩
  · rintro _ _ _ _ rfl; dsimp only; rw [if_pos trivial]; exact same _ fun _ => ⟨rfl, rfl⟩

section
variable [Inhabited I.Package] (Taken : I.Mode → ClientRequest → Prop) (live : List I.Mode → ℕ → Prop)
  (sched : ServiceView I.withBits.withCorruptions → Option (Batch I.withBits.withCorruptions.Mode))

abbrev left (p : Option (srcI I.withBits).later.Part) : Option Bytes := p.bind (·.getLeft?)

/-- The packages of the corrupted requests, and then their openings. -/
def twice (k : ℕ) (b : Batch I.Mode) (f : List I.withBits.Package → Posting.Tree (srcI I.withBits).later Out) : Posting.Tree (srcI I.withBits).later Out :=
  asking k ((marks b).map (·.2)) fun got => slots (J := (srcI I.withBits).later) .inl left k (wants Taken b) fun opened => f ((got.map (·.1)).zip opened)

def turnTree (o : Out) (past : List (Batch I.Mode)) (go : Shown I.withBits.withCorruptions → List (Batch I.Mode) → Posting.Tree (srcI I.withBits).later Out) :
    Batch I.withBits.withCorruptions.Mode → Posting.Tree (srcI I.withBits).later Out
  | ⟨.inl mode, members⟩ => .nextBatch o (srcB ⟨mode, members⟩) fun y => twice Taken past.length ⟨mode, members⟩ fun got =>
      go (.inl mode, some y.2.1, (Batch.corrupted ⟨mode, members⟩).zipIdx.map fun m => (m.1, got.getD m.2 default)) (past ++ [⟨mode, members⟩])
  | ⟨.inr (b, i), _⟩ => past[b]?.elim (go (.inr (b, i), none, []) past) fun x => twice Taken b (only x i) fun got =>
      go (.inr (b, i), none, (only x i).corrupted.zip got.head?.toList) past

def lateTree : Adversary I.withBits.withCorruptions → ℕ → ServiceView I.withBits.withCorruptions → List (Batch I.Mode) →
    Posting.Tree (srcI I.withBits).later (ServiceView I.withBits.withCorruptions)
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x k, n, v, past => .query x fun d => lateTree (k d) n { v with trace := v.trace ++ [(x, d)] } past
  | .sample b k, n, v, past => .sample b fun d => lateTree (k d) n { v with randomSamples := v.randomSamples ++ [d.val] } past
  | .ask b a k, n, v, past => if b < past.length ∧ live (past.map (·.mode)) b then .askPart b (.inl a) fun p =>
        lateTree (k (left p)) n { v with asks := v.asks ++ [(b, a, left p)] } past
      else lateTree (k none) n { v with asks := v.asks ++ [(b, a, none)] } past
  | .nextBatch k, n + 1, v, past => (sched v).elim (.stop v) <| turnTree Taken v past fun s past =>
      lateTree (k s) n { v with batches := v.batches ++ [s] } past

theorem twice_ok {P log k l q p s most} (lt : k < s) {b : Batch I.Mode} (short : (b.members.map (·.1)).length ≤ most) (f : _ → Posting.Tree (srcI I.withBits).later Out) (u : ∀ y, Ok P log (f y) l q p s) :
    Ok P log (twice Taken k b f) l q (p + (most + most)) s :=
  (asking_ok (I := I.withBits) lt _ _ fun _ => slots_ok lt _ _ fun _ => u _).mono (by have := marks_le b; have := wants_le Taken b; omega)

variable {sched} {admits : I.Mode → List ClientRequest → Prop} {k : ℕ}
  (fits : ∀ v, ∀ b ∈ sched v, ∀ mode, b.mode = .inl mode → admits mode (b.members.map (·.1)))
  (few : ∀ v, ∀ b ∈ sched v, b.mode.isLeft → v.batches.countP (·.1.isLeft) < k)

include fits in
theorem late_ok {most} (short : ∀ m l, admits m l → l.length ≤ most) (D : Adversary I.withBits.withCorruptions) : ∀ n v (past : List (Batch I.Mode)) q p s,
    D.Bounded q p s → (∀ b ∈ past, admits b.mode (b.members.map (·.1))) →
    Ok (fun b => admits b.mode ((b.members.map (·.1)).map pageRequest)) (·.trace) (lateTree Taken live sched D n v past) v.trace q (p + n * (most + most)) past.length := by
  induction D with
  | stop => intros; rfl
  | query x next ih => exact fun n v past q p s b a => ⟨b.1, fun d => ih d _ _ _ _ _ _ (b.2 d) a⟩
  | sample x next ih => exact fun n v past q p s b a d => ih d _ _ _ _ _ _ (b d) a
  | ask i what next ih =>
    intro n v past q p s b a
    have := b.1
    rw [lateTree]
    split
    · next c => exact ⟨by omega, c.1, fun d => (ih _ _ { v with asks := _ } _ _ _ _ (b.2.2 _) a).mono (by omega)⟩
    · exact (ih _ _ { v with asks := _ } _ _ _ _ (b.2.2 _) a).mono (by omega)
  | nextBatch next ih =>
    rintro (_ | n) v past q p s b a
    · rfl
    rw [lateTree, Nat.succ_mul, ← add_assoc]
    cases e : sched v with
    | none => rfl
    | some t =>
      obtain ⟨mode | ⟨j, i⟩, members⟩ := t
      · have ad := fits _ _ e _ rfl
        refine ⟨rfl, (congrArg (admits mode) (srcB_requests ⟨mode, members⟩)).mpr ad, fun y => twice_ok Taken (Nat.lt_succ_self _) (short _ _ ad) _ fun got => ?_⟩
        have := fun y w => ih y n { v with batches := w } (past ++ [⟨mode, members⟩]) _ _ _ (b _) (List.forall_mem_append.2 ⟨a, by simpa using ad⟩)
        rw [List.length_append] at this
        exact this _ _
      · rw [Option.elim_some, turnTree]
        cases u : past[j]? with
        | none => exact (ih _ n { v with batches := _ } _ _ _ _ (b _) a).mono (Nat.le_add_right ..)
        | some x =>
          rw [Option.elim_some]
          refine twice_ok Taken (List.getElem?_eq_some_iff.1 u).1 ?_ _ fun got => ?_
          · rw [only_requests]; exact short _ _ (a _ (List.mem_of_getElem? u))
          · exact ih _ _ { v with batches := _ } _ _ _ _ (b _) a

abbrev Made (I : Interface) := Batch I.Mode × (ℕ → I.Package) × List Bytes
def Made.bare (x : Made I) : Batch I.withBits.Mode × (ℕ → I.withBits.Package) := (x.1, fun i => (x.2.1 i, none))
def Made.full (x : Made I) (i : ℕ) : I.withBits.Package := (x.2.1 i, handed Taken x.1 x.2.2 i)
def Made.opened (x : Made I) (s : ℕ) : Option Bytes := x.2.2[s]?

theorem twice_real (Z : Service I) (what listed) {l : List (Made I)} {j x} (e : l[j]? = some x) {b : Batch I.Mode} (mode : b.mode = x.1.mode)
    (same : b.members.map (·.1) = x.1.members.map (·.1)) (n) (σ : Z.State) (f : _ → Posting.Tree (srcI I.withBits).later Out) :
    (twice Taken j b f).out (unseated Z what listed).later.world n ((σ, l.map Made.opened), (l.map Made.bare).map heldOf) =
      (f ((marks b).map fun m => x.full Taken m.2)).out (unseated Z what listed).later.world n ((σ, l.map Made.opened), (l.map Made.bare).map heldOf) := by
  refine (asking_real (I := I.withBits) (unseated Z what listed) (x := x.bare) (by rw [List.getElem?_map, e]; rfl) same ..).trans
    ((slots_real (T := (unseated Z what listed).later) (u := fun i => x.2.2[i]?.map .inl) (fun i => ?_) ..).trans ?_)
  · refine congrArg (fun z => VerifiableInference.RandomizedOracleAlgorithm.done (Option.map _ z, _)) ?_
    dsimp only; rw [List.getElem?_map, e]; rfl
  rw [show (fun i : ℕ => left (I := I) (x.2.2[i]?.map .inl)) = (x.2.2[·]?) from funext fun i => by cases x.2.2[i]? <;> rfl, wants_handed Taken mode same, List.map_map, List.zip_map']
  rfl

include few in
theorem late_real (Z : Service I) (what listed) (D : Adversary I.withBits.withCorruptions) : ∀ n r v (σ : Z.State) (l : List (Made I)),
    v.batches.countP (·.1.isLeft) + r = k →
    ((lateWorld (masked (I := I.withBits) live (Z.withBits Taken what listed))).steps sched D n v
        ((((σ, l.map (·.2.2)), (l.map (·.1)).map (·.mode)), l.map (Made.full Taken)), l.map (·.1))).toSrc =
      (lateTree Taken live sched D n v (l.map (·.1))).out (unseated Z what listed).later.world r ((σ, l.map Made.opened), (l.map Made.bare).map heldOf) := by
  induction D with
  | stop => intros; rfl
  | query x next ih => exact fun n r v σ l e => congrArg (VerifiableInference.RandomizedOracleAlgorithm.query x) (funext fun d => ih d _ _ _ _ _ e)
  | sample x next ih => exact fun n r v σ l e => congrArg (VerifiableInference.RandomizedOracleAlgorithm.sample x) (funext fun d => ih d _ _ _ _ _ e)
  | ask i a next ih =>
    intro n r v σ l e
    rw [lateTree, World.steps]
    by_cases lt : i < (l.map (·.1)).length; swap
    · rw [if_neg fun c => lt c.1]
      refine (congrArg RandomizedAlgorithm.toSrc (congrArg (· >>= _) (if_neg lt))).trans ?_
      exact ih _ _ _ _ _ _ (by exact e)
    refine (congrArg RandomizedAlgorithm.toSrc ((congrArg (· >>= _) (if_pos lt)).trans ((bind_assoc ..).trans (bind_assoc ..)))).trans ?_
    by_cases c : live ((l.map (·.1)).map (·.mode)) i
    · rw [if_pos ⟨lt, c⟩]
      refine (congrArg RandomizedAlgorithm.toSrc (congrArg (· >>= _) (if_pos c))).trans ((ih _ _ r _ _ _ (by exact e)).trans ?_)
      have : (l.map (·.2.2))[i]?.bind (·[a]?) = left (I := I) (((l.map Made.opened)[i]?.bind (· a)).map .inl) := by
        rw [List.getElem?_map, List.getElem?_map]; obtain _ | x := l[i]?; · rfl
        show x.opened a = left ((x.opened a).map _); cases x.opened a <;> rfl
      rw [this]; rfl
    · rw [if_neg fun u => c u.2]
      exact (congrArg RandomizedAlgorithm.toSrc (congrArg (· >>= _) (if_neg c))).trans (ih _ _ r _ _ _ (by exact e))
  | nextBatch next ih =>
    rintro (_ | n) r v σ l e
    · rfl
    rw [lateTree, World.steps]
    cases u : sched v with
    | none => rfl
    | some t =>
      obtain ⟨mode | ⟨j, i⟩, members⟩ := t
      · have := few _ _ u rfl
        obtain _ | r := r; · omega
        refine (congrArg _ (((((bind_assoc ..).trans (bind_assoc ..)).trans (bind_assoc ..)).trans (bind_assoc ..)).trans (bind_assoc ..))).trans ((RandomizedAlgorithm.toSrc_bind ..).trans
          (Eq.trans ?_ (((Ride.assoc ..).trans (Ride.assoc ..)).trans (Ride.assoc ..)).symm))
        refine congr (congrArg (fun z => (Z.batch σ mode z).toSrc.bind) (srcB_requests ⟨mode, members⟩).symm) (funext fun y => ?_)
        refine (congrArg _ (bind_assoc ..)).trans ((RandomizedAlgorithm.toSrc_bind ..).trans (Eq.trans ?_ (Ride.assoc ..).symm))
        refine congr (congrArg (fun z => (Z.ask y.2.2 z what).toSrc.bind) ((List.length_map ..).trans (List.length_map ..).symm)) (funext fun a => ?_)
        let x : Made I := (⟨mode, members⟩, y.2.1, a.1.elim [] listed)
        have ask := fun f : _ → Posting.Tree (srcI I.withBits).later (ServiceView I.withBits.withCorruptions) => twice_real Taken Z what listed (l := l ++ [x])
          (j := (l.map (·.1)).length) (x := x) (by simp) (b := ⟨mode, members⟩) rfl rfl r a.2 f
        have step := fun z => ih (.inl mode, some y.1, z) n r { v with batches := v.batches ++ [(.inl mode, some y.1, z)] } a.2 (l ++ [x])
          (by simp only [List.countP_append]; simp; omega)
        simp only [List.map_append, List.map_singleton, show x.opened = _ from (opened_eq listed a.1).symm] at ask step
        refine Eq.trans ?_ ((ask _).trans (step _).symm).symm
        have : ((Batch.corrupted ⟨mode, members⟩).zipIdx.map fun m => (m.1, ((marks ⟨mode, members⟩).map fun m => x.full Taken m.2).getD m.2 default)) =
            (marks ⟨mode, members⟩).map fun m => (m.1.1, x.full Taken m.2) := by
          rw [corrupted_marks]
          refine List.ext_getElem (by simp) fun j u w => ?_
          rw [List.length_map] at w; simp [w]
        rw [this]; rfl
      · have step := fun z => ih (.inr (j, i), none, z) n r { v with batches := v.batches ++ [(.inr (j, i), none, z)] } σ l
          (by simp only [List.countP_append]; simpa using e)
        rw [Option.elim_some, turnTree]
        conv_lhs => enter [1]; dsimp only; enter [1]; dsimp only [lateWorld, World.withCorruptions]
        rw [List.getElem?_map]
        cases w : l[j]? with
        | none => exact step _
        | some x =>
          conv_rhs => rw [Option.map_some, Option.elim_some]
          refine Eq.trans ?_ ((twice_real Taken Z what listed w (b := only x.1 i) rfl (only_requests _ i) _ _ _).trans (step _).symm).symm
          have : (only x.1 i).corrupted.zip ((marks (only x.1 i)).map fun m => x.full Taken m.2).head?.toList =
              (only x.1 i).corrupted.zip ((l.map (Made.full Taken))[j]?.map (· i)).toList := by
            rw [corrupted_marks]
            have all := fun m => marks_only (b := x.1) (i := i) (m := m)
            generalize marks (only x.1 i) = y at all
            cases y; · rfl
            simp [w, all _ (.head _)]
          rw [this]; rfl

variable (X : VerifiableInference.ServiceSimulator (srcI I.withBits).later Unit (Option ℕ ⊕ Option (VerifiableInference.ClientRequest × C))) (dec : A → List (C × ℕ))

def both (k : ℕ) (mode : I.Mode) (requests : List ClientRequest) (told : List (C × ℕ)) (own : List (Option ℕ)) (σ : X.State) : PMF (List I.withBits.Package × X.State) :=
  (opens X k ((requests.map srcRequest).zip (told.map Prod.swap)) σ).bind fun y =>
    (reveal (J := (srcI I.withBits).later) left (fun s i c => X.part s k (.inl i) (.inl c)) (wanted Taken mode requests (told.map (·.2)) own) y.2).map fun z => ((y.1.map (·.1)).zip z.1, z.2)

@[reducible] def lateSim : LateSimulator I.withBits (A × List (Option ℕ)) (Option ℕ) where
  State := List I.Mode × X.State
  start count := (X.start count).map fun x => (x.1, x.2.1, [], x.2.2)
  query σ y := (X.query σ.2 y).map fun x => (x.1, σ.1, x.2)
  batch σ mode requests told := (X.batch σ.2 mode [] ()).bind fun x =>
    (both Taken X σ.1.length mode requests (dec told.1) told.2 x.2.2).map fun y => (x.1, (y.1.getD · default), σ.1 ++ [mode], y.2)
  ask σ k a told := if live σ.1 k then (X.part σ.2 k (.inl a) (.inl told)).map fun x => (left x.1, σ.1, x.2) else PMF.pure (none, σ)
  corrupt σ b _ requests told := σ.1[b]?.elim (PMF.pure (none, σ)) fun mode => (both Taken X b mode requests (dec told.1) told.2 σ.2).map fun y => (y.1.head?, σ.1, y.2)

variable {X dec} {leak : Batch I.Mode → PMF (A × List ℕ)} {aud : VerifiableInference.Batch I.Mode → List ℕ}
  {own : VerifiableInference.Batch I.Mode → VerifiableInference.ClientRequest → C}

variable (aud own) in
abbrev tells (b : VerifiableInference.Batch I.Mode) := toldByAsk (I := srcI I) (fun b (s : ℕ) => (aud b)[s]?) own b

theorem twice_ideal {c j} {past : List (Batch I.Mode)} {x b : Batch I.Mode} (e : past[j]? = some x) (same : b.members.map (·.1) = x.members.map (·.1))
    (n σ) (f : _ → Posting.Tree (srcI I.withBits).later Out) : let W := X.byAsk.world (fun b => PMF.pure ((), tells aud own b)) c
    (twice Taken j b f).out W n (σ, past.map fun b => tells aud own (srcB b)) =
      (both Taken X j b.mode b.corrupted ((marks b).map fun m => (own (srcB x) (srcRequest m.1.1), m.2)) (ownBits Taken b (aud (srcB x))) σ).bind fun y =>
        (f y.1).out W n (y.2, past.map fun b => tells aud own (srcB b)) := by
  intro W
  have at' : (past.map fun b => tells aud own (srcB b))[j]? = some (tells aud own (srcB x)) := by rw [List.getElem?_map, e]; rfl
  have first (g : _ → Posting.Tree (srcI I.withBits).later Out) : (asking j ((marks b).map (·.2)) g).out W n (σ, past.map fun b => tells aud own (srcB b)) =
      (opens X j ((b.corrupted.map srcRequest).zip (((marks b).map fun m => (own (srcB x) (srcRequest m.1.1), m.2)).map Prod.swap)) σ).bind fun y =>
        (g y.1).out W n (y.2, past.map fun b => tells aud own (srcB b)) := by
    have all := fun m => marks_at (m := m) same
    simp only [corrupted_marks, List.map_map, List.zip_map']
    generalize marks b = y at all
    induction y generalizing g σ with
    | nil => exact Eq.symm (PMF.pure_bind ..)
    | cons m y ih =>
      obtain ⟨_, u⟩ := all m (.head _)
      have t : tells aud own (srcB x) (.inr m.2) = .inr (some (srcRequest m.1.1, own (srcB x) (srcRequest m.1.1))) := by simp [toldByAsk, srcB, u]
      erw [List.map_cons, asking, FlashProve.Posting.Tree.out, part_some at', List.map_cons, opens, ← t]
      exact (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_bind ..).trans (congrArg _ (funext fun z => (PMF.bind_map ..).trans
        (ih z.2 (fun y => g (package z.1 :: y)) fun _ a => all _ (.tail _ a)).symm))))
  refine (first _).trans (Eq.symm ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => (PMF.bind_map ..).trans (Eq.symm ?_)))))
  rw [List.map_map, ← wanted_fst Taken b (aud (srcB x))]
  exact slots_ideal (X := X.byAsk) at' _ _ _ fun i d w s => congrArg (fun z => X.part s j (.inl i) (.inl z)) (wanted_bits Taken w)

include fits few in
theorem late_ideal (c) (leaks : ∀ x b : Batch I.Mode, admits x.mode (x.members.map (·.1)) → b.mode = x.mode → b.members.map (·.1) = x.members.map (·.1) →
      ∃ a, leak b = PMF.pure (a, aud (srcB x)) ∧ dec a = (marks b).map fun m => (own (srcB x) (srcRequest m.1.1), m.2))
    (D : Adversary I.withBits.withCorruptions) : ∀ n r v (σ : X.State) (past : List (Batch I.Mode)),
    (∀ b ∈ past, admits b.mode (b.members.map (·.1))) → v.batches.countP (·.1.isLeft) + r = k →
    (((lateSim Taken live X dec).perAsk.world (leakBySlot Taken leak) c).withCorruptions fun state b i x => do
        let (told, _) ← leakBySlot Taken leak x
        let (package, next) ← (lateSim Taken live X dec).perAsk.corrupt state.1 b i x.corrupted told
        pure (package, next, state.2)).steps sched D n v (((past.map (·.mode), σ), past.map fun b (s : ℕ) => (aud (srcB b))[s]?), past) =
      (lateTree Taken live sched D n v past).out (X.byAsk.world (fun b => PMF.pure ((), tells aud own b)) c) r (σ, past.map fun b => tells aud own (srcB b)) := by
  induction D with
  | stop => intros; rfl
  | query x next ih =>
    intro n r v σ past a e
    refine (((PMF.bind_bind ..).trans (PMF.bind_map ..)).trans (PMF.bind_map ..)).trans (Eq.trans ?_ (PMF.bind_map ..).symm)
    exact congrArg (PMF.bind _) (funext fun _ => (PMF.pure_bind ..).trans (ih _ _ _ _ _ _ a e))
  | sample x next ih => exact fun n r v σ past a e => congrArg (PMF.bind _) (funext fun _ => ih _ _ _ _ _ _ a e)
  | ask i what next ih =>
    intro n r v σ past a e
    rw [lateTree, World.steps]
    by_cases lt : i < past.length; swap
    · rw [if_neg fun c => lt c.1]
      exact (congrArg (· >>= _) (if_neg lt)).trans ((PMF.pure_bind ..).trans (ih _ _ _ _ _ _ a e))
    refine (congrArg (· >>= _) (if_pos lt)).trans ((PMF.bind_bind ..).trans ?_)
    conv_lhs => enter [1]; simp only [ServiceSimulator.world, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some]
    refine (PMF.bind_map ..).trans ?_
    by_cases c : live (past.map (·.mode)) i
    · rw [if_pos ⟨lt, c⟩]
      erw [FlashProve.Posting.Tree.out, part_some (t := tells aud own (srcB past[i])) (by simp [lt])]
      refine ((congrArg (PMF.bind · _) (if_pos c)).trans (PMF.bind_map ..)).trans (Eq.trans ?_ (PMF.bind_map ..).symm)
      exact congrArg (PMF.bind _) (funext fun _ => (PMF.pure_bind ..).trans (ih _ _ _ _ _ _ a (by exact e)))
    · rw [if_neg fun u => c u.2]
      exact ((congrArg (PMF.bind · _) (if_neg c)).trans (PMF.pure_bind ..)).trans ((PMF.pure_bind ..).trans (ih _ _ _ _ _ _ a (by exact e)))
  | nextBatch next ih =>
    rintro (_ | n) r v σ past a e
    · rfl
    rw [lateTree, World.steps]
    cases u : sched v with
    | none => rfl
    | some t =>
      obtain ⟨mode | ⟨j, i⟩, members⟩ := t
      · have := few _ _ u rfl
        have ad := fits _ _ u _ rfl
        obtain _ | r := r; · omega
        obtain ⟨told, lk, d⟩ := leaks ⟨mode, members⟩ ⟨mode, members⟩ ad rfl rfl
        replace lk := (leakBySlot_eq Taken leak _).trans ((congrArg (PMF.map _) lk).trans (PMF.pure_map ..))
        erw [Option.elim_some, turnTree, FlashProve.Posting.Tree.out, batch_eq rfl]
        refine ((PMF.bind_bind ..).trans (PMF.bind_bind ..)).trans (Eq.trans ?_ (PMF.bind_map ..).symm)
        refine (congrArg (PMF.bind · _) lk).trans ((PMF.pure_bind ..).trans ((PMF.bind_bind ..).trans ((PMF.bind_bind ..).trans
          (congrArg (PMF.bind _) (funext fun y => (PMF.bind_map ..).trans ?_)))))
        have ask := fun f : _ → Posting.Tree (srcI I.withBits).later (ServiceView I.withBits.withCorruptions) => twice_ideal Taken (X := X) (aud := aud) (own := own) (c := c)
          (past := past ++ [⟨mode, members⟩]) (j := past.length) (x := ⟨mode, members⟩) (b := ⟨mode, members⟩) (by simp) rfl r y.2.2 f
        have step := fun z τ => ih (.inl mode, some y.1, z) n r { v with batches := v.batches ++ [(.inl mode, some y.1, z)] } τ (past ++ [⟨mode, members⟩])
          (List.forall_mem_append.2 ⟨a, by simpa using ad⟩) (by simp only [List.countP_append]; simp; omega)
        simp only [List.map_append, ← d] at ask step
        refine Eq.symm ((ask _).trans (congr (congrArg (fun t => (both Taken X t mode _ _ _ _).bind) (List.length_map ..).symm) (funext fun z => Eq.symm ?_)))
        exact (PMF.pure_bind ..).trans ((PMF.pure_bind ..).trans (step _ _))
      · have step := fun z τ => ih (.inr (j, i), none, z) n r { v with batches := v.batches ++ [(.inr (j, i), none, z)] } τ past a
          (by simp only [List.countP_append]; simpa using e)
        rw [Option.elim_some, turnTree]
        conv_lhs => dsimp only; enter [1]; dsimp only [World.withCorruptions]
        cases w : past[j]? with
        | none => exact (PMF.pure_bind ..).trans (step _ _)
        | some x =>
          obtain ⟨told, lk, d⟩ := leaks x (only x i) (a _ (List.mem_of_getElem? w)) rfl (only_requests ..)
          replace lk := (leakBySlot_eq Taken leak _).trans ((congrArg (PMF.map _) lk).trans (PMF.pure_map ..))
          conv_rhs => rw [Option.elim_some]
          refine Eq.trans ?_ (twice_ideal Taken w (only_requests _ i) _ _ _).symm
          rw [← d]
          have m : (past.map (·.mode))[j]? = some x.mode := by rw [List.getElem?_map, w]; rfl
          refine ((PMF.bind_bind ..).trans (PMF.bind_bind ..)).trans ((congrArg (PMF.bind · _) lk).trans ((PMF.pure_bind ..).trans
            ((PMF.bind_bind ..).trans ((congrArg (fun z => PMF.bind (Option.elim z _ _) _) m).trans ((PMF.bind_map ..).trans (congrArg (PMF.bind _) (funext fun y => ?_)))))))
          exact (PMF.pure_bind ..).trans ((PMF.pure_bind ..).trans (step _ _))
end

theorem upgrade_masked (package : I.Package) {S : ServiceSimulator I A (List ℕ)} (tell : I.Mode → List (C × ℕ) → A) (dec : A → List (C × ℕ)) {what listed}
    (h : PageOpensBits S (fun m c => tell m c.zipIdx) what listed) (Taken : I.Mode → ClientRequest → Prop) (live : List I.Mode → ℕ → Prop) :
    ∃ S' : LateSimulator I.withBits (A × List (Option ℕ)) (Option ℕ), ∀ {Z leak} {limits : Limits I.Mode} {ε}, ZeroKnowledgeBy S Z leak limits ε → Splits leak limits.admits tell dec →
      limits.batches ≤ 2 ^ 30 → limits.queries ≤ 2 ^ 64 → limits.batches ≤ limits.asks →
      LateZeroKnowledgeBy S'.perAsk (masked (I := I.withBits) live (Z.withBits Taken what listed)) (leakBySlot Taken leak) limits (ε + 1 / 2 ^ 192 + bitsError limits.batches) := by
  letI : Inhabited I.Package := ⟨package⟩
  obtain ⟨O, g, u, f⟩ := h
  let X := (FlashProve.Compiler.Later.kept (O.unseated u.opens (2 ^ 24))).simulator
  refine ⟨lateSim Taken live X dec, ?_⟩
  rintro Z leak ⟨admits, batches, queries, asks⟩ ε zk ⟨own, aud, split⟩ short asked room k le real simulated turns run few
  letI : Lifetime := ⟨2 ^ 30, by norm_num, le_rfl⟩
  let aud' (b : VerifiableInference.Batch I.Mode) := aud b.mode ((b.members.map (·.1)).map pageRequest)
  let own' (b : VerifiableInference.Batch I.Mode) r := own b.mode ((b.members.map (·.1)).map pageRequest) (pageRequest r)
  have late := FlashProve.Compiler.Later.laterByAsk (g.unseated f).kept rfl (now := fun _ => ()) (bitCheck := fun b (s : ℕ) => (aud' b)[s]?) (own := own')
    (FlashProve.Compiler.Later.unseated_hides (u.hides (fun _ _ _ => trivial) room (src_hides zk) (asks + run.batchCount * (2 ^ 32 + 2 ^ 32)))) (fun b a => by
      have e : (pageBatch (FlashProve.Compiler.Later.everyone b)).members.map (·.1) = (b.members.map (·.1)).map pageRequest := by
        rw [pageBatch_requests, FlashProve.Compiler.Later.everyone_members]
      obtain ⟨u, v, -⟩ := split (pageBatch (FlashProve.Compiler.Later.everyone b)) (by rw [e]; exact a)
      refine ⟨by simpa [pageBatch, FlashProve.Compiler.Later.everyone] using u, (congrArg (PMF.map _) v).trans ((PMF.pure_map ..).trans ?_)⟩
      rw [e]
      simp [aud', own', marks, pageBatch, FlashProve.Compiler.Later.everyone, List.zipIdx_map, List.filter_map, Function.comp_def, Prod.map_def]) ⟨short, asked⟩
  replace late : VerifiableInference.ZeroKnowledgeBy (I := (srcI I.withBits).later) X.byAsk (unseated Z what listed).later (fun b => PMF.pure ((), tells aud' own' b))
      ⟨fun m r => admits m (r.map pageRequest), batches, queries, asks + run.batchCount * (2 ^ 32 + 2 ^ 32)⟩ (ε + price queries batches + 1 / 2 ^ 192) :=
    Eq.mp (congrArg (VerifiableInference.ZeroKnowledgeBy _ _ · _ _) (funext fun b => congrArg (PMF.pure <| Prod.mk _ ·) (funext fun a => by cases a <;> rfl))) late
  let root c p := lateTree Taken live run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p } []
  have close := trees late (·.trace) root
    (fun c p => late_ok Taken live (admits := admits) run.fits (fun m l a => by simpa using (split ⟨m, l.map (·, true)⟩ (by simpa [Function.comp_def] using a)).1) _ _
      { commitment := c, published := p } [] _ _ _ (run.bounded c p) nofun) le
  have r : (real.experiment run.scheduler run.adversary run.batchCount).toSrc = play (unseated Z what listed).later.world root k := by
    refine (congrArg _ ((((bind_assoc ..).trans (bind_assoc ..)).trans (bind_assoc ..)).trans (bind_assoc ..))).trans ((RandomizedAlgorithm.toSrc_bind ..).trans (Eq.trans ?_ ((Ride.assoc ..).trans (Ride.assoc ..)).symm))
    exact congrArg (VerifiableInference.RandomizedOracleAlgorithm.bind _) (funext fun y => late_real Taken live few Z what listed _ _ _ _ _ [] (zero_add _))
  have i : simulated.experiment run.scheduler run.adversary run.batchCount =
      play (VerifiableInference.ServiceSimulator.world (I := (srcI I.withBits).later) X.byAsk (fun b => PMF.pure ((), tells aud' own' b)) k) root k := by
    refine (((PMF.bind_bind ..).trans (PMF.bind_map ..)).trans (PMF.bind_map ..)).trans (Eq.trans ?_ (PMF.bind_map ..).symm)
    refine congrArg (PMF.bind _) (funext fun y => (PMF.pure_bind ..).trans
      (late_ideal Taken live (admits := admits) run.fits few k (fun x b a m same => ?_) _ _ _ _ _ [] nofun (zero_add _)))
    obtain ⟨-, u, v⟩ := split b (by rwa [m, same])
    simp only [aud', own', srcB_requests, page_src]
    rw [m, same] at u v
    exact ⟨_, u, v⟩
  rw [← r, ← i, funext (prob_toSrc _)] at close
  refine close.imp_left (·.trans ?_)
  rw [add_right_comm]
  exact add_le_add le_rfl (price_le asked le_rfl (short.trans (by norm_num)))

theorem upgrade (package : I.Package) {S : ServiceSimulator I A (List ℕ)} (tell : I.Mode → List (C × ℕ) → A) (dec : A → List (C × ℕ)) {what listed}
    (h : PageOpensBits S (fun m c => tell m c.zipIdx) what listed) (Taken : I.Mode → ClientRequest → Prop) :
    ∃ S' : LateSimulator I.withBits (A × List (Option ℕ)) (Option ℕ), ∀ {Z leak} {limits : Limits I.Mode} {ε}, ZeroKnowledgeBy S Z leak limits ε → Splits leak limits.admits tell dec →
      limits.batches ≤ 2 ^ 30 → limits.queries ≤ 2 ^ 64 → limits.batches ≤ limits.asks →
      LateZeroKnowledgeBy S'.perAsk (Z.withBits Taken what listed) (leakBySlot Taken leak) limits (ε + 1 / 2 ^ 192 + bitsError limits.batches) :=
  (upgrade_masked package tell dec h Taken fun _ _ => True).imp fun _ k _ _ _ _ a b c d e => late_of_alike (fun h => ⟨_, alike_masked _ h⟩) (k a b c d e)

end Proofs.Bits
