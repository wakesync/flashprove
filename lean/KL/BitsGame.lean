-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BitsGame.lean: a service that hands each served client the opening of its slot and opens single slots at an ask, and one step that carries zero knowledge and completeness over to it. After KL/SlotAskGame and KL/LaterCore. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.SlotAskGame
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference
open FlashProve FlashProve.Compiler
variable {I : Interface} {A B X C : Type}
/-- A package holds the opening of the client's slot. An ask names a slot and gets its opening. -/
abbrev Interface.withBits (I : Interface) (X : Type) : Interface := { I with Package := I.Package × Option X, Ask := ℕ, Part := X }
variable (ask : I.Ask) (piece : I.Part → ℕ → Option X) (seat : I.Package → Option ℕ)
/-- **The service**: with each batch it makes the openings of all slots, hands each served client that of its slot, and keeps them for asks, which serve the check without texts. Clients and askers are one adversary. -/
def Service.withBits (service : Service I) : Service (I.withBits X) where
  State := service.State × List (ℕ → Option X)
  start := service.start.bind fun x => .done (x.1, x.2.1, x.2.2, [])
  batch σ mode requests := (service.batch σ.1 mode requests).bind fun made => (service.part made.2.2 σ.2.length ask).bind fun all => let opened slot := all.1.bind (piece · slot)
    .done (made.1, fun i => (made.2.1 i, (seat (made.2.1 i)).bind opened), all.2, σ.2 ++ [opened])
  part σ turn slot := .done (σ.2[turn]?.bind (· slot), σ)
/-- **The leak**: a batch also tells the bits at the slots of the corrupted clients that are served. The simulator gets the bits of a slot when it is asked (perAsk). -/
def bitsLeak {Mode : Type} (served : A → List ℕ) (bit : B → ℕ → C) (leak : Batch Mode → PMF (A × B)) (batch : Batch Mode) : PMF ((A × (ℕ → Option C)) × (ℕ → C)) :=
  (leak batch).map fun told => ((told.1, fun slot => if slot ∈ served told.1 then some (bit told.2 slot) else none), bit told.2)
/-- How a simulator opens one slot of a turn, given its bits and a salt: the opening, and the hash value to set. -/
abbrev ServiceSimulator.Opens (S : ServiceSimulator I A B) (X C : Type) : Type := S.State → (turn slot : ℕ) → C → Option (Bytes → X × (S.State → S.State))
variable {S : ServiceSimulator I A B} (opens : S.Opens X C) (most : ℕ)
namespace ServiceSimulator.Opens
abbrev Openings (S : ServiceSimulator I A B) (X C : Type) : Type := S.State × List (ℕ → C → Option (Bytes → X × (S.State → S.State))) × (ℕ → ℕ → Option X)
def fresh (σ : Openings S X C) (turn : ℕ) (told : ℕ → Option C) (salt : ℕ → Bytes) (slot : ℕ) : Option (X × (S.State → S.State)) :=
  if σ.2.2 turn slot = none then ((told slot).bind fun bits => σ.2.1[turn]?.bind (· slot bits)).map (· (salt slot)) else none
def uncovered (σ : Openings S X C) (turn : ℕ) (told : ℕ → Option C) (salt : ℕ → Bytes) : Openings S X C := let new := fresh σ turn told salt
  ((List.range most).foldl (fun τ slot => (new slot).elim τ (·.2 τ)) σ.1, σ.2.1, Function.update σ.2.2 turn fun slot => (σ.2.2 turn slot).or ((new slot).map (·.1)))
/-- It opens the slots whose bits it is told, each once, under new salts. -/
def reveal (σ : Openings S X C) (turn : ℕ) (told : ℕ → Option C) : PMF (Openings S X C) := (lawOf (drawList most 32)).map (uncovered most σ turn told)
def core : ServiceSimulator (I.withBits X) (A × (ℕ → Option C)) C where
  State := Openings S X C
  start n := (S.start n).map fun x => (x.1, x.2.1, x.2.2, [], fun _ _ => none)
  query σ y := (S.query σ.1 y).map fun x => (x.1, x.2, σ.2)
  batch σ mode requests told := (S.batch σ.1 mode requests told.1).bind fun made => let turn := σ.2.1.length
    (reveal most (made.2.2, σ.2.1 ++ [opens made.2.2 turn], σ.2.2) turn fun slot => if ∃ i < requests.length, seat (made.2.1 i) = some slot then told.2 slot else none).map fun τ =>
      (made.1, fun i => (made.2.1 i, (seat (made.2.1 i)).bind (τ.2.2 turn)), τ)
  part σ turn slot bits := (reveal most σ turn fun other => if other = slot then some bits else none).map fun τ => (τ.2.2 turn slot, τ)
/-- **The simulator**: the one below is never asked for openings. An input that was asked keeps its answer. -/
def simulator [Inhabited I.Package] : ServiceSimulator (I.withBits X) (A × (ℕ → Option C)) (ℕ → C) := ((core seat opens most).extend (Star.same _).remembering).perAsk
end ServiceSimulator.Opens
end VerifiableInference
namespace FlashProve.Compiler.Bits
open VerifiableInference Prob Later Posting OwnSlot Function Star ServiceSimulator.Opens
local notation "Batch" => VerifiableInference.Batch
variable {I : Interface} {A B X C : Type}
abbrev salt : PMF Bytes := lawOf (drawBytes 32)
def Hit (y : BitString) : Set Bytes := {salt | HasUse [24, 26] y ∧ Heads y salt}
theorem hit_rare (y) : eventProbability salt (Hit y) ≤ 1 / 256 ^ 32 := Twin.drawBytes_le fun s a s' b u v => a.2.one b.2 (u.trans v.symm)
/-- New salts. -/
def Unused (most : ℕ) (Z : Set Bytes) (x : List Bytes) : Prop := x.length = most + most ∧ x.Nodup ∧ (∀ a ∈ x, a ∉ Z) ∧ ∀ a ∈ x, a.length = 32
/-- **The simulator can open slot by slot.** "Ahead K Z H σ τ": σ has opened the turns K and τ none; they differ only at inputs under the salts Z; H has values that τ can still set, by salt. -/
structure Sealed (S : ServiceSimulator I A B) (ask : I.Ask) (piece : I.Part → ℕ → Option X) (seat : I.Package → Option ℕ) (ok : A → Prop) (served : A → List ℕ) (bit : B → ℕ → C) (most : ℕ) where
  opens : S.Opens X C
  Ahead : Set ℕ → Set Bytes → Set (Bytes × (S.State → S.State)) → S.State → S.State → Prop
  mono : ∀ {K Z H K' Z' H' σ τ}, Ahead K Z H σ τ → K ⊆ K' → Z ⊆ Z' → H' ⊆ H → Ahead K' Z' H' σ τ
  start : ∀ n, Over (S.start n) (S.start n) fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ Ahead ∅ ∅ ∅ a.2.2 b.2.2
  query : ∀ {K Z H σ τ} y, Ahead K Z H σ τ → (∀ x ∈ Z, x ∉ Hit y) → Over (S.query σ y) (S.query τ y) fun a b => a.1 = b.1 ∧ Ahead K Z H a.2 b.2
  batch : ∀ {K Z H σ τ} m l a, Ahead K Z H σ τ → Over (S.batch σ m l a) (S.batch τ m l a) fun u v => u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ Ahead K Z H u.2.2 v.2.2
  seats : ∀ τ m l a, ok a → ∀ v ∈ (S.batch τ m l a).support, ∀ i, ∀ s ∈ seat (v.2.1 i), s ∈ served a
  part : ∀ {K Z H σ τ} k b, Ahead K Z H σ τ → k ∉ K → Over (S.part σ k ask b) (draws (List.replicate (most + most) salt)) fun u x => Unused most Z x →
    (∀ s, u.1.bind (piece · s) = (opens τ k s (bit b s)).map (· (x.getD s []) |>.1)) ∧
    Ahead (insert k K) (Z ∪ {a | a ∈ x}) ({e ∈ H | e.1 ∉ x} ∪ {e | ∃ s, ∃ f ∈ opens τ k s (bit b s), e = (x.getD s [], (f (x.getD s [])).2)}) u.2 τ
  few : ∀ τ k s c, (opens τ k s c).isSome → s < most
  lay : ∀ {K Z H σ τ x m}, Ahead K Z H σ τ → (x, m) ∈ H → Ahead K (Z \ {x}) H σ (m τ)
variable {S : ServiceSimulator I A B} {ask : I.Ask} {piece : I.Part → ℕ → Option X} {seat : I.Package → Option ℕ} {ok : A → Prop} {served : A → List ℕ} {bit : B → ℕ → C} {most : ℕ}
/-- The simulator of the service with bits. -/
abbrev Sealed.simulator [Inhabited I.Package] (g : Sealed S ask piece seat ok served bit most) := ServiceSimulator.Opens.simulator seat g.opens most
def joined (seat : I.Package → Option ℕ) (s : Shown I) (opened : ℕ → Option X) : Shown (I.withBits X) := (s.1, s.2.1, s.2.2.map fun own => (own.1, own.2, (seat own.2).bind opened))
/-- Each view is made of a view of the service below, in which each turn's openings were asked once. -/
def Shows (ask : I.Ask) (piece : I.Part → ℕ → Option X) (seat : I.Package → Option ℕ) (below : ServiceView I) (view : ServiceView (I.withBits X)) : Prop :=
  (view.commitment, view.published) = (below.commitment, below.published) ∧ ∃ all : List (Option I.Part), all.length = below.batches.length ∧
    view.batches = below.batches.zipWith (fun s p => joined seat s fun slot => p.bind (piece · slot)) all ∧ (∀ turn, ∀ p ∈ all[turn]?, (turn, ask, p) ∈ below.parts) ∧
    ∀ e ∈ view.parts, e.2.2 = all[e.1]?.bind (·.bind (piece · e.2.1))

/-! ## Proofs -/
section
variable {α : Type}
theorem draws_mem {p : PMF α} : ∀ {n z}, z ∈ (draws (List.replicate n p)).support → ∀ x ∈ z, x ∈ p.support
  | 0, _, m => by cases (PMF.mem_support_pure_iff ..).1 m; nofun
  | n + 1, _, m => by
    obtain ⟨_, a, u⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨_, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    exact List.forall_mem_cons.2 ⟨a, draws_mem v⟩
theorem draws_block {β : Type} (p : PMF α) {m a n b : ℕ} (e : m = a + (n + b)) (f : List α → β) : (draws (List.replicate n p)).map f = (draws (List.replicate m p)).map fun y => f ((y.drop a).take n) := by
  simp only [e, List.replicate_add, draws_append, PMF.map_bind, PMF.map_comp, comp_def]
  have each {γ δ : Type} {μ : PMF γ} {k k' : γ → PMF δ} (e : ∀ x ∈ μ.support, k x = k' x) : μ.bind k = μ.bind k' := ProofService.bind_congr_support _ e
  refine Eq.symm ((each (k' := fun _ => (draws (List.replicate n p)).map f) fun u m => each (k' := PMF.pure ∘ f) fun v m' => ?_).trans (PMF.bind_const ..))
  have := draws_length m; have := draws_length m'
  rw [show (fun x => f (((u ++ (v ++ x)).drop a).take n)) = fun _ => f v from funext fun x => by simp_all]; exact PMF.map_const ..
end
/-- Wherever the tree may end, its output and the view are related. -/
def Ends (E : X → ServiceView I → Prop) : Posting.Tree I X → ServiceView I → Prop
  | .stop out, u => E out u
  | .query x k, u => ∀ d, Ends E (k d) { u with queryLog := u.queryLog ++ [(x, d)] }
  | .sample _ k, u => ∀ d, Ends E (k d) { u with randomSamples := u.randomSamples ++ [d.val] }
  | .nextBatch out _ k, u => E out u ∧ ∀ s, Ends E (k s) { u with batches := u.batches ++ [s] }
  | .askPart i a k, u => ∀ p, Ends E (k p) { u with parts := u.parts ++ [(i, a, p)] }
open Posting in
theorem holdsViaTree {s : Service I} {limits Q} (k : HoldsInEveryRun s limits Q) (root : Commitment → I.Published → Posting.Tree I X) {n} (few : n ≤ limits.batches) {E : X → ServiceView I → Prop}
    (ok : ∀ c p, (root c p).Batches (fun b => limits.admits b.mode (b.members.map (·.1))) ∧ (root c p).erase.Bounded limits.queries limits.parts 0) (ends : ∀ c p, Ends E (root c p) { commitment := c, published := p }) (h) :
    ∀ x ∈ ((s.world.start >>= fun y => (root y.1 y.2.1).out s.world n y.2.2).run h).support, ∃ u, Q h u ∧ E x u := fun x seen => by
  rw [← Extending.experiment_back, Extending.run_map] at seen
  obtain ⟨u, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 seen
  refine ⟨u, k ⟨scheduler root, fun c p => (root c p).erase, n, fun v b m => Tree.replay_batch _ (ok _ _).1 _ _ _ _ b m, fun c p => (ok c p).2, few⟩ h u m, ?_⟩
  have step {α β} {a : RandomizedOracleAlgorithm α} {f : α → RandomizedOracleAlgorithm β} {y} (m : y ∈ ((a.bind f).run h).support) : ∃ x, y ∈ ((f x).run h).support := by rw [Ride.run_bind] at m; exact ((PMF.mem_support_bind_iff ..).1 m).imp fun _ => And.right
  have all : ∀ (t : Posting.Tree I X) n v σ, InStep root v t → Ends E t v → ∀ u ∈ ((s.world.steps (scheduler root) t.erase n v σ).run h).support, E (back root u) u := fun t => by
    induction t with
    | stop => intro n v σ i e u m; cases (PMF.mem_support_pure_iff ..).1 m; simpa only [back, i [] [] [] [], Tree.replay, Ends] using e
    | query _ _ ih => exact fun n v σ i e u m => let ⟨y, m⟩ := step m; ih y.1 n _ y.2 (i.query _) (e _) u m
    | sample _ _ ih => exact fun n v σ i e u m => let ⟨y, m⟩ := step m; ih y n _ σ (i.sample _) (e _) u m
    | askPart _ _ _ ih => exact fun n v σ i e u m => let ⟨y, m⟩ := step m; ih y.1 n _ y.2 (i.part _) (e _) u m
    | nextBatch _ b _ ih =>
      rintro (_ | n) v σ i e u m
      · cases (PMF.mem_support_pure_iff ..).1 m; simpa only [back, i [] [] [] [], Tree.replay] using e.1
      rw [Tree.erase, World.steps, show scheduler root v = some b by simp only [scheduler, i [] [] [] [], Tree.replay]] at m
      exact let ⟨y, m⟩ := step m; ih y.1 n _ y.2 (i.batch _) (e.2 _) u m
  exact let ⟨y, m⟩ := step m; all _ n _ _ (fun _ _ _ _ => rfl) (ends _ _) u m
abbrev inner (I : Interface) (X : Type) : Interface := { I with Ask := Set ℕ, Part := ℕ → Option X }
section
variable (ask piece seat) (sched : ServiceView (I.withBits X) → Option (Batch I.Mode))
def whole : Adversary (I.withBits X) → ℕ → ServiceView (I.withBits X) → List (ℕ → Option X) → Posting.Tree I (ServiceView (I.withBits X))
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x next, n, v, h => .query x fun d => whole (next d) n { v with queryLog := v.queryLog ++ [(x, d)] } h
  | .sample b next, n, v, h => .sample b fun d => whole (next d) n { v with randomSamples := v.randomSamples ++ [d.val] } h
  | .nextBatch next, n + 1, v, h => (sched v).elim (.stop v) fun b => .nextBatch v b fun s => .askPart h.length ask fun p => let o slot := p.bind (piece · slot)
    whole (next (joined seat s o)) n { v with batches := v.batches ++ [joined seat s o] } (h ++ [o])
  | .askPart i a next, n, v, h => whole (next (h[i]?.bind (· a))) n { v with parts := v.parts ++ [(i, a, h[i]?.bind (· a))] } h
def bySets : Adversary (I.withBits X) → ℕ → ServiceView (I.withBits X) → ℕ → Posting.Tree (inner I X) (ServiceView (I.withBits X))
  | .stop, _, v, _ | .nextBatch _, 0, v, _ => .stop v
  | .query x next, n, v, t => .query x fun d => bySets (next d) n { v with queryLog := v.queryLog ++ [(x, d)] } t
  | .sample b next, n, v, t => .sample b fun d => bySets (next d) n { v with randomSamples := v.randomSamples ++ [d.val] } t
  | .nextBatch next, n + 1, v, t => (sched v).elim (.stop v) fun b => .nextBatch v b fun s => .askPart t {slot | ∃ own ∈ s.2.2, seat own.2 = some slot} fun p =>
    bySets (next (joined (I := I) seat s (p.getD fun _ => none))) n { v with batches := v.batches ++ [joined (I := I) seat s (p.getD fun _ => none)] } (t + 1)
  | .askPart i a next, n, v, t => .askPart i {a} fun p => bySets (next (p.bind (· a))) n { v with parts := v.parts ++ [(i, a, p.bind (· a))] } t
def keeping (W : World PMF I) : World PMF (inner I X) where
  State := W.State × List (ℕ → Option X)
  start := W.start.map fun s => (s.1, s.2.1, s.2.2, [])
  draw := W.draw
  query σ y := (W.query σ.1 y).map fun a => (a.1, a.2, σ.2)
  batch σ b := (W.batch σ.1 b).bind fun s => (W.part s.2 σ.2.length ask).map fun p => (s.1, p.2, σ.2 ++ [fun slot => p.1.bind (piece · slot)])
  part σ i Q := .pure (σ.2[i]?.map fun o slot => if slot ∈ Q then o slot else none, σ)
variable {sched}
theorem whole_ok {Q : Batch I.Mode → Prop} (fits : ∀ v, ∀ b ∈ sched v, Q b) : ∀ D n v h q p s, Adversary.Bounded D q p s →
    (whole ask piece seat sched D n v h).Batches Q ∧ (whole ask piece seat sched D n v h).erase.Bounded q n h.length
  | .stop, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _ => ⟨trivial, trivial⟩
  | .query _ next, _, _, _, _, _, _, b => ⟨fun d => (whole_ok fits (next d) _ _ _ _ _ _ (b.2 d)).1, b.1, fun d => (whole_ok fits (next d) _ _ _ _ _ _ (b.2 d)).2⟩
  | .sample _ next, _, _, _, _, _, _, b => ⟨fun d => (whole_ok fits (next d) _ _ _ _ _ _ (b d)).1, fun d => (whole_ok fits (next d) _ _ _ _ _ _ (b d)).2⟩
  | .askPart _ _ next, _, _, _, _, _, _, b => whole_ok fits (next _) _ _ _ _ _ _ (b.2.2 _)
  | .nextBatch next, n + 1, v, h, _, _, _, b => by
    rw [whole]
    cases e : sched v; · exact ⟨trivial, trivial⟩
    exact ⟨⟨fits _ _ e, fun _ _ => (whole_ok fits (next _) _ _ _ _ _ _ (b _)).1⟩, fun _ => ⟨Nat.succ_pos _, Nat.lt_succ_self _, fun _ => List.length_append (as := h) (bs := [_]) ▸ (whole_ok fits (next _) n _ (h ++ [_]) _ _ _ (b _)).2⟩⟩
theorem bySets_ok : ∀ D n v t q p, Adversary.Bounded D q p t → (bySets seat sched D n v t).erase.Bounded q (p + n) t
  | .stop, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _ => trivial
  | .query _ next, _, _, _, _, _, b => ⟨b.1, fun d => bySets_ok (next d) _ _ _ _ _ (b.2 d)⟩
  | .sample _ next, _, _, _, _, _, b => fun d => bySets_ok (next d) _ _ _ _ _ (b d)
  | .askPart _ _ next, _, _, _, _, _, b => ⟨b.1.trans_le le_self_add, b.2.1, fun _ => (bySets_ok (next _) _ _ _ _ _ (b.2.2 _)).mono le_rfl (by have := b.1; omega)⟩
  | .nextBatch next, n + 1, v, _, _, _, b => by
    rw [bySets]
    cases sched v; · trivial
    exact fun _ => ⟨Nat.succ_pos _, Nat.lt_succ_self _, fun _ => bySets_ok (next _) _ _ _ _ _ (b _)⟩
theorem whole_real (s : Service I) : ∀ D n v σ h, (whole ask piece seat sched D n v h).out s.world n σ = (s.withBits ask piece seat).world.steps sched D n v (σ, h)
  | .stop, _, _, _, _ | .nextBatch _, 0, _, _, _ => rfl
  | .query x next, _, _, _, _ => congrArg (RandomizedOracleAlgorithm.query x) (funext fun d => whole_real s (next d) ..)
  | .sample b next, _, _, _, _ => congrArg (RandomizedOracleAlgorithm.sample b) (funext fun d => whole_real s (next d) ..)
  | .askPart _ _ next, _, _, _, _ => whole_real s (next _) ..
  | .nextBatch next, n + 1, v, σ, h => by
    rw [whole, World.steps]
    obtain _ | b := sched v; · rfl
    refine (Ride.assoc ..).trans (Eq.symm ((Ride.assoc ..).trans ((Ride.assoc ..).trans (congrArg _ (funext fun y => (Ride.assoc ..).trans (congrArg _ (funext fun p => Eq.symm ?_)))))))
    refine (whole_real s (next _) ..).trans ?_; simp only [joined, List.map_map]; rfl
theorem whole_ideal (W : World PMF I) : ∀ D n v σ h, (whole ask piece seat sched D n v h).out W n σ = (bySets seat sched D n v h.length).out (keeping ask piece W) n (σ, h)
  | .stop, _, _, _, _ | .nextBatch _, 0, _, _, _ => rfl
  | .query x next, _, _, _, _ => Eq.symm ((PMF.bind_map ..).trans (congrArg _ (funext fun d => (whole_ideal W (next _) ..).symm)))
  | .sample _ next, _, _, _, _ => congrArg (PMF.bind _) (funext fun d => whole_ideal W (next _) ..)
  | .askPart i a next, n, v, σ, h => by
    refine Eq.symm ((PMF.pure_bind ..).trans (Eq.trans (congrArg (fun p => (bySets seat sched (next p) n { v with parts := v.parts ++ [(i, a, p)] } h.length).out (keeping ask piece W) n (σ, h)) ?_) (whole_ideal W (next _) ..).symm))
    cases h[i]? <;> simp
  | .nextBatch next, n + 1, v, σ, h => by
    rw [whole, bySets]
    obtain _ | b := sched v; · rfl
    refine Eq.symm ((PMF.bind_bind ..).trans (congrArg _ (funext fun y => (PMF.bind_map ..).trans (congrArg _ (funext fun p => (PMF.pure_bind ..).trans ?_)))))
    have e (o : ℕ → Option X) : joined (I := I) seat y.1 (fun slot => if slot ∈ {slot | ∃ own ∈ y.1.2.2, seat own.2 = some slot} then o slot else none) = joined seat y.1 o :=
      congrArg (fun l => (y.1.1, y.1.2.1, l)) (List.map_congr_left fun own m => by cases c : seat own.2; exacts [rfl, congrArg (fun z => (_, _, z)) (if_pos ⟨own, m, c⟩)])
    simp only [List.getElem?_concat_length, Option.map_some, Option.getD_some, e]
    exact (List.length_append ▸ whole_ideal W (next _) n _ p.2 (h ++ [_])).symm
end
theorem whole_ends {sched} : ∀ D n v (u : ServiceView I) (all : List (Option I.Part)), (v.commitment, v.published) = (u.commitment, u.published) → all.length = u.batches.length →
    v.batches = u.batches.zipWith (fun s p => joined seat s fun slot => p.bind (piece · slot)) all → (∀ turn, ∀ p ∈ all[turn]?, (turn, ask, p) ∈ u.parts) → (∀ e ∈ v.parts, e.1 < all.length ∧ e.2.2 = all[e.1]?.bind (·.bind (piece · e.2.1))) →
    ∀ q p, Adversary.Bounded D q p all.length → Ends (fun v u => Shows ask piece seat u v) (whole ask piece seat sched D n v (all.map fun p slot => p.bind (piece · slot))) u
  | .stop, _, _, _, _, a, b, c, d, e, _, _, _ | .nextBatch _, 0, _, _, _, a, b, c, d, e, _, _, _ => ⟨a, _, b, c, d, fun x m => (e x m).2⟩
  | .query _ next, _, _, _, _, a, b, c, d, e, _, _, k => fun y => whole_ends (next y) _ _ _ _ a b c d e _ _ (k.2 _)
  | .sample _ next, _, _, _, _, a, b, c, d, e, _, _, k => fun y => whole_ends (next y) _ _ _ _ a b c d e _ _ (k _)
  | .askPart i _ next, _, _, _, all, a, b, c, d, e, _, _, k => whole_ends (next _) _ _ _ _ a b c d (List.forall_mem_append.2 ⟨e, List.forall_mem_singleton.2 ⟨k.2.1, by simp only [List.getElem?_map]; cases all[i]? <;> rfl⟩⟩) _ _ (k.2.2 _)
  | .nextBatch next, n + 1, v, u, all, a, b, c, d, e, _, _, k => by
    rw [whole]
    obtain _ | x := sched v; · exact ⟨a, _, b, c, d, fun x m => (e x m).2⟩
    refine ⟨⟨a, _, b, c, d, fun x m => (e x m).2⟩, fun s p => ?_⟩
    have := whole_ends (sched := sched) (next (joined seat s fun slot => p.bind (piece · slot))) n { v with batches := v.batches ++ [joined seat s fun slot => p.bind (piece · slot)] }
      { u with batches := u.batches ++ [s], parts := u.parts ++ [(all.length, ask, p)] } (all ++ [p]) a (by simp [b]) (by rw [List.zipWith_append (h := b.symm), ← c]; rfl) (fun t x m => ?_)
      (fun x m => ⟨by have := (e x m).1; simp; omega, by rw [List.getElem?_append_left (e x m).1]; exact (e x m).2⟩) _ _ (by simpa using k _)
    · simpa only [List.map_append, List.length_map, List.map_singleton] using this
    by_cases lt : t < all.length
    · exact List.mem_append_left _ (d t x ((List.getElem?_append_left lt).symm.trans m))
    · obtain ⟨w, rfl⟩ := List.getElem?_eq_some_iff.1 m; obtain rfl : t = all.length := by simp at w; omega
      simp
/-- **Completeness carries over.** -/
theorem holds {s : Service I} {limits : Limits I.Mode} {Q} (room : limits.batches ≤ limits.parts) (k : HoldsInEveryRun s limits Q) (parts) :
    HoldsInEveryRun (s.withBits ask piece seat) { limits with parts } fun h view => ∃ below, Q h below ∧ Shows ask piece seat below view := fun run h view seen =>
  holdsViaTree k (fun c p => whole ask piece seat run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p } []) run.few (E := fun v u => Shows ask piece seat u v)
    (fun c p => (whole_ok ask piece seat run.fits _ _ _ [] _ _ _ (run.bounded c p)).imp_right (·.mono le_rfl (run.few.trans room)))
    (fun c p => whole_ends _ _ _ _ [] rfl rfl rfl nofun nofun _ _ (run.bounded c p)) h view
    (by simp only [whole_real]; exact Eq.mp (congrArg (fun x => view ∈ (RandomizedOracleAlgorithm.run h x).support) (Ride.assoc ..)) seen)
variable (g : Sealed S ask piece seat ok served bit most) (leak : Batch I.Mode → PMF (A × B)) (count : ℕ)
def revealing : World PMF (inner I X) where
  State := Openings S X C × List B
  start := (S.start count).map fun x => (x.1, x.2.1, (x.2.2, [], fun _ _ => none), [])
  draw bound := PMF.uniformOfFintype (Fin (bound + 1))
  query σ y := (S.query σ.1.1 y).map fun x => (x.1, (x.2, σ.1.2), σ.2)
  batch σ b := (leak b).bind fun told => (S.batch σ.1.1 b.mode b.corrupted told.1).map fun y =>
    ((b.mode, y.1, b.corrupted.zipIdx.map fun member => (member.1, y.2.1 member.2)), (y.2.2, σ.1.2.1 ++ [g.opens y.2.2 σ.1.2.1.length], σ.1.2.2), σ.2 ++ [told.2])
  part σ i Q := σ.2[i]?.elim (.pure (none, σ)) fun b => (reveal most σ.1 i fun s => if s ∈ Q then some (bit b s) else none).map fun τ => (some fun s => if s ∈ Q then τ.2.2 i s else none, τ, σ.2)
theorem bySets_ideal {sched} (fine : ∀ b, ∀ told ∈ (leak b).support, ok told.1) : ∀ D n v (σ : Openings S X C) (kept : List B), σ.2.1.length = kept.length →
    (bySets seat sched D n v kept.length).out (revealing g leak count) n (σ, kept) = ((core seat g.opens most).perAsk.world (bitsLeak served bit leak) count).steps sched D n v (σ, kept.map bit)
  | .stop, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _ => rfl
  | .query x next, _, v, _, _, l => (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun d => (bySets_ideal fine (next _) _ _ (d.2, _) _ l).symm)))))
  | .sample _ next, _, v, _, _, l => congrArg (PMF.bind _) (funext fun d => bySets_ideal fine (next _) _ _ _ _ l)
  | .askPart k a next, _, v, σ, kept, l => by
    rw [bySets, Tree.out, World.steps]
    cases e : kept[k]?
    · erw [part_none (by rw [List.getElem?_map, e]; rfl), pure_then]
      simp only [revealing, e, Option.elim]; erw [pure_then]; exact bySets_ideal fine (next _) _ _ _ _ l
    · erw [part_some (by rw [List.getElem?_map, e]; rfl)]
      rename_i b
      have u : (revealing g leak count).part (σ, kept) k {a} = (reveal most σ k fun s => if s = a then some (bit b a) else none).map fun τ => (some fun s => if s = a then τ.2.2 k s else none, τ, kept) := by
        simp only [revealing, e, Option.elim, Set.mem_singleton_iff]
        exact congrArg (PMF.map _ <| reveal most σ k ·) (funext fun s => by split <;> simp_all)
      erw [u]
      refine (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (ProofService.bind_congr_support _ fun τ m => ?_))))
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      simp only [comp, Option.bind_some, if_true]
      exact (bySets_ideal fine (next _) _ _ (uncovered most σ _ _ _) kept l).symm
  | .nextBatch next, n + 1, v, σ, kept, l => by
    rw [bySets, World.steps]
    obtain _ | b := sched v; · rfl
    simp only [Option.elim, Tree.out, revealing, ServiceSimulator.world, bitsLeak, core, ServiceSimulator.perAsk, reveal, bind, pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, comp_def, List.getElem?_concat_length, l, Option.getD_some]
    refine ProofService.bind_congr_support _ fun told m => ProofService.bind_congr_support _ fun x m' => ?_
    have sits := g.seats _ _ _ _ (fine _ _ m) x m'
    have same s : (∃ own ∈ b.corrupted.zipIdx.map fun member => (member.1, x.2.1 member.2), seat own.2 = some s) ↔ ∃ i < b.corrupted.length, seat (x.2.1 i) = some s :=
      ⟨fun ⟨_, u, w⟩ => let ⟨y, u, e⟩ := List.mem_map.1 u; ⟨y.2, by simpa using List.snd_lt_of_mem_zipIdx u, by rw [← e] at w; exact w⟩,
        fun ⟨i, lt, w⟩ => ⟨(b.corrupted[i], x.2.1 i), List.mem_map.2 ⟨(_, i), List.mem_zipIdx_iff_getElem?.2 (by simp [lt]), rfl⟩, w⟩⟩
    simp only [Set.mem_setOf_eq, same]
    rw [show (fun s => if ∃ i < b.corrupted.length, seat (x.2.1 i) = some s then (if s ∈ served told.1 then some (bit told.2 s) else none) else none) = fun s => if ∃ i < b.corrupted.length, seat (x.2.1 i) = some s then some (bit told.2 s) else none from
      funext fun s => by split; exacts [by rename_i c; obtain ⟨i, -, w⟩ := c; exact if_pos (sits i s w), rfl]]
    refine congrArg _ (funext fun y => ?_)
    generalize e : uncovered most _ _ _ y = τ
    have long : τ.2.1.length = (kept ++ [told.2]).length := by subst e; simp [uncovered, l]
    have := fun s => bySets_ideal fine (sched := sched) (next s) n { v with batches := v.batches ++ [s] } τ (kept ++ [told.2]) long
    rw [List.length_append, List.map_append] at this
    refine Eq.trans ?_ (this _)
    rw [show joined (I := I) seat (b.mode, x.1, b.corrupted.zipIdx.map fun member => (member.1, x.2.1 member.2)) (fun s => if ∃ i < b.corrupted.length, seat (x.2.1 i) = some s then τ.2.2 kept.length s else none) =
      (b.mode, x.1, b.corrupted.zipIdx.map fun member => (member.1, x.2.1 member.2, (seat (x.2.1 member.2)).bind (τ.2.2 kept.length))) from by
        simp only [joined, List.map_map]
        refine congrArg (fun l => (b.mode, x.1, l)) (List.map_congr_left fun y u => ?_)
        cases c : seat (x.2.1 y.2); · simp [c]
        simp only [comp, c, Option.bind_some]; rw [if_pos ⟨y.2, by simpa using List.snd_lt_of_mem_zipIdx u, c⟩]]
    rfl
theorem Sealed.lays {K H σ} (new : ℕ → Option (X × (S.State → S.State))) (x : ℕ → Bytes) : ∀ (l : List ℕ) Z τ, g.Ahead K Z H σ τ → (∀ s ∈ l, ∀ e ∈ new s, (x s, e.2) ∈ H) →
    g.Ahead K {a ∈ Z | ∀ s ∈ l, (new s).isSome → a ≠ x s} H σ (l.foldl (fun τ s => (new s).elim τ (·.2 τ)) τ)
  | [], _, _, r, _ => g.mono r .rfl (fun _ m => ⟨m, nofun⟩) .rfl
  | s :: l, Z, τ, r, u => by
    rw [List.foldl_cons]
    cases e : new s
    · exact g.mono (Sealed.lays new x l Z τ r fun s m => u s (.tail _ m)) .rfl (fun a m => ⟨m.1, List.forall_mem_cons.2 ⟨by simp [e], m.2⟩⟩) .rfl
    · exact g.mono (Sealed.lays new x l _ _ (g.lay r (u s (.head _) _ e)) fun s m => u s (.tail _ m)) .rfl (fun a m => ⟨m.1.1, List.forall_mem_cons.2 ⟨fun _ => m.1.2, m.2⟩⟩) .rfl
theorem place_one {M k k' s s' : ℕ} (a : s < M) (b : s' < M) (e : k * M + s = k' * M + s') : k = k' ∧ s = s' := by
  obtain rfl : k = k' := by have := congrArg (· / M) e; simpa [Nat.add_div_left, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt a), Nat.div_eq_of_lt a, Nat.div_eq_of_lt b] using this
  exact ⟨rfl, Nat.add_left_cancel e⟩
def ajar : Ajar (keeping ask piece (S.world leak count)) (revealing g leak count) salt [] Hit count (most + most) where
  Ahead n z σ τ := (τ.2 = σ.1.2 ∧ σ.2.length = τ.2.length ∧ τ.1.2.1.length = τ.2.length ∧ z.length = τ.2.length * (most + most) ∧ τ.2.length + n = count ∧ ∀ k ≥ τ.2.length, τ.1.2.2 k = fun _ => none) ∧
    ∃ Z H, g.Ahead {k | k < τ.2.length} Z H σ.1.1 τ.1.1 ∧ (∀ a ∈ Z, a ∈ z) ∧ ∀ k, ∀ o ∈ σ.2[k]?, ∀ plan ∈ τ.1.2.1[k]?, ∀ b ∈ τ.2[k]?, ∀ s, let x := z.getD (k * (most + most) + s) []
      (∀ p ∈ τ.1.2.2 k s, o s = some p) ∧ (τ.1.2.2 k s = none → o s = (plan s (bit b s)).map (· x |>.1) ∧ ∀ f ∈ plan s (bit b s), s < most ∧ (x, (f x).2) ∈ H)
  made τ := τ.2.length * (most + most)
  long n z σ τ r := ⟨r.1.2.2.2.1, by rw [r.1.2.2.2.1, ← add_mul, r.1.2.2.2.2.1]⟩
  start := .of ((g.start count).map fun a b r => by exact ⟨r.1, r.2.1, ⟨rfl, rfl, rfl, (Nat.zero_mul _).symm, Nat.zero_add _, fun _ _ => rfl⟩, _, _, g.mono r.2.2 (Set.empty_subset _) .rfl .rfl, nofun, nofun⟩) (PMF.map_comp ..) rfl
  draw := rfl
  query n z σ τ y r u := let ⟨c, Z, H, a, b, d⟩ := r
    .of ((g.query y a fun x m => u x (b x m)).map fun _ _ e => by exact ⟨e.1, c, Z, H, e.2, b, d⟩) (PMF.map_comp ..) rfl
  batch := by
    rintro ⟨⟨τ, plans, cache⟩, kept⟩ b n z ⟨⟨σ, _⟩, opened⟩ ⟨⟨⟨⟩, c₁, c₂, c₃, c₄, c₅⟩, Z, H, r, sub, old⟩
    dsimp only at *
    simp only [keeping, revealing, ServiceSimulator.world, bind, pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, comp_def, c₁, c₂, List.getElem?_concat_length, PMF.map_comp]
    refine .both fun told => (g.batch _ _ _ r).bind ?_
    rintro ⟨f, p, σ⟩ ⟨_, _, τ⟩ ⟨⟨⟩, ⟨⟩, r⟩
    refine .of (((g.part kept.length told.2 r (lt_irrefl kept.length)).trans (supported _)).map ?_) rfl rfl
    rintro u _ ⟨x, k, rfl, mx⟩ new
    have lx : x.length = most + most := (draws_length mx).trans List.length_replicate
    obtain ⟨got, r'⟩ := k ⟨lx, new.1, fun a m c => new.2 a m (sub a c), fun a m => Twin.drawBytes_length (draws_mem mx a m)⟩
    refine ⟨rfl, ⟨rfl, by simp [c₁], by simp [c₂], by simp [c₃, lx, add_mul], by simp; omega, fun k le => c₅ k (by simp at le; omega)⟩, _, _,
      g.mono r' (fun k m => by simp at m ⊢; omega) .rfl .rfl, fun a m => m.elim (fun m => List.mem_append_left _ (sub a m)) (List.mem_append_right _), fun k o e₁ plan e₂ b e₃ s => ?_⟩
    dsimp only at *
    by_cases lt : k < kept.length
    · rw [List.getElem?_append_left (by omega)] at e₁ e₂ e₃
      refine ⟨(old k o e₁ plan e₂ b e₃ s).1, fun no => ?_⟩
      obtain ⟨v, w⟩ := (old k o e₁ plan e₂ b e₃ s).2 no
      cases e : plan s (bit b s); · exact ⟨v.trans (by rw [e]; rfl), nofun⟩
      have : k * (most + most) + s < z.length := by have := (w _ e).1; have := Nat.mul_le_mul_right (most + most) (Nat.succ_le_of_lt lt); rw [Nat.succ_mul] at this; omega
      rw [List.getD_append _ _ _ _ this, ← e]
      exact ⟨v, fun f m => ⟨(w f m).1, .inl ⟨(w f m).2, fun c => new.2 _ c (by rw [List.getD_eq_getElem _ _ this]; exact List.getElem_mem _)⟩⟩⟩
    obtain rfl : k = kept.length := by have := (List.getElem?_eq_some_iff.1 e₃).1; simp at this; omega
    rw [← c₁, Option.mem_def, List.getElem?_concat_length] at e₁; rw [← c₂, Option.mem_def, List.getElem?_concat_length] at e₂; rw [Option.mem_def, List.getElem?_concat_length] at e₃
    cases e₁; cases e₂; cases e₃
    rw [← c₃, List.getD_append_right _ _ _ _ (Nat.le_add_right ..), Nat.add_sub_cancel_left, c₅ _ le_rfl, c₂]
    exact ⟨nofun, fun _ => ⟨got s, fun f m => ⟨g.few _ _ _ _ (Option.isSome_of_mem m), .inr ⟨s, f, m, rfl⟩⟩⟩⟩
  part := by
    rintro ⟨⟨τ, plans, cache⟩, kept⟩ i Q
    rcases e : kept[i]? with _ | b
    · refine ⟨fun _ => False, fun _ => (none, (τ, plans, cache), kept), by simp only [revealing, e]; exact (PMF.map_const ..).symm, ?_⟩
      rintro n z ⟨⟨σ, _⟩, opened⟩ y w r lw mix
      obtain rfl : z = w := List.ext_getElem lw.symm fun j p q => by simpa [p, q] using mix j
      exact ⟨_, by simp only [keeping, List.getElem?_eq_none (r.1.2.1.trans_le (List.getElem?_eq_none_iff.1 e))]; rfl, r⟩
    have lt := (List.getElem?_eq_some_iff.1 e).1
    obtain ⟨rest, room⟩ : ∃ rest, kept.length * (most + most) = i * (most + most) + (most + rest) := by
      have := Nat.mul_le_mul_right (most + most) (Nat.succ_le_of_lt lt); rw [Nat.succ_mul] at this; exact ⟨kept.length * (most + most) - (i * (most + most) + most), by omega⟩
    let told s := if s ∈ Q then some (bit b s) else none; let after (y : List Bytes) := uncovered most (τ, plans, cache) i told (y.getD · [])
    refine ⟨fun j => ∃ s < most, j = i * (most + most) + s ∧ (fresh (τ, plans, cache) i told (fun _ => []) s).isSome, _, .trans ?_ (draws_block _ room fun y => (some fun s => if s ∈ Q then (after y).2.2 i s else none, after y, kept)), ?_⟩
    · simp only [revealing, e, Option.elim, reveal, drawList_law, PMF.map_comp]; rfl
    rintro n z ⟨⟨σ, _⟩, opened⟩ y w ⟨⟨⟨⟩, c₁, c₂, c₃, c₄, c₅⟩, Z, H, r, sub, old⟩ lw mix
    dsimp only at *
    obtain ⟨o, e₁⟩ : ∃ o, opened[i]? = some o := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨plan, e₂⟩ : ∃ o, plans[i]? = some o := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    let y' := (y.drop (i * (most + most))).take most; let new := fresh (τ, plans, cache) i told (y'.getD · [])
    have key s : ∀ x ∈ new s, s ∈ Q ∧ cache i s = none ∧ s < most ∧ z.getD (i * (most + most) + s) [] = y'.getD s [] ∧ (fresh (τ, plans, cache) i told (fun _ => []) s).isSome ∧ ∃ f ∈ plan s (bit b s), x = f (y'.getD s []) := fun x m => by
      simp only [new, fresh, told, e₂, Option.bind_some] at m ⊢
      split at m; swap; · cases m
      split at m; swap; · cases m
      obtain ⟨f, m', rfl⟩ := Option.map_eq_some_iff.1 m; clear m; have m : plan s (bit b s) = some f := m'
      have few := (((old i o e₁ plan e₂ b e s).2 ‹_›).2 f m).1
      have yes : (fresh (τ, plans, cache) i told (fun _ => []) s).isSome := by simp only [fresh, told, e₂, Option.bind_some, *, if_true]; rfl
      refine ⟨‹_›, ‹_›, few, ?_, by simpa only [fresh, told, e₂, Option.bind_some] using yes, f, m, rfl⟩
      rw [mix, if_pos ⟨s, few, rfl, yes⟩]; simp [y', List.getD_eq_getElem?_getD, few]
    have back s (a : s ∈ Q) (c : cache i s = none) : new s = (plan s (bit b s)).map (· (y'.getD s [])) := by simp only [new, fresh, told, e₂, Option.bind_some, a, c, if_true]
    have same j (no : ¬∃ s, j = i * (most + most) + s ∧ (new s).isSome) : z.getD j [] = w.getD j [] := (mix j).trans (if_neg fun ⟨s, _, u, v⟩ => no ⟨s, u, by simpa only [new, fresh, apply_ite Option.isSome, Option.isSome_map] using v⟩)
    refine ⟨((σ, kept), opened), ?_, ⟨rfl, c₁, c₂, lw.trans c₃, c₄, fun k le => (update_of_ne (by omega) ..).trans (c₅ k le)⟩, _, H, g.lays new (y'.getD · []) (List.range most) Z τ r fun s _ x m => ?_, fun a m => ?_, fun k o' e₁' plan' e₂' b' e' s => ?_⟩
    · simp only [keeping, e₁, Option.map_some, after, uncovered, update_self]
      refine congrArg (fun f => PMF.pure (some f, _)) (funext fun s => ?_)
      split; swap; · rfl
      cases c : cache i s; swap; · exact (old i o e₁ plan e₂ b e s).1 _ c
      rw [((old i o e₁ plan e₂ b e s).2 c).1, Option.none_or]; change _ = Option.map _ (new s); rw [back s ‹_› c]
      cases u : plan s (bit b s); · rfl
      rw [(key s _ ((back s ‹_› c).trans (by rw [u]; rfl))).2.2.2.1]; rfl
    · obtain ⟨-, c, -, u, -, f, v, rfl⟩ := key s x m; exact u ▸ (((old i o e₁ plan e₂ b e s).2 c).2 f v).2
    · obtain ⟨j, lj, rfl⟩ := List.getElem_of_mem (sub a m.1)
      rw [← List.getD_eq_getElem _ [] lj, same j, List.getD_eq_getElem _ _ (lw ▸ lj)]; · exact List.getElem_mem _
      rintro ⟨s, rfl, v⟩; obtain ⟨x, v'⟩ := Option.isSome_iff_exists.1 v
      exact m.2 s (List.mem_range.2 (key s x v').2.2.1) v ((List.getD_eq_getElem _ [] lj).symm.trans (key s x v').2.2.2.1)
    have now : (after y').2.2 k s = if k = i then (cache i s).or ((new s).map (·.1)) else cache k s := by by_cases c : k = i <;> simp [after, uncovered, c, new]
    have was := old k o' e₁' plan' e₂' b' e' s
    refine ⟨fun p m => ?_, fun no => ?_⟩
    · erw [now] at m; split at m; swap; · exact was.1 p m
      subst k; cases e₁.symm.trans e₁'; cases e₂.symm.trans e₂'; cases e.symm.trans e'
      cases c : cache i s; swap; · rw [c] at m; exact was.1 p (c.trans m)
      rw [c, Option.none_or] at m; obtain ⟨x, m', rfl⟩ := Option.map_eq_some_iff.1 m
      obtain ⟨-, -, -, u, -, f, v, rfl⟩ := key s x m'
      rw [(was.2 c).1, v, u]; rfl
    erw [now] at no
    have c : cache k s = none ∧ (k = i → new s = none) := by split at no; exacts [by simp_all, ⟨no, (absurd · ‹_›)⟩]
    cases u : plan' s (bit b' s); · exact ⟨((was.2 c.1).1).trans (by rw [u]; rfl), nofun⟩
    rw [← same, ← u]; · exact was.2 c.1
    rintro ⟨s', v, v'⟩; obtain ⟨x, v''⟩ := Option.isSome_iff_exists.1 v'
    obtain ⟨rfl, rfl⟩ := place_one (((was.2 c.1).2 _ u).1.trans_le le_self_add) ((key s' x v'').2.2.1.trans_le le_self_add) v
    cases (c.2 rfl).symm.trans v''
theorem nearViaTree {I : Interface} {Out : Type} {W W' : World PMF I} {root : Commitment → I.Published → Posting.Tree I Out} {n δ}
    (k : statisticalDistance (eventProbability (W.experiment (scheduler root) (fun c u => (root c u).erase) n)) (eventProbability (W'.experiment (scheduler root) (fun c u => (root c u).erase) n)) ≤ δ) :
    statisticalDistance (eventProbability (W.start >>= fun y => (root y.1 y.2.1).out W n y.2.2)) (eventProbability (W'.start >>= fun y => (root y.1 y.2.1).out W' n y.2.2)) ≤ δ := by
  rw [← Extending.experiment_back, ← Extending.experiment_back]
  simp only [statisticalDistance, eventProbability, PMF.monad_map_eq_map, PMF.toOuterMeasure_map_apply] at k ⊢
  exact iSup_le fun event => (le_iSup_of_le (back root ⁻¹' event) le_rfl).trans k
/-- **Zero knowledge carries over**, for any number of asks. -/
theorem Sealed.hides [Inhabited I.Package] {s : Service I} {leak} {limits : Limits I.Mode} {ε} (fine : ∀ b, ∀ told ∈ (leak b).support, ok told.1) (room : limits.batches ≤ limits.parts) (zk : ZeroKnowledgeBy S s leak limits ε) (parts) :
    ZeroKnowledgeBy g.simulator (s.withBits ask piece seat) (bitsLeak served bit leak) { limits with parts }
      (ε + (limits.queries + limits.batches * (most + most) : ℕ) * ((limits.batches * (most + most) : ℕ) * (1 / 256 ^ 32))) := by
  refine Star.remembered (X := (core seat g.opens most).perAsk) fun run => ?_
  have few : run.batchCount ≤ limits.batches := run.few
  have a := OwnSlot.viaTree (atNoValues.2 zk) (fun c u => whole ask piece seat run.scheduler (run.adversary c u) run.batchCount { commitment := c, published := u } []) few fun c u =>
    (whole_ok ask piece seat run.fits _ _ _ [] _ _ _ (run.bounded c u)).imp_right (·.mono le_rfl (few.trans room))
  let root c u := bySets seat run.scheduler (run.adversary c u) run.batchCount { commitment := c, published := u } 0
  have b := (ajar g leak run.batchCount).near hit_rare (fun a => Twin.drawBytes_le fun s u s' v _ _ => u.trans v.symm) (scheduler root) (D := fun c u => (root c u).erase) fun c u => bySets_ok seat _ _ _ _ _ _ (run.bounded c u)
  have c : statisticalDistance (eventProbability ((keeping ask piece (S.world leak run.batchCount)).start >>= fun y => (root y.1 y.2.1).out _ run.batchCount y.2.2))
      (eventProbability ((revealing g leak run.batchCount).start >>= fun y => (root y.1 y.2.1).out _ run.batchCount y.2.2)) ≤ (limits.queries + run.batchCount * (most + most) : ℕ) * ((run.batchCount * (most + most) : ℕ) * (1 / 256 ^ 32)) := nearViaTree b
  have e₁ : (s.world.start >>= fun y => (whole ask piece seat run.scheduler (run.adversary y.1 y.2.1) run.batchCount { commitment := y.1, published := y.2.1 } []).out s.world run.batchCount y.2.2) =
      (s.withBits ask piece seat).world.experiment run.scheduler run.adversary run.batchCount := by simp only [whole_real]; exact Eq.symm (Ride.assoc ..)
  have e₂ : ((S.world leak run.batchCount).start >>= fun y => (whole ask piece seat run.scheduler (run.adversary y.1 y.2.1) run.batchCount { commitment := y.1, published := y.2.1 } []).out (S.world leak run.batchCount) run.batchCount y.2.2) =
      ((keeping ask piece (S.world leak run.batchCount)).start >>= fun y => (root y.1 y.2.1).out _ run.batchCount y.2.2) := by simp only [whole_ideal]; exact Eq.symm (PMF.bind_map ..)
  have e₃ : ((revealing g leak run.batchCount).start >>= fun y => (root y.1 y.2.1).out _ run.batchCount y.2.2) = run.ideal (core seat g.opens most).perAsk (bitsLeak served bit leak) :=
    (PMF.bind_map ..).trans (Eq.symm ((PMF.bind_map ..).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun y => (bySets_ideal g leak _ fine _ _ _ (_, [], _) [] rfl).symm)))))
  rw [e₁, e₂] at a; rw [e₃] at c
  exact (Extending.triangle _ _ _).trans (add_le_add a (c.trans (by gcongr)))
end FlashProve.Compiler.Bits
