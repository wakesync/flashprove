-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Tries.lean: a service whose turns are tries. A try is kept, or dropped whole; the view shows which. No protocol is named. After the library's service by tries. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.Routing
import KL.RideMarks
noncomputable section
open scoped ENNReal Classical
namespace KL
open VerifiableInference FlashProve.Compiler FlashProve.Posting Extending FlashProve.Wrap
variable {I : Interface} {A B : Type}
/-- A turn may show no file, and then no client gets a package. The environment may name a turn as lost, by its bit, before the turn, and that shows: a fault that follows neither secrets nor a proof's coins. -/
abbrev trying (I : Interface) : Interface := { I with Mode := I.Mode × Bool, BatchFile := Option I.BatchFile, Package := Option I.Package }
/-- For each turn the number of its file among those that left. -/
abbrev TryBook : Type := List (Option ℕ)
def TryBook.left (book : TryBook) : ℕ := book.countP (·.isSome)
def TryBook.enter (book : TryBook) (kept : Bool) : TryBook := book ++ [if kept then some book.left else none]
abbrev Attempt (S : Service I) : Type := S.State → I.Mode → List ClientRequest → RandomizedOracleAlgorithm (Option (I.BatchFile × (ℕ → I.Package) × S.State))
/-- **The service by tries.** What a dropped try made is thrown away, its state too, and a bit check of it gets nothing. -/
def byTries (S : Service I) (attempt : Attempt S) : Service (trying I) where
  State := S.State × TryBook
  start := S.start.bind fun x => .done (x.1, x.2.1, x.2.2, [])
  batch σ call requests := (attempt σ.1 call.1 requests).bind fun made => match made.filter fun _ => !call.2 with
    | some made => .done (some made.1, fun i => some (made.2.1 i), made.2.2, σ.2.enter true)
    | none => .done (none, fun _ => none, σ.1, σ.2.enter false)
  part σ turn ask := (σ.2.getD turn none).elim (.done (none, σ)) fun index => (S.part σ.1 index ask).bind fun made => .done (made.1, made.2, σ.2)
/-- The try that proves the batch in full, and then tests whether to keep it. -/
def inFull (S : Service I) (test : I.Mode → List ClientRequest → DeterministicOracleAlgorithm Bool) : Attempt S :=
  fun σ mode requests => (S.batch σ mode requests).bind fun made => (test mode requests).asExperimentStep.bind fun keep => .done (if keep then some made else none)
/-- On admitted batches, a try gives what the service gives where it is to be kept, and else nothing, whatever it does on the way. -/
def Tries (S : Service I) (attempt : Attempt S) (admits keeps : I.Mode → List ClientRequest → Prop) : Prop :=
  ∀ h σ mode requests, admits mode requests → (attempt σ mode requests).run h = if keeps mode requests then ((S.batch σ mode requests).run h).map some else PMF.pure none
/-- **The leak**: whether the try is kept, and then what its batch tells. -/
def triedLeak (keeps : I.Mode → List ClientRequest → Prop) (leak : VerifiableInference.Batch I.Mode → PMF (A × B)) (batch : VerifiableInference.Batch (I.Mode × Bool)) : PMF (Option A × Option B) :=
  if batch.mode.2 = false ∧ keeps batch.mode.1 (batch.members.map (·.1)) then (leak ⟨batch.mode.1, batch.members⟩).map (Prod.map some some) else PMF.pure (none, none)
abbrev triedLimits {Mode : Type} (limits : Limits Mode) : Limits (Mode × Bool) := { limits with admits call := limits.admits call.1 }
def triedSimulator (X : ServiceSimulator I A B) : ServiceSimulator (trying I) (Option A) (Option B) where
  State := X.State × TryBook
  start n := (X.start n).map fun x => (x.1, x.2.1, x.2.2, [])
  query σ input := (X.query σ.1 input).map fun y => (y.1, y.2, σ.2)
  batch σ mode requests
    | some told => (X.batch σ.1 mode.1 requests told).map fun made => (some made.1, fun i => some (made.2.1 i), made.2.2, σ.2.enter true)
    | none => PMF.pure (none, fun _ => none, σ.1, σ.2.enter false)
  part σ turn ask told := match σ.2.getD turn none, told with
    | some index, some later => (X.part σ.1 index ask later).map fun made => (made.1, made.2, σ.2)
    | _, _ => PMF.pure (none, σ)
/-- **What left**: the turns with a file, and the bit checks of these. -/
def whatLeft (view : ServiceView (trying I)) : ServiceView I :=
  { view with
    batches := view.batches.filterMap fun shown => shown.2.1.map fun file => (shown.1.1, file, shown.2.2.filterMap fun own => own.2.map (own.1, ·))
    parts := view.parts.filterMap fun asked => (view.batches[asked.1]?.bind (·.2.1)).map fun _ => ((view.batches.take asked.1).countP (·.2.1.isSome), asked.2) }
/-- A turn with a file gives each client what the service gives. One without is lost or at such a mode, a lost one has none, and nothing of it shows. -/
def DropsOnly (may : I.Mode → Prop) (view : ServiceView (trying I)) : Prop :=
  (∀ shown ∈ view.batches, ((shown.2.1 = none → shown.1.2 ∨ may shown.1.1) ∧ (shown.1.2 → shown.2.1 = none)) ∧ ∀ own ∈ shown.2.2, own.2.isSome = shown.2.1.isSome) ∧ ∀ asked ∈ view.parts, view.batches[asked.1]?.bind (·.2.1) = none → asked.2.2 = none
theorem inFull_tries {S : Service I} {test admits keeps} (same : ∀ h mode requests, admits mode requests → ((test mode requests).evaluate h = true ↔ keeps mode requests)) : Tries S (inFull S test) admits keeps := fun h σ m l a => by
  simp only [inFull, Ride.run_bind, Ride.run_step, PMF.pure_bind, RandomizedOracleAlgorithm.run, same h m l a]
  split; exacts [rfl, PMF.bind_const ..]
theorem inFull_asks {S : Service I} {test a b c} (k : S.AsksAtMost a b 0) (few : ∀ m l, (test m l).asExperimentStep.QueryBound c) : (byTries S (inFull S test)).AsksAtMost a (b + c) 0 := by
  have bind {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → RandomizedOracleAlgorithm β} (y : ∀ a, P a → (f a).Always Q) : ∀ x : RandomizedOracleAlgorithm α, x.Always P → (x.bind f).Always Q := by
    intro x; induction x with
    | done a => exact y a
    | query _ _ ih | sample _ _ ih => exact fun k d => ih d (k d)
  obtain ⟨R, u, v, w⟩ := k
  refine ⟨(R ·.1), ManyProofsKit.qb_bind (n := 0) u fun _ => trivial, bind (fun _ => id) _ v, fun σ r => ⟨fun m l => ⟨?_, ?_⟩, fun t x => ?_⟩⟩
  · exact ManyProofsKit.qb_bind (n := 0) (ManyProofsKit.qb_bind ((w _ r).1 m.1 l).1 fun _ => ManyProofsKit.qb_bind (n := 0) (few m.1 l) fun _ => trivial) fun y => by split <;> trivial
  · refine bind (P := fun y => ∀ z ∈ y, R z.2.2) (fun y k => by split; exacts [k _ (Option.filter_eq_some_iff.1 ‹_›).1, r]) _ (bind (fun y k => bind (P := fun _ => True) (fun keep _ z e => ?_) _ (always_true _)) _ ((w _ r).1 m.1 l).2)
    cases keep <;> cases e; exact k
  · show RandomizedOracleAlgorithm.QueryBound (Option.elim _ _ _) 0 ∧ RandomizedOracleAlgorithm.Always _ (Option.elim _ _ _)
    cases σ.2.getD t none; exacts [⟨trivial, r⟩, ⟨ManyProofsKit.qb_bind (n := 0) ((w _ r).2 ..).1 fun _ => trivial, bind (fun _ => id) _ ((w _ r).2 ..).2⟩]
namespace Tried
variable (keeps : I.Mode → List ClientRequest → Prop) (sched : ServiceView (trying I) → Option (VerifiableInference.Batch (I.Mode × Bool)))
abbrev Kept (b : VerifiableInference.Batch (I.Mode × Bool)) : Prop := b.mode.2 = false ∧ keeps b.mode.1 (b.members.map (·.1))
def bare (b : VerifiableInference.Batch (I.Mode × Bool)) : Shown (trying I) := (b.mode, none, b.corrupted.map (·, none))
def up (s : Shown I) : Shown (trying I) := ((s.1, false), some s.2.1, s.2.2.map fun own => (own.1, some own.2))
def build : Adversary (trying I) → ℕ → ServiceView (trying I) → TryBook → Tree I (ServiceView (trying I))
  | .stop, _, v, _ => .stop v
  | .query x next, n, v, l => .query x fun d => build (next d) n { v with queryLog := v.queryLog ++ [(x, d)] } l
  | .sample b next, n, v, l => .sample b fun d => build (next d) n { v with randomSamples := v.randomSamples ++ [d.val] } l
  | .nextBatch _, 0, v, _ => .stop v
  | .nextBatch next, n + 1, v, l => (sched v).elim (.stop v) fun b =>
      if Kept keeps b then .nextBatch v ⟨b.mode.1, b.members⟩ fun s => build (next (up s)) n { v with batches := v.batches ++ [up s] } (l.enter true) else build (next (bare b)) n { v with batches := v.batches ++ [bare b] } (l.enter false)
  | .askPart i a next, n, v, l => (l.getD i none).elim (build (next none) n { v with parts := v.parts ++ [(i, a, none)] } l) fun index => .askPart index a fun p => build (next p) n { v with parts := v.parts ++ [(i, a, p)] } l
def root (adversary : Commitment → I.Published → Adversary (trying I)) (n : ℕ) (c : Commitment) (p : I.Published) : Tree I (ServiceView (trying I)) := build keeps sched (adversary c p) n { commitment := c, published := p } []
variable {keeps sched}
theorem left_enter (l : TryBook) (k) : (l.enter k).left = l.left + k.toNat := by cases k <;> simp [TryBook.enter, TryBook.left, List.countP_append]
def Low (l : TryBook) : Prop := ∀ index, some index ∈ l → index < l.left
theorem Low.enter {l : TryBook} (low : Low l) (k) : Low (l.enter k) := fun index m => by
  rw [left_enter]
  obtain m | m := List.mem_append.1 m; · exact (low _ m).trans_le (Nat.le_add_right ..)
  cases k <;> simp at m; simp [m]
theorem mem_kept {l : TryBook} {i index} (e : l.getD i none = some index) : l[i]? = some (some index) := by
  rw [List.getD_eq_getElem?_getD] at e; cases f : l[i]? <;> simp_all
theorem build_bounded (adversary : Adversary (trying I)) : ∀ n v l q p s, adversary.Bounded q p s → Low l → (build keeps sched adversary n v l).erase.Bounded q p l.left := by
  induction adversary with
  | «stop» => exact fun _ _ _ _ _ _ _ _ => trivial
  | query x next ih => exact fun n v l q p s h ok => ⟨h.1, fun d => ih d n _ l _ p s (h.2 d) ok⟩
  | sample b next ih => exact fun n v l q p s h ok d => ih d n _ l q p s (h d) ok
  | nextBatch next ih =>
    rintro (_ | n) v l q p s h ok; · trivial
    rw [build]; cases sched v with
    | none => trivial
    | some b =>
      have on (shown k) := ih shown n { v with batches := v.batches ++ [shown] } _ q p _ (h shown) (ok.enter k)
      simp only [Option.elim, left_enter] at on ⊢
      split; exacts [fun _ => on _ true, on _ false]
  | askPart i a next ih =>
    intro n v l q p s h ok
    rw [build]; cases found : l.getD i none with
    | none => exact (ih none n _ l q _ s (h.2.2 none) ok).mono le_rfl (Nat.sub_le _ _)
    | some place => exact ⟨h.1, ok place (List.mem_of_getElem? (mem_kept found)), fun part => ih part n _ l q _ s (h.2.2 part) ok⟩
theorem build_batches {P : VerifiableInference.Batch I.Mode → Prop} (fits : ∀ v, ∀ b ∈ sched v, Kept keeps b → P ⟨b.mode.1, b.members⟩) (adversary : Adversary (trying I)) : ∀ n v l, (build keeps sched adversary n v l).Batches P := by
  induction adversary with
  | «stop» => exact fun _ _ _ => trivial
  | query _ _ ih | sample _ _ ih => exact fun n v l d => ih _ _ _ _
  | nextBatch next ih =>
    rintro (_ | n) v l; · trivial
    rw [build]; cases chosen : sched v with
    | none => trivial
    | some b => simp only [Option.elim]; split; exacts [⟨fits v b chosen ‹_›, fun _ => ih _ _ _ _⟩, ih _ _ _ _]
  | askPart i a next ih => intro n v l; rw [build]; cases l.getD i none; exacts [ih _ _ _ _, fun part => ih _ _ _ _]
def bookOf (l : List (Shown (trying I))) : TryBook := l.foldl (fun b s => b.enter s.2.1.isSome) []
theorem book_more (l : List (Shown (trying I))) (s) : bookOf (l ++ [s]) = (bookOf l).enter s.2.1.isSome := List.foldl_append ..
theorem book_at (l : List (Shown (trying I))) : ((bookOf l).length = l.length ∧ (bookOf l).left = l.countP (·.2.1.isSome)) ∧ ∀ t, (bookOf l).getD t none = (l[t]?.bind (·.2.1)).map fun _ => (l.take t).countP (·.2.1.isSome) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨⟨rfl, rfl⟩, fun _ => rfl⟩
  | append_singleton l s ih =>
    obtain ⟨⟨a, b⟩, c⟩ := ih
    rw [book_more]
    refine ⟨⟨by simp [TryBook.enter, a], by rw [left_enter, b, List.countP_append]; cases e : s.2.1 <;> simp [e]⟩, fun t => ?_⟩
    have c := c t; rw [List.getD_eq_getElem?_getD] at c ⊢
    rcases lt_trichotomy t l.length with lt | rfl | gt
    · rw [TryBook.enter, List.getElem?_append_left (a ▸ lt), List.getElem?_append_left lt, List.take_append_of_le_length lt.le, c]
    · rw [TryBook.enter, List.getElem?_concat_length, List.take_left' rfl, b]; conv_lhs => rw [← a, List.getElem?_concat_length]
      cases e : s.2.1 <;> simp [e]
    · rw [List.getElem?_eq_none (by simp [TryBook.enter, a]; omega), List.getElem?_eq_none (by simp; omega)]; rfl
structure Beside (may : I.Mode → Prop) (v : ServiceView (trying I)) (u : ServiceView I) : Prop where
  same : whatLeft v = u
  drops : DropsOnly may v
  early : ∀ e ∈ v.parts, e.1 < v.batches.length
theorem Beside.turn {may v} {u : ServiceView I} (k : Beside may v u) (s : Shown (trying I)) (ok : ((s.2.1 = none → s.1.2 ∨ may s.1.1) ∧ (s.1.2 → s.2.1 = none)) ∧ ∀ own ∈ s.2.2, own.2.isSome = s.2.1.isSome) {more}
    (new : (s.2.1.map fun file => (s.1.1, file, s.2.2.filterMap fun own => own.2.map (own.1, ·))).toList = more) : Beside may { v with batches := v.batches ++ [s] } { u with batches := u.batches ++ more } := by
  refine ⟨?_, ⟨List.forall_mem_append.2 ⟨k.drops.1, List.forall_mem_singleton.2 ok⟩, fun e m => List.getElem?_append_left (k.early e m) ▸ k.drops.2 e m⟩, fun e m => (k.early e m).trans (by simp)⟩
  rw [← k.same, ← new]
  simp only [whatLeft, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  rw [List.filterMap_congr (l := v.parts) fun e m => by rw [List.getElem?_append_left (k.early e m), List.take_append_of_le_length (k.early e m).le]]
  cases s.2.1 <;> rfl
theorem beside {may} (W : World PMF I) (fits : ∀ v, ∀ b ∈ sched v, ¬Kept keeps b → b.mode.2 ∨ may b.mode.1) {top} (a : Adversary (trying I)) :
    ∀ q p n m v σ u, a.Bounded q p v.batches.length → InStep top u (build keeps sched a n v (bookOf v.batches)) → Beside may v u →
    ∀ u' ∈ (W.steps (scheduler top) (build keeps sched a n v (bookOf v.batches)).erase m u σ).support, Beside may (back top u') u' := by
  have ends {v u t} (st : InStep top u t) (e : (t.replay [] [] [] []).1 = v) (k : Beside may v u) : Beside may (back top u) u := by rwa [back, st, e]
  induction a with
  | «stop» => intro q p n m v σ u _ st k u' x; cases (PMF.mem_support_pure_iff ..).1 x; exact ends st rfl k
  | query x next ih =>
    intro q p n m v σ u b st k u' y
    obtain ⟨d, -, y⟩ := (PMF.mem_support_bind_iff ..).1 y
    exact ih d.1 _ _ n m { v with queryLog := v.queryLog ++ [(x, d.1)] } _ _ (b.2 _) (st.query _) ⟨k.same ▸ rfl, k.drops, k.early⟩ u' y
  | sample bound next ih =>
    intro q p n m v σ u b st k u' y
    obtain ⟨d, -, y⟩ := (PMF.mem_support_bind_iff ..).1 y
    exact ih d _ _ n m { v with randomSamples := v.randomSamples ++ [d.val] } _ _ (b d) (st.sample _) ⟨k.same ▸ rfl, k.drops, k.early⟩ u' y
  | askPart i x next ih =>
    intro q p n m v σ u b st k u' y
    have more r : ∀ e ∈ v.parts ++ [(i, x, r)], e.1 < v.batches.length := List.forall_mem_append.2 ⟨k.early, List.forall_mem_singleton.2 b.2.1⟩
    rw [build, (book_at _).2] at st y
    cases e : v.batches[i]?.bind (·.2.1) <;> rw [e] at st y
    · exact ih none _ _ n m { v with parts := v.parts ++ [(i, x, none)] } _ _ (b.2.2 _) st ⟨by rw [← k.same]; simp only [whatLeft, List.filterMap_append, List.filterMap_cons, e, Option.map_none, Option.map_some, List.filterMap_nil, List.append_nil], ⟨k.drops.1, List.forall_mem_append.2 ⟨k.drops.2, List.forall_mem_singleton.2 fun _ => rfl⟩⟩, more _⟩ u' y
    obtain ⟨d, -, y⟩ := (PMF.mem_support_bind_iff ..).1 y
    exact ih d.1 _ _ n m { v with parts := v.parts ++ [(i, x, d.1)] } _ _ (b.2.2 _) (InStep.part st _) ⟨by rw [← k.same]; simp only [whatLeft, List.filterMap_append, List.filterMap_cons, e, Option.map_none, Option.map_some, List.filterMap_nil, List.append_nil], ⟨k.drops.1, List.forall_mem_append.2 ⟨k.drops.2, List.forall_mem_singleton.2 fun z => nomatch e.symm.trans z⟩⟩, more _⟩ u' y
  | nextBatch next ih =>
    rintro q p (_ | n) m v σ u b st k u' y; · cases (PMF.mem_support_pure_iff ..).1 y; exact ends st rfl k
    rw [build] at st y
    cases chosen : sched v <;> rw [chosen] at st y; · cases (PMF.mem_support_pure_iff ..).1 y; exact ends st rfl k
    rename_i c
    have on s := ih s q p n; simp only [Option.elim] at st y
    split at y <;> rename_i kept
    · rw [if_pos kept] at st
      cases m; · cases (PMF.mem_support_pure_iff ..).1 y; exact ends st rfl k
      rw [Tree.erase, World.steps, show scheduler top u = some ⟨c.mode.1, c.members⟩ by simp only [scheduler, st [] [] [] [], Tree.replay]] at y
      obtain ⟨d, -, y⟩ := (PMF.mem_support_bind_iff ..).1 y
      have e := book_more v.batches (up d.1)
      exact on _ _ { v with batches := v.batches ++ [up d.1] } _ _ (by simpa using b _) (e ▸ st.batch d.1) (k.turn (up d.1) ⟨⟨fun e => absurd e (Option.some_ne_none _), nofun⟩, fun _ m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl⟩ (by simp [up, List.filterMap_map])) u' (e ▸ y)
    · rw [if_neg kept] at st
      have e := book_more v.batches (bare c); have t := k.turn (bare c) ⟨⟨fun _ => fits v c chosen kept, fun _ => rfl⟩, fun _ m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; rfl⟩ (more := []) rfl
      rw [List.append_nil] at t
      exact on _ _ { v with batches := v.batches ++ [bare c] } _ _ (by simpa using b _) (e ▸ st) t u' (e ▸ y)
variable {limits : Limits I.Mode} {admits : I.Mode → List ClientRequest → Prop}
def below (fits : ∀ m l, admits m l → keeps m l → limits.admits m l) (run : Run (trying I) (triedLimits { limits with admits })) : Run I limits where
  scheduler := scheduler (root keeps run.scheduler run.adversary run.batchCount)
  adversary c p := (root keeps run.scheduler run.adversary run.batchCount c p).erase
  batchCount := run.batchCount
  fits _ batch mem := Tree.replay_batch (P := fun b => limits.admits b.mode (b.members.map (·.1))) _ (build_batches (fun v b e k => fits _ _ (run.fits v b e) k.2) _ _ _ _) _ _ _ _ batch mem
  bounded c p := build_bounded _ _ _ [] _ _ _ (run.bounded c p) nofun
  few := run.few
theorem own_none {M β : Type} (b : VerifiableInference.Batch M) : ((b.members.zipIdx.filter (·.1.2)).map fun m => (m.1.1, (none : Option β))) = b.corrupted.map (·, none) := by
  unfold Batch.corrupted
  conv_rhs => rw [← List.zipIdx_map_fst 0 b.members, List.filter_map, List.map_map, List.map_map]
  rfl
section
variable (X : ServiceSimulator I A B) (leak : VerifiableInference.Batch I.Mode → PMF (A × B)) (count : ℕ)
structure Told (l : TryBook) (told : List (Option B)) (inner : List B) : Prop where
  above : told.length = l.length
  below : inner.length = l.left
  same : ∀ (t index : ℕ), l[t]? = some (some index) → ∃ x, told[t]? = some (some x) ∧ inner[index]? = some x
theorem Told.enter {l : TryBook} {told : List (Option B)} {inner : List B} (r : Told l told inner) (x : Option B) : Told (l.enter x.isSome) (told ++ [x]) (inner ++ x.toList) := by
  refine ⟨by simp [TryBook.enter, r.above], by rw [left_enter, List.length_append, r.below]; cases x <;> rfl, fun t index e => ?_⟩
  rcases Nat.lt_or_ge t l.length with lt | ge
  · obtain ⟨y, a, b⟩ := r.same t index ((List.getElem?_append_left lt).symm.trans e)
    exact ⟨y, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1, a], by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1, b]⟩
  obtain rfl : t = l.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp [TryBook.enter] at this; omega
  rw [TryBook.enter, List.getElem?_concat_length] at e
  cases x <;> simp at e
  exact ⟨_, by rw [← r.above, List.getElem?_concat_length], by rw [← e, ← r.below]; exact List.getElem?_concat_length⟩
theorem build_ideal (adversary : Adversary (trying I)) : ∀ n m v l σ told inner, n ≤ m → Told l told inner →
    (build keeps sched adversary n v l).out (X.world leak count) m (σ, inner) = ((triedSimulator X).world (triedLeak keeps leak) count).steps sched adversary n v ((σ, l), told) := by
  induction adversary with
  | «stop» => exact fun _ _ _ _ _ _ _ _ _ => rfl
  | query x next ih =>
    intro n m v l σ told inner enough r
    simp only [build, Tree.out, World.steps, ServiceSimulator.world, triedSimulator, bind, PMF.bind_map, Function.comp_def, PMF.map_comp]
    exact congrArg _ (funext fun y => ih _ _ _ _ _ _ _ _ enough r)
  | sample b next ih => exact fun n m v l σ told inner enough r => congrArg (PMF.bind _) (funext fun d => ih _ _ _ _ _ _ _ _ enough r)
  | nextBatch next ih =>
    rintro (_ | n) m v l σ told inner enough r; · rfl
    rw [build, World.steps]; cases sched v with
    | none => rfl
    | some b =>
      simp only [Option.elim, ServiceSimulator.world, triedSimulator, bind, pure, PMF.bind_bind, PMF.pure_bind, triedLeak] at ih ⊢
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      split
      · simp only [Tree.out, bind, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, Prod.map_fst, Prod.map_snd]
        refine congrArg _ (funext fun x => congrArg _ (funext fun made => Eq.trans (ih _ _ _ _ _ _ _ _ (by omega) (r.enter (some x.2))) ?_))
        simp only [up, List.map_map, Function.comp_def, ← (‹_ ∧ _› : Kept keeps b).1]; rfl
      · simp only [PMF.pure_bind]
        have := r.enter none; rw [Option.toList_none, List.append_nil] at this
        refine (ih _ _ _ _ _ _ _ _ (by omega) this).trans ?_
        have z {α β : Type} (l : List α) : (l.zipIdx.map fun m => (m.1, (none : Option β))) = l.map (·, none) := by
          conv_rhs => rw [← List.zipIdx_map_fst 0 l, List.map_map]
          rfl
        simp only [bare, z]; rfl
  | askPart i a next ih =>
    intro n m v l σ told inner enough r
    rw [build, World.steps]; cases found : l.getD i none with
    | none =>
      simp only [Option.elim, ServiceSimulator.world, triedSimulator, found] at ih ⊢
      cases told[i]? <;> simp only [bind, pure, PMF.pure_map, PMF.pure_bind] <;> exact ih _ _ _ _ _ _ _ _ enough r
    | some place =>
      obtain ⟨x, one, two⟩ := r.same i place (mem_kept found)
      simp only [Option.elim, Tree.out, ServiceSimulator.world, triedSimulator, found, one, two, bind, PMF.bind_map, Function.comp_def, PMF.map_comp] at ih ⊢
      exact congrArg _ (funext fun y => ih _ _ _ _ _ _ _ _ enough r)
end
variable {S : Service I} {attempt : Attempt S} (tries : Tries S attempt admits keeps) (h : Hash)
theorem at_batch {J : Interface} (S : Service J) (σ) (b : VerifiableInference.Batch J.Mode) : (S.world.at h).batch σ b = ((S.batch σ b.mode (b.members.map (·.1))).run h).map fun made =>
    ((b.mode, made.1, (b.members.zipIdx.filter (·.1.2)).map fun m => (m.1.1, made.2.1 m.2)), made.2.2) := rb h _ _
include tries in
theorem build_real (fits : ∀ v, ∀ b ∈ sched v, admits b.mode.1 (b.members.map (·.1))) (adversary : Adversary (trying I)) : ∀ n m v l σ, n ≤ m →
    (build keeps sched adversary n v l).out (S.world.at h) m σ = ((byTries S attempt).world.at h).steps sched adversary n v (σ, l) := by
  induction adversary with
  | «stop» => exact fun _ _ _ _ _ _ => rfl
  | query x next ih => exact fun n m v l σ enough => (PMF.pure_bind _ _).trans (Eq.symm ((PMF.pure_bind _ _).trans (ih _ _ _ _ _ _ enough).symm))
  | sample b next ih => exact fun n m v l σ enough => congrArg (PMF.bind _) (funext fun d => ih _ _ _ _ _ _ enough)
  | nextBatch next ih =>
    rintro (_ | n) m v l σ enough; · rfl
    rw [build, World.steps]; cases chosen : sched v with
    | none => rfl
    | some b =>
      have e : ((byTries S attempt).batch (σ, l) b.mode (b.members.map (·.1))).run h = _ := Ride.run_bind ..
      rw [tries h σ _ _ (fits v b chosen)] at e
      replace e : _ = (if Kept keeps b then ((S.batch σ b.mode.1 (b.members.map (·.1))).run h).map fun made => (some made.1, fun i => some (made.2.1 i), made.2.2, l.enter true) else PMF.pure (none, fun _ => none, σ, l.enter false) : PMF (_ × _ × (byTries S attempt).State)) := e.trans (by
        obtain ⟨⟨m, _ | _⟩, u⟩ := b <;> by_cases c : keeps m (u.map (·.1)) <;> simp [c, Kept, PMF.bind_map, Function.comp_def, RandomizedOracleAlgorithm.run, Option.filter] <;> rfl)
      obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [Option.elim, at_batch, e, bind]
      split
      · rw [Tree.out, at_batch]
        simp only [PMF.map, bind, PMF.bind_bind, Function.comp_def, RandomizedOracleAlgorithm.run, PMF.pure_bind]
        erw [PMF.bind_bind, PMF.bind_bind]
        refine congrArg (PMF.bind _) (funext fun made => ?_)
        erw [PMF.pure_bind, PMF.pure_bind]
        exact Eq.trans (ih _ n m _ _ made.2.2 (by omega)) (by simp only [up, List.map_map, Function.comp_def, ← ‹Kept keeps b›.1])
      · simp only [PMF.pure_bind, RandomizedOracleAlgorithm.run, PMF.pure_map, own_none]
        erw [PMF.pure_bind]; exact ih _ n (m + 1) _ _ _ (by omega)
  | askPart i a next ih =>
    intro n m v l σ enough
    rw [build, World.steps]
    show _ = PMF.bind (RandomizedOracleAlgorithm.run h ((l.getD i none).elim _ _)) _
    cases l.getD i none with
    | none => exact Eq.symm ((PMF.pure_bind _ _).trans (ih _ _ _ _ _ _ enough).symm)
    | some place =>
      refine Eq.symm (((congrArg (PMF.bind · _) (rb h _ _)).trans (PMF.bind_bind ..)).trans ?_)
      exact congrArg (PMF.bind _) (funext fun y => (PMF.pure_bind ..).trans (ih _ _ _ _ _ _ enough).symm)
variable (fits : ∀ m l, admits m l → keeps m l → limits.admits m l)
include tries
theorem real (run : Run (trying I) (triedLimits { limits with admits })) : ((byTries S attempt).world.experiment run.scheduler run.adversary run.batchCount).run h =
    ((S.world.experiment (below fits run).scheduler (below fits run).adversary run.batchCount).run h).map (back (root keeps run.scheduler run.adversary run.batchCount)) := by
  rw [World.experiment_at, World.experiment_at]
  refine Eq.symm ((experiment_back (S.world.at h) _ _).trans ?_)
  have e : ((byTries S attempt).world.at h).start = _ := rb h _ _
  rw [World.experiment, e]
  refine Eq.symm ((PMF.bind_map _ _ _).trans ?_)
  exact congrArg (PMF.bind _) (funext fun s => (build_real tries h run.fits _ _ _ _ [] _ le_rfl).symm)
include fits
omit h in
/-- **Dropped tries tell that they are dropped**, at the error of the service. -/
theorem hides {X : ServiceSimulator I A B} {leak error} (base : ZeroKnowledgeBy X S leak limits error) : ZeroKnowledgeBy (triedSimulator X) (byTries S attempt) (triedLeak keeps leak) (triedLimits { limits with admits }) error := by
  intro run
  obtain ⟨near, consistent⟩ := base (below fits run)
  let top := root keeps run.scheduler run.adversary run.batchCount
  have ideal : ((triedSimulator X).world (triedLeak keeps leak) run.batchCount).experiment run.scheduler run.adversary run.batchCount =
      ((X.world leak run.batchCount).experiment (scheduler top) (fun c p => (top c p).erase) run.batchCount).map (back top) := by
    refine Eq.symm ((experiment_back (X.world leak run.batchCount) _ _).trans ?_)
    simp only [World.experiment, ServiceSimulator.world, triedSimulator, bind, PMF.bind_map, Function.comp_def, PMF.map_comp]
    exact congrArg _ (funext fun s => build_ideal X leak _ _ _ _ _ _ _ [] [] le_rfl ⟨rfl, rfl, nofun⟩)
  dsimp only
  rw [ideal]
  refine ⟨?_, ?_⟩
  · simp only [statisticalDistance, VerifiableInference.Prob, real tries _ fits run, eventProbability, PMF.toOuterMeasure_map_apply] at near ⊢
    exact iSup_le fun event => (le_iSup_of_le (back top ⁻¹' event) le_rfl).trans near
  · simp only [eventProbability, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left] at consistent ⊢
    intro u mem bad
    refine consistent mem ?_
    obtain ⟨s, -, mem⟩ := (PMF.mem_support_bind_iff _ _ _).1 mem
    have e := (beside (may := fun _ => True) (top := top) _ (fun _ _ _ _ => .inr trivial) _ _ _ _ _ ⟨_, _, [], [], [], []⟩ _ _ (run.bounded ..) (fun _ _ _ _ => rfl) ⟨rfl, ⟨nofun, nofun⟩, nofun⟩ u mem).same
    exact fun ok => bad (by rw [← e] at ok; exact ok)
omit h in
/-- **What holds in every run of the service holds of what left.** -/
theorem holds {P may} (base : HoldsInEveryRun S limits P) (only : ∀ m l, admits m l → ¬keeps m l → may m) : HoldsInEveryRun (byTries S attempt) (triedLimits { limits with admits }) fun hash view => DropsOnly may view ∧ P hash (whatLeft view) := fun run h view m => by
  rw [real tries h fits, PMF.support_map] at m
  obtain ⟨u, m, rfl⟩ := m
  have p := base (below fits run) h u m
  rw [World.experiment_at] at m
  obtain ⟨s, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  have e := beside (may := may) (top := root keeps run.scheduler run.adversary run.batchCount) _ (fun v b e n => (em _).imp_right fun c => only _ _ (run.fits v b e) fun k => n ⟨Bool.eq_false_iff.2 c, k⟩) _ _ _ _ _ ⟨_, _, [], [], [], []⟩ _ _ (run.bounded ..) (fun _ _ _ _ => rfl) ⟨rfl, ⟨nofun, nofun⟩, nofun⟩ u m
  exact ⟨e.drops, e.same.symm ▸ p⟩
end Tried
end KL
