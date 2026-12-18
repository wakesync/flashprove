-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKitsHides.lean: zero knowledge with links for several kits, from that of their services as one. After KL/KeyedHides; here a link takes one turn for each kit. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.KeyedKitsSystem
import KL.KeyedHides
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Linking Relation)
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical
namespace Proof.Turns
open CommitAndProve (AdvVerifier)
open CommitAndProve.Preprocessing (Simulator idealLoop realLoop)
open Hides (Coupled served)

/-! ## Requests that take several turns of a service -/

/-- The turns of a request, the ask for a part of its first turn, and how its proof is read off the answers and the earlier sessions. -/
structure Reads (I : Interface) (X Pf : Type) where
  batches : X → List (VerifiableInference.Batch I.Mode)
  ask : X → Option I.Ask
  proof : List (X × Pf) → X → List (Shown I) → Option I.Part → Pf
  some : ∀ x, (ask x).isSome → batches x ≠ []

section
variable {I : Interface} {IVK X Pf : Type} (D : Reads I X Pf) (Z : CommitAndProve.View 256 IVK X Pf → Option X)
/-- The turns so far. -/
def seen (sessions : List (X × Pf)) : ℕ := (sessions.map fun one => (D.batches one.1).length).sum
theorem seen_more (sessions : List (X × Pf)) (x π) : seen D (sessions ++ [(x, π)]) = seen D sessions + (D.batches x).length := by simp [seen]
def gather : ℕ → (List (Shown I) → Adversary I) → Adversary I
  | 0, next => next []
  | m + 1, next => .nextBatch fun shown => gather m fun rest => next (shown :: rest)
theorem gather_bounded {q p} : ∀ m s (next : List (Shown I) → Adversary I), (∀ l, (next l).Bounded q p (s + m)) → (gather m next).Bounded q p s
  | 0, _, _, k => k []
  | m + 1, s, _, k => fun _ => gather_bounded m (s + 1) _ fun l => by rw [Nat.add_right_comm]; exact k _
/-- The watcher as an adversary. It carries its view. -/
def adversary : AdvVerifier 256 X Pf → CommitAndProve.View 256 IVK X Pf → Adversary I
  | .halt, _ => .stop
  | .query q k, v => .query q fun r => adversary (k r) { v with trace := v.trace ++ [(q, r)] }
  | .sample m k, v => .sample m fun r => adversary (k r) { v with coins := v.coins ++ [r.val] }
  | .request k, v => match Z v with
    | none => .stop
    | some x => gather (D.batches x).length fun shown => match D.ask x with
      | none => adversary (k x (D.proof v.sessions x shown none)) (served v x (D.proof v.sessions x shown none))
      | some a => .askPart (seen D v.sessions) a fun p => adversary (k x (D.proof v.sessions x shown p)) (served v x (D.proof v.sessions x shown p))
/-- The watcher's view, rebuilt by running it again on the lists of the service's view, and the turns of the open request so far. -/
def replay : AdvVerifier 256 X Pf → CommitAndProve.View 256 IVK X Pf → List (Shown I) → List (ℕ × I.Ask × Option I.Part) → QueryLog → List ℕ → CommitAndProve.View 256 IVK X Pf × ℕ
  | .halt, v, _, _, _, _ => (v, 0)
  | .query _ _, v, _, _, [], _ => (v, 0)
  | .query q k, v, b, p, e :: l, c => replay (k e.2) { v with trace := v.trace ++ [(q, e.2)] } b p l c
  | .sample _ _, v, _, _, _, [] => (v, 0)
  | .sample _ k, v, b, p, l, r :: c => replay (k (Fin.ofNat _ r)) { v with coins := v.coins ++ [r] } b p l c
  | .request k, v, b, p, l, c => match Z v with
    | none => (v, 0)
    | some x => let n := (D.batches x).length; if b.length < n then (v, b.length) else match D.ask x, p with
      | none, p => replay (k x (D.proof v.sessions x (b.take n) none)) (served v x (D.proof v.sessions x (b.take n) none)) (b.drop n) p l c
      | some _, [] => (v, 0)
      | some _, e :: p => replay (k x (D.proof v.sessions x (b.take n) e.2.2)) (served v x (D.proof v.sessions x (b.take n) e.2.2)) (b.drop n) p l c
/-- The next turn of the open request. -/
def nextTurn (now : CommitAndProve.View 256 IVK X Pf × ℕ) : Option (VerifiableInference.Batch I.Mode) := (Z now.1).bind fun x => (D.batches x)[now.2]?

theorem bounded {count : ℕ} (few : ∀ v x, Z v = some x → seen D v.sessions + (D.batches x).length ≤ count) (V : AdvVerifier 256 X Pf) :
    ∀ (v : CommitAndProve.View 256 IVK X Pf) t q p, V.QueryBound t → t ≤ q → count ≤ p + seen D v.sessions → (adversary D Z V v).Bounded q p (seen D v.sessions) := by
  induction V with
  | halt => intros; trivial
  | query x k ih =>
    intro v t q p b le le'
    cases t with
    | zero => exact b.elim
    | succ t => exact ⟨by omega, fun r => ih r { v with trace := v.trace ++ [(x, r)] } t _ _ (b r) (by omega) le'⟩
  | sample m k ih => exact fun v t q p b le le' r => ih r { v with coins := v.coins ++ [r.val] } t q p (b r) le le'
  | request k ih =>
    intro v t q p b le le'
    have next : ∀ x π p, count ≤ p + (seen D v.sessions + (D.batches x).length) → (adversary D Z (k x π) (served v x π)).Bounded q p (seen D v.sessions + (D.batches x).length) := fun x π p le' =>
      seen_more D .. ▸ ih x π (served v x π) t q p (by cases t <;> exact b x π) le (by rwa [seen_more])
    rw [adversary]
    cases chosen : Z v with
    | none => trivial
    | some x =>
      have := few v x chosen
      refine gather_bounded _ _ _ fun shown => ?_
      cases asked : D.ask x with
      | none => exact next _ _ _ (by omega)
      | some a =>
        have := List.length_pos_iff.2 (D.some x (by simp [asked]))
        exact ⟨by omega, by omega, fun _ => next _ _ _ (by omega)⟩

/-- Turns one after the other. -/
def inTurn (W : World PMF I) : List (VerifiableInference.Batch I.Mode) → W.State → PMF (List (Shown I) × W.State)
  | [], w => PMF.pure ([], w)
  | b :: rest, w => (W.batch w b).bind fun made => (inTurn W rest made.2).map fun out => (made.1 :: out.1, out.2)
theorem gather_steps (W : World PMF I) (scheduler) (n) : ∀ (l : List (VerifiableInference.Batch I.Mode)) (next : List (Shown I) → Adversary I) (u : ServiceView I) w,
    (∀ b, b.length < l.length → scheduler { u with batches := u.batches ++ b } = l[b.length]?) →
    W.steps scheduler (gather l.length next) (n + l.length) u w = (inTurn W l w).bind fun out => W.steps scheduler (next out.1) n { u with batches := u.batches ++ out.1 } out.2
  | [], next, u, w, _ => by simp [gather, inTurn]
  | b :: rest, next, u, w, k => by
    have now : scheduler u = some b := by simpa using k [] (Nat.succ_pos _)
    simp only [List.length_cons, gather, ← Nat.add_assoc, World.steps, now, inTurn, PMF.bind_bind, PMF.bind_map]
    refine congrArg _ (funext fun made => (gather_steps W scheduler n rest _ _ _ fun more lt => ?_).trans ?_)
    · simpa using k (made.1 :: more) (Nat.succ_lt_succ lt)
    · simp [Function.comp_def]
/-- One request in a world: its turns, and the part if one is asked. -/
def turn (W : World PMF I) (number : ℕ) (x : X) (w : W.State) : PMF ((List (Shown I) × Option I.Part) × W.State) :=
  (inTurn W (D.batches x) w).bind fun made => match D.ask x with
    | none => PMF.pure ((made.1, none), made.2)
    | some a => (W.part made.2 number a).map fun p => ((made.1, p.1), p.2)
end

section
variable {I : Interface} {Key Model Safeguards Request Told : Type} {A : Argument 256 Key Model Safeguards Request} (D : Reads I (Key × Request) A.Proof) (Z : A.Environment)
/-- **The argument's loop is an image of the service's steps**, if each move is coupled. -/
theorem loop_eq (W : World PMF I) (S : Simulator A Told) (shown : Key × Request → Told) (Rel : List ((Key × Request) × A.Proof) → W.State → S.State → Prop) {count : ℕ}
    (few : ∀ v x, Z v = some x → seen D v.sessions + (D.batches x).length ≤ count) (draw : ∀ m, W.draw m = PMF.uniformOfFintype _)
    (query : ∀ ss w s q, Rel ss w s → Coupled (W.query w q) (S.answer s q) fun a b => a.1 = b.1 ∧ Rel ss a.2 b.2)
    (prove : ∀ v w s x, Z v = some x → Rel v.sessions w s → Coupled (turn D W (seen D v.sessions) x w) (S.prove s x (shown x))
      fun a b => a.1.1.length = (D.batches x).length ∧ b.1 = D.proof v.sessions x a.1.1 ((D.ask x).bind fun _ => a.1.2) ∧ Rel (v.sessions ++ [(x, b.1)]) a.2 b.2)
    (F : ServiceView I → A.View × ℕ) (V : AdvVerifier 256 (Key × Request) A.Proof) : ∀ (v : A.View) (u : ServiceView I) n w s, seen D v.sessions + n = count → Rel v.sessions w s →
      (∀ b p l c, F ⟨u.commitment, u.published, u.batches ++ b, u.parts ++ p, u.queryLog ++ l, u.randomSamples ++ c⟩ = replay D Z V v b p l c) →
      (W.steps (fun u => nextTurn D Z (F u)) (adversary D Z V v) n u w).map (fun u => (F u).1) = idealLoop A S shown Z V v s := by
  induction V with
  | halt =>
    intro v u n w s _ _ back
    have : F u = (v, 0) := by simpa [replay] using back [] [] [] []
    exact (PMF.pure_map ..).trans (by rw [this]; rfl)
  | query q k ih =>
    intro v u n w s total rel back
    refine (PMF.map_bind ..).trans (query _ w s q rel _ _ _ ?_)
    rintro ⟨r, w⟩ ⟨_, s⟩ ⟨rfl, rel⟩
    refine ih r { v with trace := v.trace ++ [(q, r)] } { u with queryLog := u.queryLog ++ [(q, r)] } n w s total rel fun b p l c => ?_
    simpa [replay] using back b p ((q, r) :: l) c
  | sample m k ih =>
    intro v u n w s total rel back
    refine (PMF.map_bind ..).trans ?_
    rw [draw]
    refine congrArg _ (funext fun r => ?_)
    refine ih r { v with coins := v.coins ++ [r.val] } { u with randomSamples := u.randomSamples ++ [r.val] } n w s total rel fun b p l c => ?_
    simpa [replay] using back b p l (r.val :: c)
  | request k ih =>
    intro v u n w s total rel back
    cases chosen : Z v with
    | none =>
      have now : F u = (v, 0) := by simpa [replay, chosen] using back [] [] [] []
      simp only [adversary, idealLoop, chosen]
      exact (PMF.pure_map ..).trans (by rw [now])
    | some x =>
      have le := few v x chosen
      obtain ⟨n, rfl⟩ : ∃ m, n = m + (D.batches x).length := ⟨n - (D.batches x).length, by omega⟩
      have step := fun parts : Option I.Part → List _ => prove v w s x chosen rel A.View (fun a => (W.steps (fun u => nextTurn D Z (F u))
        (let π := D.proof v.sessions x a.1.1 ((D.ask x).bind fun _ => a.1.2); adversary D Z (k x π) (served v x π)) n
          { u with batches := u.batches ++ a.1.1, parts := u.parts ++ parts a.1.2 } a.2).map fun u => (F u).1)
        fun out => idealLoop A S shown Z (k x out.1) (served v x out.1) out.2
      simp only [adversary, idealLoop, chosen]
      rw [gather_steps W _ n _ _ u w fun b lt => by
        have : F { u with batches := u.batches ++ b } = (v, b.length) := by simpa [replay, chosen, lt] using back b [] [] []
        simp only [this, nextTurn, chosen, Option.bind_some]]
      simp only [turn, PMF.bind_bind] at step
      cases asked : D.ask x with
      | none =>
        simp only [asked, PMF.pure_bind] at step
        refine Eq.trans (PMF.map_bind ..) (Eq.trans ?_ (step (fun _ => []) ?_))
        · simp only [List.append_nil, Option.bind_none]
        rintro ⟨⟨sh, part⟩, w⟩ ⟨_, s⟩ ⟨long, rfl, rel⟩
        refine ih _ _ _ _ n w s (by rw [seen_more]; omega) rel fun b p l c => ?_
        simpa [replay, chosen, asked, ← long] using back (sh ++ b) p l c
      | some a =>
        simp only [asked, PMF.bind_map] at step
        refine Eq.trans (PMF.map_bind ..) (Eq.trans ?_ (step (fun p => [(seen D v.sessions, a, p)]) ?_))
        · exact congrArg _ (funext fun _ => PMF.map_bind ..)
        rintro ⟨⟨sh, part⟩, w⟩ ⟨_, s⟩ ⟨long, rfl, rel⟩
        refine ih _ _ _ _ n w s (by rw [seen_more]; omega) rel fun b p l c => ?_
        simpa [replay, chosen, asked, ← long] using back (sh ++ b) ((seen D v.sessions, a, part) :: p) l c
end

/-! ## The argument for kits over the whole service -/

open Hides (honestAt repeating run_ruled run_pure proofOf_first)
variable {K : Kits} {provider : K.Provider} {Key : Type} {key : Key → K.Place × ℕ}
abbrev Link (K : Kits) : Type := (K.Kit → Bytes × Bytes) × (K.Kit → Bytes × Bytes)
abbrev Sessions (K : Kits) (Key : Type) : Type := List ((Key × Option Request) × (Link K ⊕ Option (Link K) × Proof))
/-- The latest link, the links so far, and the requests since the latest link. -/
def last (sessions : Sessions K Key) : Option (Link K) := (sessions.filterMap (·.2.getLeft?)).getLast?
def links (sessions : Sessions K Key) : ℕ := (sessions.map (·.1)).countP (·.2.isNone)
def recent (sessions : Sessions K Key) : ℕ := ((sessions.map (·.1)).reverse.takeWhile (·.2.isSome)).length
theorem last_link (sessions : Sessions K Key) (x link) : last (sessions ++ [(x, .inl link)]) = some link := by simp [last]
theorem last_batch (sessions : Sessions K Key) (x π) : last (sessions ++ [(x, .inr π)]) = last sessions := by simp [last]
def filesOf : List (Shown K.wholeFace) → K.Kit → List ProofFiles
  | [] => fun _ => []
  | shown :: rest => Function.update (filesOf rest) shown.1.1 ((shown.2.1.bind Sum.getRight?).getD [])
def linkFrom (files : K.Kit → List ProofFiles) : Link K := let link kit := linkOf (K.modes kit) (K.part kit) (files kit); ((link · |>.1), (link · |>.2))
abbrev linkTurn (kit : K.Kit) : VerifiableInference.Batch K.wholeFace.Mode := ⟨⟨kit, none⟩, []⟩
abbrev requestTurn (named : K.Place × ℕ) (request : Request) : VerifiableInference.Batch K.wholeFace.Mode := ⟨⟨named.1.1, some named.1.2⟩, [(alone named.2 request, true)]⟩
variable (key) in
def reads : Reads K.wholeFace (Key × Option Request) (Link K ⊕ Option (Link K) × Proof) where
  batches x := x.2.elim ((List.finRange _).map linkTurn) fun request => [requestTurn (key x.1) request]
  ask x := x.2.bind fun request => if request.bits.isSome then some () else none
  proof sessions x shown bitCheck := x.2.elim (.inl (linkFrom (filesOf shown))) fun _ => .inr (last sessions, shown.head?.elim (proofOf CodeToy.Argument.noFiles none none) fun one =>
    proofOf ((one.2.1.bind Sum.getLeft?).elim CodeToy.Argument.noFiles (·.1)) ((one.2.2.head?.bind (·.2)).bind (·.2)) bitCheck)
  some := fun | (_, none), k => nomatch k | (_, some _), _ => nofun
theorem short (x) : ((reads key).batches x).length ≤ K.last + 1 := by obtain ⟨_, _ | _⟩ := x <;> simp [reads]
theorem seen_le (sessions : Sessions K Key) : seen (reads key) sessions ≤ sessions.length * (K.last + 1) := by
  induction sessions with
  | nil => exact Nat.zero_le _
  | cons one rest ih => have := short (key := key) one.1; simp only [seen, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at ih ⊢; omega

variable (provider key) in
abbrev linked := (Kits.linking provider key).argument
variable (provider key) in
abbrev keys : (linked provider key).Keys := Argument.Keys.withCommitKeys (A := Kits.argument provider key) (((), ()), fun name => (key name, key name))
variable {Drawn : Type} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × ((provider.service model safeguards kit).within (budget kit)).State)}
  {model : K.Model} {safeguards : K.Safeguards}
variable (provider budget draw outset model safeguards) in
/-- The whole service under the rule, which hands out the first slot of a bit check alone. -/
abbrev firstOnly := ((provider.whole budget draw outset model safeguards).underRule endRule).trimming (I := K.wholeFace) (firstSlots 1)
abbrev Whole (provider : K.Provider) (model : K.Model) (safeguards : K.Safeguards) : Type := ∀ kit, List Served × (provider.service model safeguards kit).State

theorem link_step (hash : Hash) (σ : Whole provider model safeguards) (who kit) (allowed : (σ kit).1.count .link < (budget kit).links) :
    ((firstOnly provider budget draw outset model safeguards).world.at hash).batch (σ, who) (linkTurn kit) =
      (((provider.service model safeguards kit).link (σ kit).2 ((σ kit).1.count .link + 1)).run (endRule.on hash)).map fun made =>
        ((⟨kit, none⟩, some (.inr made.1), []), Function.update σ kit ((σ kit).1 ++ [.link], made.2), who ++ [kit]) := by
  replace allowed : (budget kit).Allows (σ kit).1 (none : Option (K.Mode kit)) := allowed
  simp only [World.at, Service.world, Service.trimming, Service.underRule, Kits.Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, bind, through_run_bind, run_underRule, if_pos allowed, run_pure,
    PMF.bind_bind, PMF.pure_bind]
  exact congrArg _ (funext fun _ => PMF.pure_bind ..)
theorem each_done {hash} : ∀ {n} {α : Fin n → Type} (a : ∀ i, α i), (each fun i => .done (a i)).run hash = PMF.pure a
  | 0, _, _ => congrArg PMF.pure (funext finZeroElim)
  | _ + 1, _, a => by
    rw [Star.run_each]
    exact (PMF.pure_bind ..).trans (by rw [each_done, PMF.pure_map]; exact congrArg _ (Fin.cons_self_tail a))
/-- Link turns at different kits are one link of each. -/
theorem link_steps (hash : Hash) (start : Whole provider model safeguards) (allowed : ∀ kit, (start kit).1.count .link < (budget kit).links) : ∀ (l : List K.Kit) (σ : Whole provider model safeguards) who, l.Nodup → (∀ kit ∈ l, σ kit = start kit) →
    inTurn ((firstOnly provider budget draw outset model safeguards).world.at hash) (l.map linkTurn) (σ, who) =
      ((each fun kit => if kit ∈ l then (provider.service model safeguards kit).link (start kit).2 ((start kit).1.count .link + 1) else .done ([], (start kit).2)).run (endRule.on hash)).map fun made =>
        (l.map fun kit => (⟨kit, none⟩, some (.inr (made kit).1), []), fun kit => if kit ∈ l then ((start kit).1 ++ [.link], (made kit).2) else σ kit, who ++ l)
  | [], σ, who, _, _ => by simp [inTurn, each_done, PMF.pure_map]; rfl
  | kit :: l, σ, who, apart, same => by
    obtain ⟨fresh, apart⟩ := List.nodup_cons.1 apart
    have here := same kit List.mem_cons_self
    rw [List.map_cons, inTurn, link_step hash σ who kit (here ▸ allowed kit), Star.each_first (g := fun j => if j ∈ l then (provider.service model safeguards j).link (start j).2 ((start j).1.count .link + 1) else .done ([], (start j).2)) kit
      fun j ne => by simp [ne], if_pos List.mem_cons_self, here, PMF.map_bind]
    refine (PMF.bind_map ..).trans (congrArg _ (funext fun made => ?_))
    refine (congrArg (PMF.map _) (link_steps hash start allowed l (Function.update σ kit ((start kit).1 ++ [.link], made.2)) (who ++ [kit]) apart fun j m => (Function.update_of_ne (ne_of_mem_of_not_mem m fresh) ..).trans (same j (List.mem_cons_of_mem _ m)))).trans ?_
    refine (PMF.map_comp ..).trans (Eq.trans (congrArg (PMF.map · _) (funext fun rest => Prod.ext ?_ (Prod.ext (funext fun j => ?_) (by simp)))) (PMF.map_comp ..).symm)
    · simp only [Function.comp, List.map_cons, Function.update_self]
      exact congrArg _ (List.map_congr_left fun j m => by rw [Function.update_of_ne (ne_of_mem_of_not_mem m fresh)])
    · by_cases e : j = kit
      · subst e; simp [fresh]
      · simp [e]
theorem filesOf_map (files : K.Kit → List ProofFiles) : ∀ l : List K.Kit, ∀ kit ∈ l, filesOf (l.map fun kit => ((⟨kit, none⟩, some (.inr (files kit)), []) : Shown K.wholeFace)) kit = files kit
  | j :: l, kit, m => by
    by_cases e : kit = j
    · subst e; simp [filesOf]
    · simpa [filesOf, e] using filesOf_map files l kit (by simpa [e] using m)
/-- The counts of the whole service fit the sessions. -/
def Counts (now : Sessions K Key) (w : Whole provider model safeguards × List K.Kit) : Prop := w.2.length = seen (reads key) now ∧
  ∀ kit, w.2.count kit = (w.1 kit).1.length ∧ (w.1 kit).1.count .link = links now ∧ ((w.1 kit).1.reverse.takeWhile (· ≠ .link)).count .batch ≤ recent now
abbrev held (coins : provider.Randomness) (now : Sessions K Key) (σ : Whole provider model safeguards) : (linked provider key).State :=
  (last now, ⟨model, safeguards, coins, (σ · |>.2), (σ · |>.1.count .batch), links now⟩)

/-- One honest request or link. -/
theorem real_turn (hash : Hash) (coins : provider.Randomness) (sessions : Sessions K Key) (x : Key × Option Request) (w) (counts : Counts (key := key) sessions w)
    (allowed : ∀ kit, x.2.elim (links sessions < (budget kit).links) fun _ => recent sessions < (budget kit).batches) :
    Coupled (turn (reads key) ((firstOnly provider budget draw outset model safeguards).world.at hash) (seen (reads key) sessions) x w) ((honestAt (keys provider key) hash).prove (held coins sessions w.1) x ())
      fun a b => a.1.1.length = ((reads key).batches x).length ∧ b.1 = (reads key).proof sessions x a.1.1 (((reads key).ask x).bind fun _ => a.1.2) ∧ let now := sessions ++ ([(x, b.1)] : Sessions K Key)
        Counts (key := key) now a.2 ∧ b.2 = held coins now a.2.1 := by
  intro γ f g same
  obtain ⟨σ, who⟩ := w
  obtain ⟨name, _ | request⟩ := x
  · have steps := link_steps (draw := draw) (outset := outset) hash σ (fun kit => (counts.2 kit).2.1.trans_lt (allowed kit)) (List.finRange _) σ who (List.nodup_finRange _) fun _ _ => rfl
    have number kit : (σ kit).1.count .link = links sessions := (counts.2 kit).2.1
    simp only [List.mem_finRange, if_true, number] at steps
    simp only [turn, reads, Option.elim_none, Option.bind_none, honestAt, Linking.argument, Kits.linking, Kits.argument, CommitAndProve.run_bind, run_ruled,
      bind, through_run_bind, run_pure, PMF.bind_bind, PMF.pure_bind, CommitAndProve.OracleAlgorithm.run]
    refine (congrArg (PMF.bind · _) steps).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun made => same _ _ ⟨?_, ?_, ⟨?_, fun kit => ?_⟩, ?_⟩)))
    · simp [reads]
    · exact congrArg (Sum.inl <| linkFrom ·) (funext fun kit => filesOf_map (made · |>.1) _ kit (List.mem_finRange _)).symm
    · rw [seen_more, ← counts.1]; simp [reads]
    · have := counts.2 kit
      simp [links, List.count_finRange] at this ⊢
      exact ⟨this.1, this.2.1⟩
    · simp [held, last_link, links]; rfl
  · let kit := (key name).1.1
    have within : (budget kit).Allows (σ kit).1 (some (key name).1.2) := (counts.2 kit).2.2.trans_lt (allowed kit)
    have place : (who ++ [kit])[seen (reads key) sessions]? = some kit := by simp [← counts.1]
    have number : batchAt ((σ kit).1 ++ [.batch]) (((who ++ [kit]).take (seen (reads key) sessions)).count kit) = some ((σ kit).1.count .batch) := by simp [← counts.1, (counts.2 kit).1, batchAt]
    have next (state π) : let now := sessions ++ ([((name, some request), .inr π)] : Sessions K Key); let τ := Function.update σ kit ((σ kit).1 ++ [.batch], state)
        Counts (key := key) now (τ, who ++ [kit]) ∧ ((last sessions, ⟨model, safeguards, coins, Function.update (σ · |>.2) kit state, Function.update (σ · |>.1.count .batch) kit ((σ kit).1.count .batch + 1), links sessions⟩) : (linked provider key).State) = held coins now τ := by
      refine ⟨⟨by rw [seen_more, ← counts.1]; simp [reads], fun j => ?_⟩, ?_⟩
      · have := counts.2 j
        by_cases u : j = kit
        · subst u; simp [links, recent] at this ⊢; omega
        · simp [links, recent, u, Ne.symm u] at this ⊢; omega
      · simp only [held, last_batch]
        congr 2
        · funext j; by_cases u : j = kit
          · subst u; simp
          · simp [u]
        · funext j; by_cases u : j = kit
          · subst u; simp
          · simp [u]
        · simp [links]
    dsimp only [kit] at within place number
    generalize seen (reads key) sessions = turns at place number ⊢
    by_cases bits : request.bits.isSome
    all_goals simp only [turn, inTurn, reads, World.at, Service.world, Service.trimming, Service.underRule, Kits.Provider.whole, Compiler.Kits.together, Service.all, LinkingService.within, honestAt, Linking.argument, Kits.linking, Kits.argument,
      Argument.Keys.withCommitKeys, CommitAndProve.run_bind, run_ruled, bind, through_run_bind, run_underRule, Option.elim_some, Option.bind_some, if_pos within, run_pure, PMF.bind_bind, PMF.pure_bind, PMF.pure_map, CommitAndProve.OracleAlgorithm.run, bits, if_true, if_false,
      Bool.false_eq_true, PMF.bind_map]
    · refine congrArg₂ _ rfl (funext fun made => (PMF.pure_bind ..).trans ?_)
      simp only [place, Option.elim_some, Function.update_self, number, through_run_bind, PMF.bind_bind, Function.update_idem]
      refine congrArg _ (funext fun bitCheck => (PMF.pure_bind ..).trans ((PMF.pure_bind ..).trans ((PMF.pure_bind ..).trans (same _ _ ⟨rfl, by simp [reads, bits, proofOf_first], next _ _⟩))))
    · exact congrArg₂ _ rfl (funext fun made => (PMF.pure_bind ..).trans (same _ _ ⟨rfl, by simp [reads, bits], next _ _⟩))

variable {inner : K.Inner} {leak : VerifiableInference.Batch K.wholeFace.Mode → PMF (Option (List Bool × List ℕ) × Option (List ℕ))} {count : ℕ}
theorem ideal_links (quiet : ∀ kit, ∃ later, leak (linkTurn kit) = PMF.pure (none, later)) (log : QueryLog) : ∀ (l : List K.Kit) (state : inner.State) later,
    Coupled (inTurn (repeating (inner.world leak count)) (l.map linkTurn) ((state, later), log)) (Kits.linkTurns inner l state)
      fun a b => a.1.length = l.length ∧ b.1 = filesOf a.1 ∧ a.2.1.1 = b.2 ∧ a.2.1.2.length = later.length + l.length ∧ a.2.2 = log
  | [], state, later => fun γ f g same => (PMF.pure_bind ..).trans ((same _ (fun _ => [], state) ⟨rfl, rfl, rfl, rfl, rfl⟩).trans (PMF.pure_bind ..).symm)
  | kit :: l, state, later => fun γ f g same => by
    obtain ⟨more, e⟩ := quiet kit
    simp only [List.map_cons, inTurn, Kits.linkTurns, repeating, ServiceSimulator.world, e, bind, pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine congrArg _ (funext fun made => ideal_links quiet log l made.2.2 (later ++ [more]) _ _ _ fun a b k => same _ _ ⟨congrArg (· + 1) k.1, by rw [k.2.1]; rfl, k.2.2.1, ?_, k.2.2.2.2⟩)
    rw [k.2.2.2.1]; simp; omega
/-- What the simulator is told of a request. -/
def Told (leak : VerifiableInference.Batch K.wholeFace.Mode → PMF (Option (List Bool × List ℕ) × Option (List ℕ))) (named : K.Place × ℕ) (request : Request) : Prop :=
  ∃ later, leak (requestTurn named request) = PMF.pure (some ([true], [0]), later) ∧ ∀ bits ∈ request.bits, later = some [bits]
/-- One simulated request or link. -/
theorem ideal_turn (quiet : ∀ kit, ∃ later, leak (linkTurn kit) = PMF.pure (none, later)) (sessions : Sessions K Key) (x : Key × Option Request)
    (state : inner.State) (later) (log : QueryLog) (long : later.length = seen (reads key) sessions) (told : ∀ request ∈ x.2, Told leak (key x.1) request) :
    Coupled (turn (reads key) (repeating (inner.world leak count)) (seen (reads key) sessions) x ((state, later), log))
      ((Kits.simulator provider key inner count).linked.prove (last sessions, state, log, seen (reads key) sessions) x (x.2.map fun _ => ()))
      fun a b => a.1.1.length = ((reads key).batches x).length ∧ b.1 = (reads key).proof sessions x a.1.1 (((reads key).ask x).bind fun _ => a.1.2) ∧ let now := sessions ++ ([(x, b.1)] : Sessions K Key)
        a.2.1.2.length = seen (reads key) now ∧ b.2 = (last now, a.2.1.1, a.2.2, seen (reads key) now) := by
  intro γ f g same
  obtain ⟨name, _ | request⟩ := x
  · simp only [turn, reads, Linking.Simulator.linked, Kits.simulator, Option.elim_none, Option.bind_none, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def]
    refine ideal_links quiet log _ state later _ _ _ ?_
    rintro ⟨shown, ⟨_, kept⟩, _⟩ ⟨_, state⟩ ⟨a, rfl, rfl, b, rfl⟩
    have more π : seen (reads key) (sessions ++ [((name, none), π)]) = seen (reads key) sessions + (K.last + 1) := by rw [seen_more]; simp [reads]
    refine same _ _ ⟨by simpa [reads] using a, rfl, ?_, ?_⟩
    · rw [more, ← long]; simpa using b
    · exact Prod.ext (last_link ..).symm (Prod.ext rfl (Prod.ext rfl (more _).symm))
  · obtain ⟨reports, told, first⟩ := told request rfl
    replace first : request.bits.isSome → reports = some request.bits.toList := fun h => by
      obtain ⟨bits, e⟩ := Option.isSome_iff_exists.1 h
      rw [first bits e, e]; rfl
    have kept : ∀ one, (later ++ [one])[seen (reads key) sessions]? = some one := fun one => by simp [← long]
    have more π : seen (reads key) (sessions ++ [((name, some request), π)]) = seen (reads key) sessions + 1 := seen_more ..
    have ends (state π) : let now := sessions ++ ([((name, some request), .inr π)] : Sessions K Key); (later ++ [reports]).length = seen (reads key) now ∧
        (last sessions, (state : inner.State), log, seen (reads key) sessions + 1) = (last now, state, log, seen (reads key) now) := by simp [more, last_batch, long]
    generalize seen (reads key) sessions = turns at kept ends ⊢
    by_cases bits : request.bits.isSome
    all_goals simp only [turn, inTurn, reads, repeating, ServiceSimulator.world, PMF.pure_map, Linking.Simulator.linked, Kits.simulator, told, kept,
      bind, pure, Option.elim_some, Option.bind_some, Option.map_some, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def, bits, if_true, if_false, Bool.false_eq_true]
    · rw [← first bits]
      exact congrArg₂ _ rfl (funext fun made => congrArg _ (funext fun bitCheck => same _ _ ⟨rfl, by simp [reads, bits, Batch.corrupted]; rfl, ends _ _⟩))
    · exact congrArg₂ _ rfl (funext fun made => same _ _ ⟨rfl, by simp [reads, bits, Batch.corrupted]; rfl, ends _ _⟩)

variable (provider key) in
/-- What the argument publishes, from each kit's two files. -/
def posted (model safeguard : K.Kit → Commitment × Bytes) : (linked provider key).Keys × (linked provider key).Published :=
  let model kit := cut (headLength (K.modes kit).model) (model kit); let safeguard kit := cut (headLength (K.part kit)) (safeguard kit)
  (keys provider key, ((model · |>.1), (model · |>.2)), (safeguard · |>.1), (safeguard · |>.2))
variable (provider key) in
def opening (published : K.wholeFace.Published) : (linked provider key).Keys × (linked provider key).Published := let one kit := (published kit).2.headD CodeToy.Argument.noFiles
  posted provider key (fun kit => ((published kit).1, (one kit).weights)) fun kit => ((one kit).safeguardCommitment, (one kit).safeguardWeights)
variable (V : (linked provider key).Watcher) (Z : (linked provider key).Environment)
/-- The argument's view, from the service's. -/
def rebuilt (u : ServiceView K.wholeFace) : (linked provider key).View × ℕ := let start := opening provider key u.published
  replay (reads key) Z (V start) ⟨start, [], [], []⟩ u.batches u.parts u.queryLog u.randomSamples
def scheduler (u : ServiceView K.wholeFace) : Option (VerifiableInference.Batch K.wholeFace.Mode) := nextTurn (reads key) Z (rebuilt V Z u)
def watching (_ : Commitment) (published : K.wholeFace.Published) : Adversary K.wholeFace := let start := opening provider key published
  adversary (reads key) Z (V start) ⟨start, [], [], []⟩

variable {R : Relation Key K.Model K.Safeguards Request Unit} {most N turns : ℕ}
  (fair : CommitAndProve.Preprocessing.Fair R.withLinks (linked provider key) (CommitAndProve.Preprocessing.renewing most N turns) model safeguards Z) (few : turns * (K.last + 1) ≤ count)
include fair few
theorem fewer (v x) (chosen : Z v = some x) : seen (reads key) v.sessions + ((reads key).batches x).length ≤ count := by
  have lt : v.sessions.length + 1 ≤ turns := by simpa using Nat.succ_le_of_lt (fair v x chosen).2.2.1
  exact ((add_le_add (seen_le _) (short x)).trans_eq (Nat.succ_mul ..).symm).trans ((Nat.mul_le_mul_right _ lt).trans few)

theorem real_eq (starts : Kits.Starts provider budget draw outset) (within : ∀ kit, most ≤ (budget kit).links ∧ N ≤ (budget kit).batches) (hash : Hash) :
    (CommitAndProve.Preprocessing.realExp (linked provider key) model safeguards V Z).run hash =
    (((firstOnly provider budget draw outset model safeguards).world.experiment (scheduler V Z) (watching V Z) count).run hash).map fun u => some (rebuilt V Z u).1 := by
  have loop := fun coins commitment published w (fresh : Counts (key := key) [] w) => loop_eq (A := linked provider key) (reads key) Z ((firstOnly provider budget draw outset model safeguards).world.at hash) (honestAt (keys provider key) hash) (fun _ => ())
    (fun now w s => Counts (key := key) now w ∧ s = held coins now w.1) (fewer Z fair few)
    (fun m => PMF.bind_pure _) (fun now w s q rel γ f g same => (PMF.pure_bind ..).trans ((same (hash q, w) (hash q, s) ⟨rfl, rel⟩).trans (PMF.pure_bind ..).symm))
    (by
      rintro v w _ ⟨name, request⟩ chosen ⟨counts, rfl⟩
      refine real_turn hash coins v.sessions _ w counts fun kit => ?_
      have := (fair v _ chosen).2.2.2
      cases request
      exacts [this.trans_le (within kit).1, this.trans_le (within kit).2])
    (rebuilt V Z) (V (opening provider key published)) ⟨opening provider key published, [], [], []⟩ { commitment, published } count w _
    (Nat.zero_add _) ⟨fresh, rfl⟩ fun _ _ _ _ => rfl
  rw [World.experiment_at]
  obtain ⟨coins, -⟩ := (provider.sample.run hash).support_nonempty
  have fresh (state : ∀ kit, (provider.service model safeguards kit).State) : Counts (key := key) [] (fun kit => ([], state kit), []) := ⟨rfl, fun _ => ⟨rfl, rfl, le_rfl⟩⟩
  let go : (K.Kit → Commitment × Bytes) × (K.Kit → Commitment × Bytes) × Whole provider model safeguards × List K.Kit → PMF (Option (linked provider key).View) := fun (one, other, w) =>
    let start := posted provider key one other
    (idealLoop (linked provider key) (honestAt (keys provider key) hash) (fun _ => ()) Z (V start) ⟨start, [], [], []⟩ (held coins [] w.1)).map some
  have both := congrArg (PMF.bind · go) (starts model safeguards (endRule.on hash))
  refine Eq.trans ?_ (((PMF.bind_map ..).symm.trans (both.symm.trans (PMF.bind_map ..))).trans ?_)
  · have made (f : K.Kit → DeterministicOracleAlgorithm (Commitment × Bytes)) : (each fun kit => (f kit).asExperimentStep).run (endRule.on hash) = PMF.pure fun kit => (f kit).evaluate (endRule.on hash) :=
      (Star.each_map (h := hash) (fun _ => id) fun _ => (Ride.run_step ..).trans (PMF.map_id _).symm).trans ((PMF.map_id _).trans (each_done _))
    simp only [CommitAndProve.Preprocessing.realExp, Argument.withKeys, Linking.argument, Kits.linking, Kits.argument, bind, CommitAndProve.run_bind, CommitAndProve.OracleAlgorithm.run, PMF.pure_bind,
      run_ruled, through_run_bind, made, run_pure, PMF.bind_bind, Hides.realLoop_run, Option.map_some]
    refine congrArg _ (funext fun drawn => ?_)
    let one kit := (provider.releaseModel model drawn kit).evaluate (endRule.on hash)
    let other kit := (provider.releaseSafeguard model safeguards drawn kit).evaluate (endRule.on hash)
    let published : K.wholeFace.Published := fun kit => ((one kit).1, [{ CodeToy.Argument.noFiles with weights := (one kit).2, safeguardCommitment := (other kit).1, safeguardWeights := (other kit).2 }])
    exact congrArg (PMF.map some) ((loop drawn default published _ (fresh (provider.begin model safeguards drawn))).symm.trans (loop coins default published _ (fresh _)))
  · simp only [World.experiment, World.at, Service.world, Service.trimming, Service.underRule, run_underRule, bind, PMF.map_bind]
    refine ProofService.bind_congr_support _ fun started m => ?_
    obtain ⟨drawn, -, e⟩ := (PMF.mem_support_map_iff ..).1 (starts model safeguards (endRule.on hash) ▸ (PMF.mem_support_map_iff ..).2 ⟨started, m, rfl⟩ :)
    have e : _ = started.2.2 := congrArg (·.2.2) e
    exact (congrArg (PMF.map some) (loop coins started.1 started.2.1 started.2.2 (e ▸ fresh _)).symm).trans (PMF.map_comp ..)

theorem ideal_eq (quiet : ∀ kit, ∃ later, leak (linkTurn kit) = PMF.pure (none, later)) (told : ∀ name request, R.holds name model safeguards request → R.takes name request → Told leak (key name) request) :
    CommitAndProve.Preprocessing.idealExp R.withLinks (linked provider key) (Kits.simulator provider key inner count).linked model safeguards V Z =
      ((repeating (inner.world leak count)).experiment (scheduler V Z) (watching V Z) count).map fun u => some (rebuilt V Z u).1 := by
  have loop := fun commitment published state => loop_eq (A := linked provider key) (reads key) Z (repeating (inner.world leak count))
    (Kits.simulator provider key inner count).linked (fun x => R.withLinks.shown x.1 model safeguards x.2)
    (fun now w s => w.1.2.length = seen (reads key) now ∧ s = (last now, w.1.1, w.2, seen (reads key) now)) (fewer Z fair few)
    (fun m => rfl) (by
      rintro now ⟨⟨w, later⟩, log⟩ _ q ⟨long, rfl⟩ γ f g same
      simp only [repeating, ServiceSimulator.world, Linking.Simulator.linked, Kits.simulator, PMF.bind_map]
      exact congrArg _ (funext fun out => same _ _ ⟨rfl, long, rfl⟩))
    (by
      rintro v ⟨⟨w, later⟩, log⟩ _ x chosen ⟨long, rfl⟩
      exact ideal_turn quiet v.sessions x w later log long fun request mem => told x.1 request ((fair v x chosen).1 request mem) ((fair v x chosen).2.1 request mem))
    (rebuilt V Z) (V (opening provider key published)) ⟨opening provider key published, [], [], []⟩ { commitment, published } count ((state, []), []) _
    (Nat.zero_add _) ⟨rfl, rfl⟩ fun _ _ _ _ => rfl
  refine (PMF.bind_map ..).trans ((PMF.bind_map ..).trans (Eq.trans ?_ ((PMF.map_bind ..).trans ((PMF.bind_map ..).trans (PMF.bind_map ..))).symm))
  refine congrArg _ (funext fun started => ?_)
  exact (congrArg (PMF.map some) (loop started.1 started.2.1 started.2.2).symm).trans (PMF.map_comp ..)

omit fair few in
/-- The simulator never gives two answers to one query. -/
theorem consistent : CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked provider key) (Kits.simulator provider key inner count).linked model safeguards V Z) {out | ∃ v ∈ out, ¬v.trace.Consistent} = 0 := by
  refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m ⟨final, same, bad⟩ => bad ?_)
  obtain ⟨_, made, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨_, first, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
  obtain ⟨started, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  obtain ⟨_, loop, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl := Option.some.inj same
  refine (Hides.idealLoop_keeps (Kits.simulator provider key inner count).linked _ Z (fun log s => s.2.2.1 = log ∧ log.Consistent) ?_ ?_ _ _ _ ⟨rfl, fun _ _ _ h => (List.not_mem_nil h).elim⟩ _ loop).elim fun _ k => k.2
  · rintro _ ⟨link, state, log, counts⟩ q ⟨rfl, k⟩ out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
    exact ⟨rfl, ProofService.consistent_append k q one.1⟩
  · rintro _ ⟨link, state, log, number⟩ ⟨name, request⟩ t ⟨rfl, k⟩ out made
    refine ⟨?_, k⟩
    have renew : ∀ out ∈ (((Kits.simulator provider key inner count).renew (state, log, number)).map fun out =>
        ((.inl out.1, some out.1, out.2) : (linked provider key).Proof × (Kits.simulator provider key inner count).linked.State)).support, out.2.2.2.1 = log := fun out made => by
      obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
      obtain ⟨one, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 inward
      rfl
    rcases request with _ | request
    · exact renew out made
    rcases t with _ | t
    · exact renew out made
    obtain ⟨_, inward, rfl⟩ := (PMF.mem_support_map_iff ..).1 made
    obtain ⟨one, -, rest⟩ := (PMF.mem_support_bind_iff ..).1 inward
    by_cases bits : request.bits.isSome <;> simp only [bits, if_true, if_false, Bool.false_eq_true] at rest <;> obtain ⟨two, -, ends⟩ := (PMF.mem_support_bind_iff ..).1 rest <;>
      rw [(PMF.mem_support_pure_iff ..).1 ends]

/-- The distance, against a watcher within the limits of the service. -/
theorem near (starts : Kits.Starts provider budget draw outset) (within : ∀ kit, most ≤ (budget kit).links ∧ N ≤ (budget kit).batches) {admits : ∀ kit, Option (K.Mode kit) → List ClientRequest → Prop}
    (quiet : ∀ kit, admits kit none [] ∧ ∃ later, leak (linkTurn kit) = PMF.pure (none, later))
    (told : ∀ name request, R.holds name model safeguards request → R.takes name request → admits (key name).1.1 (some (key name).1.2) [alone (key name).2 request] ∧ Told leak (key name) request)
    {asks parts t : ℕ} {error} (small : count ≤ parts) (le : t ≤ asks) (bound : ∀ start, (V start).QueryBound t)
    (hides : ZeroKnowledgeBy inner (firstOnly provider budget draw outset model safeguards) leak (Limits.all admits count asks parts) error) :
    CommitAndProve.SD (fun T => CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked provider key) model safeguards V Z) fun _ => T)
      (fun T => CommitAndProve.prob (CommitAndProve.Preprocessing.idealExp R.withLinks (linked provider key) (Kits.simulator provider key inner count).linked model safeguards V Z) T) ≤ error := by
  obtain ⟨near, once⟩ := hides ⟨scheduler V Z, watching V Z, count, fun u batch mem => by
      obtain ⟨⟨name, request⟩, chosen, found⟩ := Option.bind_eq_some_iff.1 (show (Z (rebuilt V Z u).1).bind (fun x => ((reads key).batches x)[(rebuilt V Z u).2]?) = some batch from mem)
      replace found := List.mem_of_getElem? found
      rcases request with _ | request
      · obtain ⟨kit, -, rfl⟩ := List.mem_map.1 found
        exact (quiet kit).1
      · obtain rfl := List.mem_singleton.1 found
        exact (told name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1,
    fun _ _ => bounded _ Z (fewer Z fair few) _ ⟨_, [], [], []⟩ t _ _ (bound _) le small, le_rfl⟩
  refine iSup_le fun T => le_trans (le_of_eq ?_) ((le_iSup _ ((fun u => some (rebuilt V Z u).1) ⁻¹' T)).trans near)
  have real : CommitAndProve.Pr (CommitAndProve.Preprocessing.realExp (linked provider key) model safeguards V Z) (fun _ => T) =
      Prob ((firstOnly provider budget draw outset model safeguards).world.experiment (scheduler V Z) (watching V Z) count) ((fun u => some (rebuilt V Z u).1) ⁻¹' T) :=
    MeasureTheory.lintegral_congr fun hash => (congrArg (CommitAndProve.prob · T) (real_eq V Z fair few starts within hash)).trans (PMF.toOuterMeasure_map_apply ..)
  dsimp only at once ⊢
  rw [real, ideal_eq V Z fair few (fun kit => (quiet kit).2) fun name request a b => (told name request a b).2, Hides.repeating_experiment _ _ _ _ once, CommitAndProve.prob, PMF.toOuterMeasure_map_apply]
  rfl
end Proof.Turns
open Proof.Turns in
/-- **Zero knowledge with links, for kits.** Watcher and environment are a run of the whole service that opens the first slot alone, and both views are one function of the service's. -/
theorem Kits.zeroKnowledge {K : Kits} {provider : K.Provider} {Key : Type} {key : Key → K.Place × ℕ} {Drawn : Type} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn} {outset}
    (starts : Kits.Starts provider budget draw outset) {R : Relation Key K.Model K.Safeguards Request Unit} {links N turns count most parts : ℕ} (within : ∀ kit, links ≤ (budget kit).links ∧ N ≤ (budget kit).batches)
    (few : turns * (K.last + 1) ≤ count ∧ count ≤ parts) {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {tells : K.Model → K.Safeguards → ∀ kit, VerifiableInference.Batch (K.Mode kit) → PMF ((List Bool × List ℕ) × List ℕ)} {inner : K.Inner} {error}
    (told : ∀ model safeguards name request, R.holds name model safeguards request → R.takes name request → admits model safeguards (key name).1.1 (key name).1.2 [alone (key name).2 request] ∧ ∃ reports,
      tells model safeguards _ ⟨(key name).1.2, [(alone (key name).2 request, true)]⟩ = PMF.pure (([true], [0]), reports) ∧ ∀ bits ∈ request.bits, reports.take 1 = [bits])
    (hides : ∀ model safeguards, ZeroKnowledgeBy inner (((provider.whole budget draw outset model safeguards).underRule endRule).trimming (firstSlots 1))
      (trimmedLeak (Option.map (·.take 1)) (leakOfAll fun kit => leakWithLinks (tells model safeguards kit))) (Limits.all (fun kit move requests => move.elim (requests = []) (admits model safeguards kit · requests)) count most parts) error) :
    CommitAndProve.Preprocessing.ZeroKnowledge R.withLinks (Kits.linking provider key).argument (CommitAndProve.Preprocessing.renewing links N turns) (Kits.simulator provider key inner count).linked
      fun queries => if queries ≤ most then error else 1 := by
  intro model safeguards t V Z fair bound
  refine ⟨?_, consistent V Z⟩
  by_cases le : t ≤ most
  · refine (near V Z fair few.1 starts within (fun _ => ⟨rfl, _, PMF.pure_map ..⟩) (fun name request a b => ?_) few.2 le bound (hides model safeguards)).trans (if_pos le).ge
    obtain ⟨fits, reports, e, first⟩ := told model safeguards name request a b
    refine ⟨fits, some (reports.take 1), ?_, fun bits m => congrArg some (first bits m)⟩
    exact (congrArg (PMF.map _) ((congrArg (PMF.map _) e).trans (PMF.pure_map ..))).trans (PMF.pure_map ..)
  · exact le_trans (iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))) (if_neg le).ge
end KL.Keyed
