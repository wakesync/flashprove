-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysAhead.lean: links that are made at the start; worlds that mirror each other until a bad question; the questions before a link; names by a list. Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Apache-2.0) for a part. -/
import KL.KeysLinked
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Prob Ride Counted Star Kits Function HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
variable {I J : Interface} {Y F : Type} {h : Hash}
/-- The adversary's questions until the run has ended. -/
def asked (W : World RA J) (ended : W.State → Prop) (sched : ServiceView J → Option (Batch J.Mode)) : Adversary J → ℕ → ServiceView J → W.State → RA (List BitString)
  | .stop, _, _, _ | .nextBatch _, 0, _, _ => .done []
  | .query y next, n, v, σ => if ended σ then .done [] else (W.query σ y).bind fun u => (asked W ended sched (next u.1) n { v with queryLog := v.queryLog ++ [(y, u.1)] } u.2).bind fun l => .done (y :: l)
  | .sample b next, n, v, σ => if ended σ then .done [] else (W.draw b).bind fun d => asked W ended sched (next d) n { v with randomSamples := v.randomSamples ++ [d.val] } σ
  | .nextBatch next, n + 1, v, σ => if ended σ then .done [] else (sched v).elim (.done []) fun b => (W.batch σ b).bind fun u => asked W ended sched (next u.1) n { v with batches := v.batches ++ [u.1] } u.2
  | .askPart t a next, n, v, σ => if ended σ then .done [] else (W.part σ t a).bind fun u => asked W ended sched (next u.1) n { v with parts := v.parts ++ [(t, a, u.1)] } u.2
theorem asked_ended {W : World RA J} {ended sched σ} (o : ended σ) : ∀ D n v, asked W ended sched D n v σ = .done []
  | .stop, _, _ | .nextBatch _, 0, _ => rfl
  | .query .., _, _ | .sample .., _, _ | .nextBatch _, _ + 1, _ | .askPart .., _, _ => by rw [asked, if_pos o]
theorem always_then {α β : Type} {P : β → Prop} {f : α → RA β} (k : ∀ a, (f a).Always P) : ∀ x : RA α, (x.bind f).Always P
  | .done a => k a
  | .query _ n => fun d => always_then k (n d)
  | .sample _ n => fun d => always_then k (n d)
theorem always_map {α β : Type} {P : α → Prop} {Q : β → Prop} {f : α → β} (k : ∀ a, P a → Q (f a)) : ∀ x : RA α, x.Always P → (x.bind fun a => .done (f a)).Always Q
  | .done a, u => k a u
  | .query _ n, u => fun d => always_map k (n d) (u d)
  | .sample _ n, u => fun d => always_map k (n d) (u d)
theorem asked_short {W : World RA J} {ended sched} : ∀ (D : Adversary J) n v σ q p s, D.Bounded q p s → (asked W ended sched D n v σ).Always (·.length ≤ q)
  | .stop, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _ => Nat.zero_le _
  | .query _ next, _, _, _, _, _, _, b => by
    rw [asked]; split; · exact Nat.zero_le _
    exact always_then (fun _ => always_map (fun l u => by have := b.1; rw [List.length_cons]; omega) _ (asked_short (next _) _ _ _ _ _ _ (b.2 _))) _
  | .sample _ next, _, _, _, _, _, _, b => by rw [asked]; split; exacts [Nat.zero_le _, always_then (fun _ => asked_short (next _) _ _ _ _ _ _ (b _)) _]
  | .askPart _ _ next, _, _, _, _, _, _, b => by rw [asked]; split; exacts [Nat.zero_le _, always_then (fun _ => asked_short (next _) _ _ _ _ _ _ (b.2.2 _)) _]
  | .nextBatch next, _ + 1, v, _, _, _, _, b => by
    rw [asked]; split; · exact Nat.zero_le _
    cases sched v; exacts [Nat.zero_le _, always_then (fun _ => asked_short (next _) _ _ _ _ _ _ (b _)) _]
theorem asked_asks {c : Star.Layer J} {a ended sched turn} {ok : Batch J.Mode → Prop} (fits : ∀ v, ∀ b ∈ sched v, ok b) (batch : ∀ σ b, ok b → (c.batch σ b).QueryBound turn) (part : ∀ σ t x, (c.part σ t x).QueryBound 0) :
    ∀ (D : Adversary J) n v σ q p s, D.Bounded q p s → (asked (c.world a) ended sched D n v σ).QueryBound (q + n * turn)
  | .stop, _, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _, _ => trivial
  | .query y next, _, _, σ, _, _, _, b => by
    rw [asked]; split; · trivial
    exact qb_mono _ (ManyProofsKit.qb_bind (m := 1) (by show (Star.ask _ _ _).QueryBound 1; cases c.laid σ y; exacts [fun _ => trivial, trivial])
      fun _ => qb_done (asked_asks fits batch part (next _) _ _ _ _ _ _ (b.2 _)) _) (by have := b.1; omega)
  | .sample _ next, _, _, _, _, _, _, b => by
    rw [asked]; split; · trivial
    exact qb_mono _ (ManyProofsKit.qb_bind (m := 0) (fun _ => trivial) fun _ => asked_asks fits batch part (next _) _ _ _ _ _ _ (b _)) (by omega)
  | .askPart _ _ next, _, _, _, _, _, _, b => by
    rw [asked]; split; · trivial
    exact qb_mono _ (ManyProofsKit.qb_bind (part ..) fun _ => asked_asks fits batch part (next _) _ _ _ _ _ _ (b.2.2 _)) (by omega)
  | .nextBatch next, n + 1, v, _, _, _, _, b => by
    rw [asked]; split; · trivial
    cases e : sched v; · trivial
    exact qb_mono _ (ManyProofsKit.qb_bind (batch _ _ (fits v _ e)) fun _ => asked_asks fits batch part (next _) _ _ _ _ _ _ (b _)) (by rw [Nat.succ_mul]; omega)
theorem expect_sum {α ι : Type} (p : PMF α) (G : ι → α → ℝ≥0∞) (S : Finset ι) : expect p (fun a => ∑ i ∈ S, G i a) = ∑ i ∈ S, expect p (G i) := by
  induction S using Finset.induction_on with
  | empty => simp [expect_const]
  | insert _ _ n ih => simp only [Finset.sum_insert n, expect_add, ih]
theorem flag_le {W : World RA J} {ι : Type} (S : Finset ι) (ended : ι → W.State → Prop) (Z : ι → BitString → Prop) {bad sched} (hit : ∀ σ y, bad σ y → ∃ i ∈ S, ¬ended i σ ∧ Z i y)
    (keeps : ∀ i σ, ended i σ → (∀ y, ∀ u ∈ ((W.query σ y).run h).support, ended i u.2) ∧ (∀ b, ∀ u ∈ ((W.batch σ b).run h).support, ended i u.2) ∧ ∀ t a, ∀ u ∈ ((W.part σ t a).run h).support, ended i u.2) (D : Adversary J) :
    ∀ n v σ, eventProbability ((flag W bad sched D n v σ).run h) {true} ≤ ∑ i ∈ S, eventProbability ((asked W (ended i) sched D n v σ).run h) {l | ∃ y ∈ l, Z i y} := by
  have step {U : Type} (a : RA U) {σ} {f : U → RA Bool} {g g' : ι → U → RA (List BitString)} (ih : ∀ u, eventProbability ((f u).run h) {true} ≤ ∑ i ∈ S, eventProbability ((g i u).run h) {l | ∃ y ∈ l, Z i y})
      (stays : ∀ i, ended i σ → ∀ u ∈ (a.run h).support, g i u = .done []) (more : ∀ i u, eventProbability ((g i u).run h) {l | ∃ y ∈ l, Z i y} ≤ eventProbability ((g' i u).run h) {l | ∃ y ∈ l, Z i y}) :
      eventProbability ((a.bind f).run h) {true} ≤ ∑ i ∈ S, eventProbability ((if ended i σ then .done [] else a.bind (g' i) : RA _).run h) {l | ∃ y ∈ l, Z i y} := by
    rw [Ride.run_bind, event_bind]
    refine (expect_mono _ ih).trans ((expect_sum ..).trans_le (Finset.sum_le_sum fun i _ => ?_))
    split
    · exact ((expect_mono_support _ fun u m => by rw [stays i ‹_› u m]; exact event_none fun l m => by rw [(PMF.mem_support_pure_iff ..).1 m]; simp).trans (expect_const _ 0).le).trans zero_le
    · rw [Ride.run_bind, event_bind]; exact expect_mono _ (more i)
  have no : eventProbability ((.done false : RA Bool).run h) {true} ≤ 0 := event_none fun l m => by rw [(PMF.mem_support_pure_iff ..).1 m]; simp
  induction D with
  | «stop» => exact fun _ _ _ => no.trans zero_le
  | sample _ _ ih => exact fun _ _ _ => step _ (fun _ => ih ..) (fun _ o _ _ => asked_ended o ..) fun _ _ => le_rfl
  | askPart _ _ _ ih => exact fun _ _ _ => step _ (fun _ => ih ..) (fun i o u m => asked_ended ((keeps i _ o).2.2 _ _ u m) ..) fun _ _ => le_rfl
  | nextBatch _ ih =>
    rintro (_ | n) v σ; · exact no.trans zero_le
    simp only [flag, asked]; cases sched v; · exact no.trans zero_le
    exact step _ (fun _ => ih ..) (fun i o u m => asked_ended ((keeps i _ o).2.1 _ u m) ..) fun _ _ => le_rfl
  | query y _ ih =>
    intro n v σ
    rw [flag]; split
    · obtain ⟨i, m, o, z⟩ := hit σ y ‹_›
      refine (event_le_one ..).trans (le_trans ?_ (Finset.single_le_sum (f := fun i => eventProbability ((asked W (ended i) sched (.query y _) n v σ).run h) {l | ∃ y ∈ l, Z i y}) (fun _ _ => zero_le) m))
      rw [asked, if_neg o]
      refine ((PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun l m => ?_).ge
      obtain ⟨_, -, m⟩ := mem_bind m; obtain ⟨_, -, rfl⟩ := mem_map_run m; exact ⟨y, .head _, z⟩
    · exact step _ (fun _ => ih ..) (fun i o u m => asked_ended ((keeps i _ o).1 _ u m) ..) fun _ _ => by
        rw [Ride.run_map, event_map']; exact Iop.Proof.event_mono fun _ _ ⟨x, m, z⟩ => ⟨x, .tail _ m, z⟩

/-! ## Turns -/
section
variable (c : Star.Layer I) (budget : LinkBudget) (put : Y → c.State → c.State) (shown : Y → F)
theorem turn_cases (t : List Served) (s : c.State) (b : Batch (Option I.Mode)) :
    (∃ τ ≠ Served.link, ∃ ν : RA (Shown (I.withLinks F) × c.State), (∀ q, (∀ m ∈ b.mode, (c.batch s ⟨m, b.members⟩).QueryBound q) → ν.QueryBound q) ∧
      (∀ link y, (renewing c put shown budget link).batch (t, y, s) b = ν.bind fun u => .done (u.1, t ++ [τ], y, u.2)) ∧ ∀ y, (early c put shown budget).batch (t, y, s) b = ν.bind fun u => .done (u.1, t ++ [τ], y, u.2)) ∨
    (t.count .link < budget.links ∧ (∀ link y, (renewing c put shown budget link).batch (t, y, s) b =
      (link y (t.count .link + 1)).bind fun z => .done ((b.mode, some (.inr (shown z)), b.corrupted.map (·, none)), t ++ [.link], y, put z s)) ∧
      ∀ y, (early c put shown budget).batch (t, y, s) b = let z := y.1 (t.count .link + 1); .done ((b.mode, some (.inr (shown z)), b.corrupted.map (·, none)), t ++ [.link], y, put z s)) := by
  by_cases a : budget.Allows t b.mode; swap
  · exact .inl ⟨.refused, nofun, .done ((b.mode, none, b.corrupted.map (·, none)), s), fun _ _ => trivial, fun _ _ => if_neg a, fun _ => if_neg a⟩
  obtain ⟨_ | m, members⟩ := b
  · exact .inr ⟨a, fun _ _ => if_pos a, fun _ => if_pos a⟩
  exact .inl ⟨.batch, nofun, (c.batch s ⟨m, members⟩).bind fun u => .done ((some m, some (.inl u.1.2.1), u.1.2.2.map (Prod.map id some)), u.2), fun _ k => qb_done (k m rfl) _,
    fun _ _ => (if_pos a).trans (by rw [Ride.assoc]; rfl), fun _ => (if_pos a).trans (by rw [Ride.assoc]; rfl)⟩
theorem part_cases (t : List Served) (s : c.State) (i x) : ∃ ν : RA (Option I.Part × c.State), ((∀ j, (c.part s j x).QueryBound 0) → ν.QueryBound 0) ∧
    (∀ link y, (renewing c put shown budget link).part (t, y, s) i x = ν.bind fun u => .done (u.1, t, y, u.2)) ∧ ∀ y, (early c put shown budget).part (t, y, s) i x = ν.bind fun u => .done (u.1, t, y, u.2) :=
  ⟨(batchAt t i).elim (.done (none, s)) (c.part s · x), fun k => by cases batchAt t i; exacts [trivial, k _], fun _ _ => by simp only [renewing]; cases batchAt t i <;> rfl, fun _ => by simp only [renewing]; cases batchAt t i <;> rfl⟩
theorem bound {α β γ : Type} {x : RA β} {ν : RA α} {f : α → RA β} (e : x = ν.bind f) (g : β → RA γ) : x.bind g = ν.bind fun u => (f u).bind g := e ▸ Ride.assoc ..
theorem ask_eq {σ : Type} (found y) (s : σ) : Star.ask found y s = (Star.ask found y ()).bind fun d => .done (d.1, s) := by cases found <;> rfl
theorem count_other {t : List Served} {τ} (n : τ ≠ Served.link) : (t ++ [τ]).count .link = t.count .link := by simp [n]
theorem early_above {a a' sched} (D : Adversary (I.withLinks F)) : ∀ n v t f j f' j' s, (∀ i > t.count .link, f i = f' i) →
    ((early c put shown budget).world a).steps sched D n v (t, (f, j), s) = ((early c put shown budget).world a').steps sched D n v (t, (f', j'), s) := by
  induction D with
  | «stop» => exact fun _ _ _ _ _ _ _ _ _ => rfl
  | sample _ _ ih => exact fun _ _ _ _ _ _ _ _ e => congrArg (RandomizedOracleAlgorithm.sample _) (funext fun _ => ih _ _ _ _ _ _ _ _ _ e)
  | query y _ ih =>
    intro _ _ _ _ _ _ _ s e
    show (Star.ask (c.laid s y) y _).bind _ = (Star.ask (c.laid s y) y _).bind _
    cases c.laid s y; exacts [congrArg (RandomizedOracleAlgorithm.query _) (funext fun _ => ih _ _ _ _ _ _ _ _ _ e), ih _ _ _ _ _ _ _ _ _ e]
  | askPart i x _ ih =>
    intro _ _ t _ _ _ _ s e
    obtain ⟨ν, -, k', k⟩ := part_cases c budget put shown t s i x
    exact (bound (k _) _).trans (Eq.symm ((bound (k _) _).trans (congrArg _ (funext fun _ => (ih _ _ _ _ _ _ _ _ _ e).symm))))
  | nextBatch _ ih =>
    rintro (_ | n) v t f _ f' _ s e; · rfl
    simp only [World.steps]; cases sched v; · rfl
    rename_i b
    obtain ⟨τ, ne, ν, -, k', k⟩ | ⟨-, -, k⟩ := turn_cases c budget put shown t s b
    · exact (bound (k _) _).trans (Eq.symm ((bound (k _) _).trans (congrArg _ (funext fun _ => (ih _ _ _ _ _ _ _ _ _ (by rwa [count_other ne])).symm))))
    refine (congrArg (RandomizedOracleAlgorithm.bind · _) (k _)).trans (Eq.symm ((congrArg (RandomizedOracleAlgorithm.bind · _) (k _)).trans ?_))
    simp only [RandomizedOracleAlgorithm.bind, e _ (Nat.lt_succ_self _)]
    exact (ih _ _ _ _ _ _ _ _ _ fun i lt => e i (lt_of_le_of_lt (by simp) lt)).symm
variable (link : Y → ℕ → RA Y)
theorem ahead_steps {a a' sched} (y : Y) (D : Adversary (I.withLinks F)) : let all (g : Fin budget.links → Y) (i : ℕ) := if lt : i - 1 < budget.links ∧ i ≠ 0 then g ⟨i - 1, lt.1⟩ else y
    ∀ n v t s, (((renewing c put shown budget link).world a).steps sched D n v (t, y, s)).run h =
      ((each fun i : Fin budget.links => link y (i + 1)).run h).bind fun g => (((early c put shown budget).world a').steps sched D n v (t, (all g, 0), s)).run h := by
  intro all
  have swap {U V : Type} {G : PMF (Fin budget.links → Y)} {ν : RA U} {x : RA V} {f : U → RA V} {x' : _ → RA V} {f' : _ → U → RA V} (e : x = ν.bind f) (e' : ∀ g, x' g = ν.bind (f' g))
      (ih : ∀ u, (f u).run h = G.bind fun g => (f' g u).run h) : x.run h = G.bind fun g => (x' g).run h := by
    simp only [e, e', Ride.run_bind, ih]; exact PMF.bind_comm ..
  induction D with
  | «stop» => exact fun _ _ _ _ => (PMF.bind_const ..).symm
  | sample b _ ih => exact fun _ _ _ _ => swap (ν := .sample b .done) rfl (fun _ => rfl) fun _ => ih ..
  | query x _ ih => exact fun _ _ _ s => swap (ν := Star.ask (c.laid s x) x ()) (bound (ask_eq ..) _) (fun _ => bound (ask_eq ..) _) fun _ => ih ..
  | askPart i x _ ih =>
    intro _ _ t s
    obtain ⟨ν, -, k', k⟩ := part_cases c budget put shown t s i x
    exact swap (ν := ν) (bound (k' link y) _) (fun _ => bound (k _) _) fun _ => ih ..
  | nextBatch _ ih =>
    rintro (_ | n) v t s; · exact (PMF.bind_const ..).symm
    simp only [World.steps]; cases sched v; · exact (PMF.bind_const ..).symm
    rename_i b
    obtain ⟨τ, ne, ν, -, k', k⟩ | ⟨lt, k', k⟩ := turn_cases c budget put shown t s b
    · exact swap (ν := ν) (bound (k' link y) _) (fun _ => bound (k _) _) fun _ => ih ..
    rw [each_first (g := fun i : Fin budget.links => link y (i + 1)) ⟨_, lt⟩ fun _ _ => rfl, PMF.bind_bind]
    refine (congrArg _ (bound (k' link y) _)).trans ((Ride.run_bind ..).trans (congrArg _ (funext fun z => (ih ..).trans ?_)))
    rw [PMF.bind_map]
    refine congrArg _ (funext fun g => congrArg (RandomizedOracleAlgorithm.run h) (Eq.symm ((congrArg (RandomizedOracleAlgorithm.bind · _) (k _)).trans ?_)))
    have e : all (update g ⟨_, lt⟩ z) (t.count .link + 1) = z := (dif_pos ⟨lt, nofun⟩).trans (update_self ..)
    simp only [RandomizedOracleAlgorithm.bind, e]
    refine early_above c budget put shown _ _ _ _ _ _ _ _ _ fun i gt => dite_congr rfl (fun _ => update_of_ne (fun e => ?_) ..) fun _ => rfl
    have := congrArg Fin.val e; simp at gt this; omega
/-- **(1) Links may be made at the start.** -/
theorem ahead (first : RA Y) (begin : Y → Commitment × I.Published × c.State) (limits) : let W' := (early c put shown budget).world (earlyStart c put shown budget (aheadOf first link budget.links) begin)
    Below (renewed c put shown budget link first begin) W' limits 0 ∧ Below W' (renewed c put shown budget link first begin) limits 0 := by
  intro W'
  have e (run : Run _ limits) h : ((renewed c put shown budget link first begin).experiment run.scheduler run.adversary run.batchCount).run h = (W'.experiment run.scheduler run.adversary run.batchCount).run h := by
    refine (congrArg _ (Ride.assoc ..)).trans (Eq.symm ((congrArg _ ((Ride.assoc ..).trans (Ride.assoc ..))).trans ?_))
    rw [Ride.run_bind, Ride.run_bind]
    exact congrArg _ (funext fun y => ((congrArg _ (Ride.assoc ..)).trans (Ride.run_bind ..)).trans (Eq.symm ((ahead_steps c budget put shown link (a' := W'.start) y _ _ _ _ _).trans (congrArg _ (funext fun g => by
      simp only [RandomizedOracleAlgorithm.bind, ne_eq, not_true, and_false, dite_false]; rfl)))))
  exact ⟨fun run E => prob_le fun h => by rw [e]; exact le_self_add, fun run E => prob_le fun h => by rw [e]; exact le_self_add⟩
variable (begin : Y → Commitment × I.Published × c.State) {limits : Limits (Option I.Mode)} (run : Run (I.withLinks F) limits)
/-- **(3)** The adversary's questions until link n, with the links of f. -/
def upTo (f : ℕ → Y) (n : ℕ) : RA (List BitString) := let z := begin (f 0)
  asked ((early c put shown budget).world (earlyStart c put shown budget (.done f) begin)) (n ≤ ·.1.count .link) run.scheduler (run.adversary z.1 z.2.1) run.batchCount { commitment := z.1, published := z.2.1 } ([], (f, 0), z.2.2)
theorem if_same {α : Type} {p : Prop} {a b b' : α} (e : b = b') : @ite _ p (Classical.propDecidable p) a b = @ite _ p (Classical.propDecidable p) a b' := e ▸ rfl
theorem asked_below {a a' sched m f f'} (e : ∀ i < m, f i = f' i) (D : Adversary (I.withLinks F)) : ∀ n v t s,
    asked ((early c put shown budget).world a) (m ≤ ·.1.count .link) sched D n v (t, (f, 0), s) = asked ((early c put shown budget).world a') (m ≤ ·.1.count .link) sched D n v (t, (f', 0), s) := by
  induction D with
  | «stop» => exact fun _ _ _ _ => rfl
  | sample _ _ ih => exact fun _ _ _ _ => if_same (congrArg (RandomizedOracleAlgorithm.sample _) (funext fun _ => ih ..))
  | query y _ ih =>
    refine fun _ _ _ s => if_same ?_
    show (Star.ask (c.laid s y) y _).bind _ = (Star.ask (c.laid s y) y _).bind _
    cases c.laid s y; exacts [congrArg (RandomizedOracleAlgorithm.query _) (funext fun _ => congrArg (RandomizedOracleAlgorithm.bind · _) (ih ..)), congrArg (RandomizedOracleAlgorithm.bind · _) (ih ..)]
  | askPart i x _ ih =>
    refine fun _ _ t s => if_same ?_
    obtain ⟨ν, -, k', k⟩ := part_cases c budget put shown t s i x
    exact (bound (k _) _).trans (Eq.symm ((bound (k _) _).trans (congrArg _ (funext fun _ => (ih ..).symm))))
  | nextBatch _ ih =>
    rintro (_ | n) v t s; · rfl
    refine if_same ?_
    cases sched v; · rfl
    rename_i b
    obtain ⟨τ, ne, ν, -, k', k⟩ | ⟨-, -, k⟩ := turn_cases c budget put shown t s b
    · exact (bound (k _) _).trans (Eq.symm ((bound (k _) _).trans (congrArg _ (funext fun _ => (ih ..).symm))))
    refine (congrArg (RandomizedOracleAlgorithm.bind · _) (k _)).trans (Eq.symm ((congrArg (RandomizedOracleAlgorithm.bind · _) (k _)).trans ?_))
    simp only [RandomizedOracleAlgorithm.bind]
    by_cases lt : t.count .link + 1 < m
    · rw [e _ lt]; exact (ih ..).symm
    exact (asked_ended (by simpa using lt) ..).trans (asked_ended (by simpa using lt) ..).symm
theorem upTo_below {f f' n} (one : 1 ≤ n) (e : ∀ i < n, f i = f' i) : upTo c budget put shown begin run f n = upTo c budget put shown begin run f' n := by
  simp only [upTo, ← e 0 one]; exact asked_below c budget put shown e ..
theorem upTo_short (f n) : (upTo c budget put shown begin run f n).Always (·.length ≤ limits.queries) := asked_short _ _ _ _ _ _ _ (run.bounded ..)
theorem upTo_asks {turn} (batch : ∀ s m members, limits.admits (some m) (members.map (·.1)) → (c.batch s ⟨m, members⟩).QueryBound turn) (part : ∀ s i x, (c.part s i x).QueryBound 0) (f n) :
    (upTo c budget put shown begin run f n).QueryBound (limits.queries + limits.batches * turn) := by
  refine qb_mono _ (asked_asks (c := early c put shown budget) (turn := turn) run.fits (fun ⟨t, y, s⟩ b ok => ?_) (fun ⟨t, y, s⟩ i x => ?_) _ _ _ _ _ _ _ (run.bounded ..)) (Nat.add_le_add_left (Nat.mul_le_mul_right _ run.few) _)
  · obtain ⟨τ, -, ν, q, -, k⟩ | ⟨-, -, k⟩ := turn_cases c budget put shown t s b <;> rw [k]
    exacts [qb_done (q _ fun m e => batch s m _ (Option.mem_def.1 e ▸ ok)) _, trivial]
  · obtain ⟨ν, q, -, k⟩ := part_cases c budget put shown t s i x
    rw [k]; exact qb_done (q fun _ => part ..) _
theorem flagged_le (f) (Z : ℕ → BitString → Prop) (h) : let W := (early c put shown budget).world (earlyStart c put shown budget (.done f) begin)
    eventProbability ((flagged W (fun σ y => ∃ n, σ.1.count .link < n ∧ n ≤ budget.links ∧ Z n y) run).run h) {true} ≤
      ∑ n ∈ Finset.Icc 1 budget.links, eventProbability ((upTo c budget put shown begin run f n).run h) {l | ∃ y ∈ l, Z n y} := by
  refine flag_le (W := (early c put shown budget).world _) _ (fun n (σ : List Served × ((ℕ → Y) × ℕ) × c.State) => n ≤ σ.1.count .link) Z ?_ ?_ _ _ _ _
  · exact fun σ y ⟨n, a, b, z⟩ => ⟨n, Finset.mem_Icc.2 ⟨Nat.zero_lt_of_lt a, b⟩, a.not_ge, z⟩
  intro n σ o
  obtain ⟨t, y, s⟩ : List Served × ((ℕ → Y) × ℕ) × c.State := σ
  refine ⟨fun x u m => ?_, fun b u m => ?_, fun i x u m => ?_⟩
  · replace m : u ∈ ((Star.ask (c.laid s x) x _).run h).support := m
    rw [run_ask, PMF.mem_support_pure_iff] at m; subst m; exact o
  · replace m : u ∈ (((early c put shown budget).batch (t, y, s) b).run h).support := m
    obtain ⟨τ, -, ν, -, -, k⟩ | ⟨-, -, k⟩ := turn_cases c budget put shown t s b <;> rw [k] at m
    · obtain ⟨_, -, rfl⟩ := mem_map_run m; exact o.trans (by simp)
    · obtain rfl := Proof.mem_done m; exact o.trans (by simp)
  · replace m : u ∈ (((early c put shown budget).part (t, y, s) i x).run h).support := m
    obtain ⟨ν, -, -, k⟩ := part_cases c budget put shown t s i x
    rw [k] at m; obtain ⟨_, -, rfl⟩ := mem_map_run m; exact o
end

/-! ## Mirrored until a bad question -/
theorem picked_laws {X α : Type} {F} {ι : X → BitString → BitString} (k : ∀ v, Renames F (ι v)) (a : X → RA α) : ∀ (d : RA X) (T : Ans), (∀ h : Hash, (∀ y z, T y = some z → h y = z) → Avoids h (¬F ·) d) → (∀ y, F y → T y = none) →
    lrun (d.bind fun v => through (ι v) (a v)) T = lrun (d.bind a) T
  | .done v, T, _, n => (through_law (k v).one (a v) T).trans (congrArg _ (funext fun y => by
      by_cases f : F y; exacts [by rw [n _ ((k v).keeps y f), n y f], by rw [(k v).off y f]]))
  | .sample _ next, T, u, n => congrArg (PMF.bind _) (funext fun i => picked_laws k a (next i) T (fun h e => u h e i) n)
  | .query y next, T, u, n => by
    have off : ¬F y := (u (fun y => (T y).getD default) fun _ _ e => by rw [e]; rfl).1
    simp only [RandomizedOracleAlgorithm.bind, lrun, askL]
    cases t : T y; swap; · simp only [PMF.pure_bind]; exact picked_laws k a (next _) T (fun h e => e _ _ t ▸ (u h e).2) n
    simp only [PMF.bind_map]
    refine congrArg _ (funext fun d => picked_laws k a (next d) _ (fun h e => ?_) fun z f => by simp [show z ≠ y from fun e => off (e ▸ f), n z f])
    exact e y d (update_self ..) ▸ (u h fun x z m => e x z ((update_of_ne (by rintro rfl; cases t.symm.trans m) ..).trans m)).2
theorem picked_each {X α : Type} {F} {ι : X → BitString → BitString} (k : ∀ v, Renames F (ι v)) {d : RA X} (blind : ∀ h, Avoids h (¬F ·) d) (a : X → RA α) (E) :
    VerifiableInference.Prob (d.bind fun v => through (ι v) (a v)) E = VerifiableInference.Prob (d.bind a) E := by
  rw [prob_eq_lrun, prob_eq_lrun, picked_laws k a d _ (fun h _ => blind h) fun _ _ => rfl]
theorem until_bad {W W' : World RA J} {h h'} {ψ : W'.State → W.State} {Inv} {ok : Batch J.Mode → Prop} {bad} (draw : ∀ b, W'.draw b = .sample b .done ∧ W.draw b = .sample b .done)
    (query : ∀ s y, Inv s → ¬bad (ψ s) y → Mirrors ψ Inv ((W'.query s y).run h) ((W.query (ψ s) y).run h')) (batch : ∀ s b, ok b → Inv s → Mirrors ψ Inv ((W'.batch s b).run h) ((W.batch (ψ s) b).run h'))
    (part : ∀ s t x, Inv s → Mirrors ψ Inv ((W'.part s t x).run h) ((W.part (ψ s) t x).run h')) {sched} (fits : ∀ v, ∀ b ∈ sched v, ok b) (E) (D : Adversary J) : ∀ n v s, Inv s →
    let x := eventProbability ((W'.steps sched D n v s).run h) E; let y := eventProbability ((W.steps sched D n v (ψ s)).run h') E; let z := eventProbability ((flag W bad sched D n v (ψ s)).run h') {true}
    x ≤ y + z ∧ y ≤ x + z := by
  have step {A : Type} {a : RA (A × W'.State)} {b : RA (A × W.State)} (m : Mirrors ψ Inv (a.run h) (b.run h')) {f : _ → RA (ServiceView J)} {g : _ → RA (ServiceView J)} {k : _ → RA Bool}
      (ih : ∀ r : A × W'.State, Inv r.2 → let x := eventProbability ((f r).run h) E; let y := eventProbability ((g (r.1, ψ r.2)).run h') E; let z := eventProbability ((k (r.1, ψ r.2)).run h') {true}; x ≤ y + z ∧ y ≤ x + z) :
      let x := eventProbability ((a.bind f).run h) E; let y := eventProbability ((b.bind g).run h') E; let z := eventProbability ((b.bind k).run h') {true}; x ≤ y + z ∧ y ≤ x + z := by
    simp only [Ride.run_bind, event_bind, ← m.1, expect_map, ← expect_add]
    exact ⟨expect_mono_support _ fun r u => (ih r (m.2 r u)).1, expect_mono_support _ fun r u => (ih r (m.2 r u)).2⟩
  induction D with
  | «stop» => exact fun _ _ _ _ => ⟨le_self_add, le_self_add⟩
  | askPart _ _ _ ih => exact fun _ _ _ u => step (part _ _ _ u) fun _ u => ih _ _ _ _ u
  | sample b _ ih =>
    intro n v s u
    simp only [World.steps, flag, draw, bind, Ride.run_bind, event_bind, RandomizedOracleAlgorithm.run, ← expect_add]
    exact ⟨expect_mono _ fun d => (ih d _ _ _ u).1, expect_mono _ fun d => (ih d _ _ _ u).2⟩
  | nextBatch _ ih =>
    rintro (_ | n) v s u; · exact ⟨le_self_add, le_self_add⟩
    simp only [World.steps, flag]; cases e : sched v; · exact ⟨le_self_add, le_self_add⟩
    exact step (batch _ _ (fits v _ e) u) fun _ u => ih _ _ _ _ u
  | query y _ ih =>
    intro n v s u
    rw [flag]; split
    · have one : eventProbability ((.done true : RA Bool).run h') {true} = 1 := (PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun l m => (PMF.mem_support_pure_iff ..).1 m
      exact ⟨(event_le_one ..).trans (one.ge.trans le_add_self), (event_le_one ..).trans (one.ge.trans le_add_self)⟩
    · exact step (query _ _ u ‹_›) fun _ u => ih _ _ _ _ u
/-- **(2) As mirrored, but for a bad pick or a bad question.** -/
theorem mirrored_late {X : Type} {W : X → World RA J} {W' : World RA J} {F} {ι : X → BitString → BitString} (k : ∀ v, Renames F (ι v)) {d : RA X} (blind : ∀ h, Avoids h (¬F ·) d) (ψ : ∀ v, W'.State → (W v).State)
    (Inv : Hash → X → W'.State → Prop) (Bad : X → Prop) (bad : ∀ v, (W v).State → BitString → Prop) {limits : Limits J.Mode} (draw : ∀ b, W'.draw b = .sample b .done ∧ ∀ v, (W v).draw b = .sample b .done)
    (start : ∀ h, ∃ μ, W'.start.run h = (d.run h).bind μ ∧ ∀ v ∈ (d.run h).support, ¬Bad v → (μ v).map (fun s => (s.1, s.2.1, ψ v s.2.2)) = (W v).start.run (fun y => h (ι v y)) ∧ ∀ s ∈ (μ v).support, Inv h v s.2.2)
    (steps : ∀ h v s, Inv h v s → let h' y := h (ι v y); (∀ y, ¬bad v (ψ v s) y → Mirrors (ψ v) (Inv h v) ((W'.query s y).run h) (((W v).query (ψ v s) y).run h')) ∧
      (∀ b, limits.admits b.mode (b.members.map (·.1)) → Mirrors (ψ v) (Inv h v) ((W'.batch s b).run h) (((W v).batch (ψ v s) b).run h')) ∧ ∀ t x, Mirrors (ψ v) (Inv h v) ((W'.part s t x).run h) (((W v).part (ψ v s) t x).run h'))
    (run : Run J limits) (E) : let x := VerifiableInference.Prob (W'.experiment run.scheduler run.adversary run.batchCount) E; let y := VerifiableInference.Prob (d.bind fun v => (W v).experiment run.scheduler run.adversary run.batchCount) E
    let z := VerifiableInference.Prob (d.bind fun v => if Bad v then .done true else flagged (W v) (bad v) run) {true}; x ≤ y + z ∧ y ≤ x + z := by
  intro x y z
  have each h : let x := eventProbability ((W'.experiment run.scheduler run.adversary run.batchCount).run h) E
      let y := eventProbability ((d.bind fun v => through (ι v) ((W v).experiment run.scheduler run.adversary run.batchCount)).run h) E
      let z := eventProbability ((d.bind fun v => through (ι v) (if Bad v then .done true else flagged (W v) (bad v) run)).run h) {true}; x ≤ y + z ∧ y ≤ x + z := by
    obtain ⟨μ, e, u⟩ := start h
    simp only [World.experiment, bind, Ride.run_bind, through_run, e, PMF.bind_bind, event_bind, ← expect_add]
    have both {p : PMF X} {a b c e : X → ℝ≥0∞} (k : ∀ v ∈ p.support, a v ≤ b v ∧ c v ≤ e v) : expect p a ≤ expect p b ∧ expect p c ≤ expect p e := ⟨expect_mono_support _ fun v m => (k v m).1, expect_mono_support _ fun v m => (k v m).2⟩
    refine both fun v m => ?_
    by_cases b : Bad v
    · have one : eventProbability ((if Bad v then .done true else flagged (W v) (bad v) run : RA Bool).run fun y => h (ι v y)) {true} = 1 := by
        rw [if_pos b]; exact (PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun l m => (PMF.mem_support_pure_iff ..).1 m
      exact ⟨(Ride.expect_le_one _ fun _ => event_le_one ..).trans (one.ge.trans le_add_self), (Ride.expect_le_one _ fun _ => event_le_one ..).trans (one.ge.trans le_add_self)⟩
    simp only [if_neg b, flagged, Ride.run_bind, event_bind, ← (u v m b).1, expect_map, ← expect_add]
    have key s (m' : s ∈ (μ v).support) := until_bad (W := W v) (W' := W') (h := h) (h' := fun y => h (ι v y)) (bad := bad v) (fun b => ⟨(draw b).1, (draw b).2 v⟩) (fun s y i => (steps h v s i).1 y) (fun s b o i => (steps h v s i).2.1 b o)
      (fun s t x i => (steps h v s i).2.2 t x) run.fits E (run.adversary s.1 s.2.1) run.batchCount { commitment := s.1, published := s.2.1 } s.2.2 ((u v m b).2 s m')
    exact ⟨expect_mono_support _ fun s m => (key s m).1, expect_mono_support _ fun s m => (key s m).2⟩
  rw [show y = _ from (picked_each k blind _ _).symm, show z = _ from (picked_each k blind _ _).symm]
  exact ⟨prob_add _ _ fun h => (each h).1, prob_add _ _ fun h => (each h).2⟩

/-! ## Names by a list -/
theorem moved_both (keepLast) {D D' x y : Compiler.Bytes} (long : D.length = 96) (long' : D'.length = 96) (e : moved keepLast D x = moved keepLast D' y) : x = y := by
  by_cases a : x.length < 258 <;> by_cases b : y.length < 258
  · simpa [moved, a, b] using e
  · obtain ⟨_, _, _, _, rfl, u⟩ := split b; rw [moved_at _ _ u.1 u.2.1 u.2.2, moved, if_pos a] at e; have := congrArg List.length e; cases keepLast <;> simp [u, long'] at this <;> omega
  · obtain ⟨_, _, _, _, rfl, u⟩ := split a; rw [moved_at _ _ u.1 u.2.1 u.2.2, moved, if_pos b] at e; have := congrArg List.length e; cases keepLast <;> simp [u, long] at this <;> omega
  · obtain ⟨_, _, _, _, rfl, u⟩ := split a; obtain ⟨_, _, _, _, rfl, v⟩ := split b
    have := e; rw [moved_at _ _ u.1 u.2.1 u.2.2, moved_at _ _ v.1 v.2.1 v.2.2] at this
    cases (List.append_inj' this (long.trans long'.symm)).2
    exact moved_inj _ long e
section
variable (keepLast : Bool) {l : List (Compiler.Bytes × Compiler.Bytes)} {D : Compiler.Bytes} (long : D.length = 96) (all : ∀ q ∈ l, q.2.length = 96)
include long all
theorem listed_long (x) : ((l.lookup x).getD D).length = 96 := by
  cases e : l.lookup x; · exact long
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 e; exact all (x, _) (by simp)
theorem namedBy_first (data) : namedBy keepLast l D (first data) = first (moved keepLast ((l.lookup (realIn keepLast data)).getD D) data) := by
  have c : First (first data) := ⟨_, rfl⟩
  rw [namedBy, dif_pos c, ← first_inj c.choose_spec, named, if_pos (listed_long long all _), renamed_first]
/-- **(4) Names by a list.** -/
theorem namesBy : Renames First (namedBy keepLast l D) :=
  have keeps y (f : First y) : First (namedBy keepLast l D y) := let ⟨_, e⟩ := f; e ▸ ⟨_, namedBy_first keepLast long all _⟩
  ⟨fun x y e => by
    by_cases a : First x <;> by_cases b : First y
    · obtain ⟨_, rfl⟩ := a; obtain ⟨_, rfl⟩ := b; rw [namedBy_first _ long all, namedBy_first _ long all] at e; rw [moved_both _ (listed_long long all _) (listed_long long all _) (first_inj e)]
    · exact absurd (((e.trans (dif_neg b)) ▸ keeps x a :)) b
    · exact absurd (((e.symm.trans (dif_neg a)) ▸ keeps y b :)) a
    · exact (dif_neg a).symm.trans (e.trans (dif_neg b)), fun _ n => dif_neg n, keeps⟩
end
end FlashProve.Compiler.Keys
