-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Checks.TopRules
import Proofs.Witnesses.Defs

/-! The page's conditions on tables against the implementation's, for any kernel. -/

noncomputable section
open scoped Classical
namespace Proofs.Witnesses
open Statements HashCore.F128
open KL (Guarded Spun PairPlans Ground Leaves)

/-- The page's rules don't repeat that the secret has its format. -/
abbrev free (G : Ground p128) : Ground p128 := { G with Format := fun _ => True }

theorem holds_free {G : Ground p128} {σ : Leaves (ZMod p128)} (f : G.Format (σ 5)) (P : KL.Props) :
    P.Holds (free G) σ 0 0 ↔ P.Holds G σ 0 0 :=
  and_congr_right' <| forall₂_congr fun d _ => by
    cases d <;> first | exact Iff.rfl | exact iff_of_true trivial f

section
variable (F : KL.Final.PublicFiles) (X : KL.Klv.Scrolls)

theorem batch_rules (pub σ : Arrays Scalar) (some : 0 < F.schedules.part.rules.length) :
    (batchProgramOf F X).Rules pub σ ↔ (∀ i ∈ F.kernel.batch.book.base, σ i = pub i) ∧
      ((X.plans F.schedules.pair).owed F.kernel.toPrograms true 0).Holds (p := p128) (free F.kernel.toGround) σ 0 0 := by
  have e : (X.plans F.schedules.pair).owed F.kernel.toPrograms true 0 = (F.schedules.part.rules.getD 0 {}).add
      ((X.batch.1.promised.getD 0 {}).add ⟨F.schedules.index.here.claims ++ (X.fills.getD 0 {}).knows, []⟩) := by
    refine congrArg (KL.Props.add (F.schedules.part.rules.getD 0 {})) ?_
    show (List.map _ (List.range F.schedules.part.rules.length)).getD 0 _ = _
    rw [List.getD_eq_getElem _ _ (by simpa using some), List.getElem_map, List.getElem_range]; rfl
  rw [e]
  let G : Ground modulus := free F.kernel.toGround
  have r := Top.rules_iff G rfl F.kernel.batch.book.base
    [F.schedules.part.rules.getD 0 {}, X.batch.1.promised.getD 0 {}, ⟨(X.fills.getD 0 {}).knows, []⟩] pub σ trivial
  refine (and_congr_left' r).trans (and_assoc.trans (and_congr_right' ?_))
  have up : Function.update σ 5 (σ 12) = σ ∘ KL.reidBy [(5, 12)] := funext fun i => by
    by_cases h : i = 5 <;> simp [KL.reidBy, List.lookup, h]
    rw [show (i == 5) = false by simpa using h]; rfl
  show _ ↔ KL.Props.Holds (p := modulus) G σ 0 0 _
  simp only [SolvesSpareRows, List.forall_mem_cons, KL.Props.holds_add, Top.vanishes_iff, up, ← KL.Claim.holds_reid]
  simp only [KL.Props.Holds, List.forall_mem_append, KL.Index.here, List.forall_mem_map, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨fun ⟨⟨a, b, c⟩, d⟩ => ⟨a, b, d, c⟩, fun ⟨a, b, d, c⟩ => ⟨⟨a, b, c⟩, d⟩⟩
end

section Batch
variable (S : Guarded p128) (H : PairPlans) (m : S.Mode)

/-- The page's parameters and plan, at one placement and string, describe this kernel and mode. -/
structure Describes (Φ : Parameters) (plan : ProverProgram) (p : Φ.BatchLayout) (s : List Bytes) : Prop where
  rules : ∀ pub σ : Arrays Scalar, plan.Rules pub σ ↔
    (∀ i ∈ S.batch.book.base, σ i = pub i) ∧ (H.owed S.toPrograms true 0).Holds (p := p128) (free S.toGround) σ 0 0
  arrays : ∀ i ∈ S.batch.book.base, Φ.arrays p s i = S.batchData m i
  own : Φ.unveilArrays = S.config.own
  slots : Φ.slots = S.slots
  bitsRead : ∀ slot v, Φ.bitsArrays p slot v = S.reading m slot v
  client : ∀ slot < S.slots, ∀ x y, Φ.clientArrays p slot x y = S.input m slot x y
  passes : S.passes
  some : 0 < S.slots

/-- The implementation's `Met`, for one table and without the bounds. -/
structure Fills (w rows : List ℕ → ZMod p128) (valid : List Token → List Token → Prop)
    (texts : List (List Token × List Token)) (v : ℕ → ℕ) (σ : Leaves (ZMod p128)) : Prop where
  settled : Settled S (S.batchData m) w rows σ
  client : ∀ slot < S.slots, ∀ t ∈ texts[slot]?, valid t.1 t.2 → ∀ mine ∈ S.input m slot t.1 t.2,
    (H.owed S.toPrograms true 0).Holds S.toGround (KL.withOwn S.config σ mine) 0 0
  bitsRead : ∀ slot < S.slots,
    (H.owed S.toPrograms true 0).Holds S.toGround (KL.withOwn S.config σ (S.reading m slot (v slot))) 0 0

/-- The page's condition on a batch's tables. -/
def BatchOk (Φ : Parameters) (plan : ProverProgram) (p : Φ.BatchLayout) (s : List Bytes) (w rows : List ℕ → Scalar)
    (valid : List Token → List Token → Prop) (texts : List (List Token × List Token)) (v : ℕ → ℕ) (σ : Arrays Scalar) : Prop :=
  σ 5 = w ∧ σ 12 = rows ∧ ∀ slot < Φ.slots,
    plan.Rules (Φ.arrays p s) (Φ.withOwn σ (Φ.bitsArrays p slot (v slot))) ∧
    ∀ t ∈ texts[slot]?, valid t.1 t.2 → ∀ own ∈ Φ.clientArrays p slot t.1 t.2, plan.Rules (Φ.arrays p s) (Φ.withOwn σ own)

variable {S H m}

theorem own_apart {S : KL.Pair} (h : S.passes) : ∀ i ∈ S.config.own, i ≠ 5 ∧ i ≠ 12 ∧ i ∉ S.batch.book.base := by
  have n : S.begin.ids.Nodup := (of_decide_eq_true h).2.2.1
  have e : S.begin.ids = [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6] ++ 7 :: (S.batch.book.base ++ S.batch.own.map (·.1)) := by
    simp only [KL.State.ids, KL.Pair.begin, KL.Programs.start, List.map_append]; rfl
  rw [e, List.nodup_append, List.nodup_cons (a := 7), List.nodup_append] at n
  intro i (mem : i ∈ 7 :: S.batch.own.map (·.1))
  have all : i ∈ 7 :: (S.batch.book.base ++ S.batch.own.map (·.1)) :=
    List.cons_subset_cons _ (List.subset_append_right ..) mem
  refine ⟨(n.2.2 5 (by decide) i all).symm, (n.2.2 12 (by decide) i all).symm, fun b => ?_⟩
  rcases List.mem_cons.1 mem with rfl | k
  exacts [n.2.1.1 (List.mem_append_left _ b), n.2.1.2.2.2 i b i k rfl]

theorem base_apart {S : KL.Pair} (h : S.passes) : ∀ i ∈ S.batch.book.base, i ≠ 5 ∧ i ≠ 12 := by
  have n : S.begin.ids.Nodup := (of_decide_eq_true h).2.2.1
  have e : S.begin.ids = [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5, 6, 7] ++ (S.batch.book.base ++ S.batch.own.map (·.1)) := by
    simp only [KL.State.ids, KL.Pair.begin, KL.Programs.start, List.map_append]; rfl
  rw [e, List.nodup_append] at n
  exact fun i b => ⟨(n.2.2 5 (by decide) i (List.mem_append_left _ b)).symm, (n.2.2 12 (by decide) i (List.mem_append_left _ b)).symm⟩

theorem once_apart {S : KL.Pair} (h : S.passes) (g) : 5 ∉ (S.side g).once.book.base := by
  have n : ((S.side g).start false).ids.Nodup := ((of_decide_eq_true ((of_decide_eq_true h).1 g)).2.2.2.2.2 false).1
  have e : ((S.side g).start false).ids = [0, 1, 2, 3, 4, 5, 6, 7] ++ (((S.side g).lent false).map (·.1) ++ ((S.side g).once.book.base ++ (S.side g).once.own.map (·.1))) := by
    simp only [KL.State.ids, KL.Programs.start, List.map_append, List.append_assoc]; rfl
  rw [e, List.nodup_append] at n
  exact fun b => n.2.2 5 (by decide) 5 (List.mem_append_right _ (List.mem_append_left _ b)) rfl

theorem Describes.batchOk_iff {Φ plan p s} (D : Describes S H m Φ plan p s) {w} (f : S.Format w) (rows valid texts v σ) :
    BatchOk Φ plan p s w rows valid texts v σ ↔ Fills S H m w rows valid texts v σ := by
  have apart := own_apart D.passes
  have same (own) : Φ.withOwn σ own = KL.withOwn (p := p128) S.config σ own := by
    funext i; unfold Parameters.withOwn KL.withOwn; rw [D.own]; split_ifs <;> rfl
  have key (five : σ 5 = w) (own) : plan.Rules (Φ.arrays p s) (Φ.withOwn σ own) ↔ (∀ i ∈ S.batch.book.base, σ i = S.batchData m i) ∧
      (H.owed S.toPrograms true 0).Holds S.toGround (KL.withOwn (p := p128) S.config σ own) 0 0 := by
    refine (iff_of_eq (congrArg _ (same own))).trans ((D.rules _ _).trans (and_congr (forall₂_congr fun i b => ?_) (holds_free ?_ _)))
    · exact iff_of_eq (congrArg₂ Eq (if_neg fun k => (apart i k).2.2 b) (D.arrays i b))
    · exact (congrArg S.Format ((if_neg fun k => (apart 5 k).1 rfl).trans five)).mpr f
  constructor
  · rintro ⟨five, twelve, all⟩
    rw [D.slots] at all
    refine ⟨⟨five, twelve, ((key five _).1 (all 0 D.some).1).1⟩, fun slot lt t mt ok mine mm => ?_, fun slot lt => ?_⟩
    · exact ((key five _).1 ((all slot lt).2 t mt ok mine ((D.client slot lt _ _).trans mm))).2
    · have := ((key five _).1 (all slot lt).1).2
      exact (congrArg (fun o => (H.owed S.toPrograms true 0).Holds S.toGround (KL.withOwn (p := p128) S.config σ o) 0 0) (D.bitsRead _ _)).mp this
  · intro k
    have five := k.settled.weights
    refine ⟨five, k.settled.rows, fun slot lt => ?_⟩
    rw [D.slots] at lt
    refine ⟨(key five _).2 ⟨k.settled.data, ?_⟩, fun t mt ok own mo =>
      (key five _).2 ⟨k.settled.data, k.client slot lt t mt ok own ((D.client slot lt _ _).symm.trans mo)⟩⟩
    exact (congrArg (fun o => (H.owed S.toPrograms true 0).Holds S.toGround (KL.withOwn (p := p128) S.config σ o) 0 0) (D.bitsRead _ _)).mpr (k.bitsRead slot lt)

theorem Fills.congr {w rows valid valid' texts v v' σ} (k : Fills S H m w rows valid texts v σ)
    (a : ∀ t ∈ texts, valid' t.1 t.2 → valid t.1 t.2) (b : ∀ slot < S.slots, v slot = v' slot) :
    Fills S H m w rows valid' texts v' σ :=
  ⟨k.settled, fun slot lt t mt ok => k.client slot lt t mt (a t (List.mem_of_getElem? mt) ok), fun slot lt => b slot lt ▸ k.bitsRead slot lt⟩

/-- The implementation's `relation`, on a bare vector. -/
def Related (S : Guarded p128) (m : S.Mode) (w : List ℕ → ZMod p128) (x y : List Token) : Prop :=
  S.claim m w x y ∧ S.wellFormed x y ∧ ∀ slot < S.slots, (S.input m slot x y).isSome

theorem Fills.met {W : S.Witnesses} {x : S.Secrets} {requests} (some : 0 < S.slots) (zero : W.model.branch x.1 = 0)
    (few : requests.length ≤ S.slots) (lt : ∀ slot < S.slots, W.verdict m x (KL.System.texts requests) slot < S.verdicts)
    (k : Fills S H m x.1.1 x.2.1 (Related S m x.1.1) (KL.System.texts requests) (W.verdict m x (KL.System.texts requests))
      (W.batch m x (KL.System.texts requests))) : S.Met H W x m requests := by
  have same : S.beside true (S.batchData m) x.1 (S.tables W m x (KL.System.texts requests)) = W.batch m x (KL.System.texts requests) :=
    Settled.beside_eq (S := S) (w := x.1) k.settled
  refine ⟨few, ?_⟩; dsimp only; rw [same, zero]
  refine ⟨fun P sub n => (KL.Props.congr P fun i m => if_neg (n i m)).1 ((k.bitsRead 0 some).sub sub), fun slot t mt => ?_,
    fun slot h => ⟨lt slot h, k.bitsRead slot h⟩⟩
  exact k.client slot (((List.getElem?_eq_some_iff.1 mt).1.trans_eq (List.length_map _)).trans_le few) t mt

theorem fills_of_met {W : S.Witnesses} {x : S.Secrets} {requests} (passes : S.passes) (zero : W.model.branch x.1 = 0)
    (k : S.Met H W x m requests) :
    Fills S H m x.1.1 x.2.1 (Related S m x.1.1) (KL.System.texts requests) (W.verdict m x (KL.System.texts requests))
      (S.beside true (S.batchData m) x.1 (S.tables W m x (KL.System.texts requests))) := by
  have apart := base_apart passes
  obtain ⟨-, -, a, b⟩ := k; rw [zero] at a b
  refine ⟨⟨if_pos rfl, ?_, fun i b => (if_neg (apart i b).1).trans (if_pos b)⟩, fun slot _ => a slot, fun slot lt => (b slot lt).2⟩
  exact (if_neg (by decide)).trans ((if_neg fun b => (apart 12 b).2 rfl).trans (Function.update_self ..))

theorem fills_moved {D F w rows texts v σ} : let R : Guarded p128 := { S with guardData := D, Shaped := F }
    Fills R H m w rows (Related R m w) texts v σ ↔ Fills S H m w rows (Related S m w) texts v σ :=
  ⟨fun k => ⟨⟨k.1.1, k.1.2, k.1.3⟩, k.2, k.3⟩, fun k => ⟨⟨k.1.1, k.1.2, k.1.3⟩, k.2, k.3⟩⟩

/-- A program of a troupe differs from its room only on the one-time side. -/
theorem fills_crew {I} (C : KL.Troupe p128 I) {i s x} {m : (C.shift i).Mode} {w rows texts v σ} :
    Fills ((C.crew s x).at i) H m w rows (Related ((C.crew s x).at i) m w) texts v σ ↔ Fills ((C.room i).at s) H m w rows (Related ((C.room i).at s) m w) texts v σ :=
  fills_moved (S := (C.room i).at s) (D := (C.S.at s).guardData) (F := (C.S.at s).Shaped)

theorem fills_cast {S S' : Guarded p128} (e : S = S') {m m'} (h : m ≍ m') {s H w rows texts v σ}
    (k : S.passes → Fills (S.at s) H m w rows (Related (S.at s) m w) texts v σ) (passes : S'.passes) :
    Fills (S'.at s) H m' w rows (Related (S'.at s) m' w) texts v σ := by
  cases e; cases h; exact k passes

end Batch

section Once
variable (S : Spun p128) (H : PairPlans)

/-- The page's condition on one-time tables, in the implementation's terms. -/
structure OnceOk (g : Bool) (s : List Bytes) (M : List ℕ → ZMod p128) (σ : Leaves (ZMod p128)) : Prop where
  five : σ 5 = M
  data : ∀ i ∈ (S.toPair.side g).once.book.base, σ i = (bif g then S.feed s S.guardData else S.onceData) i
  owed : ((S.plansOf H g).owed (S.toPair.side g) false 0).Holds (free S.toGround) σ 0 0
  carried : g → ∀ c ∈ S.index.carried, c.Holds σ 0 0

variable {S H}

theorem beside_once {Y : KL.System p128} {data σ} {w : Y.Weights} (five : σ 5 = w.1) (d : ∀ i ∈ Y.once.book.base, σ i = data i) :
    Y.beside false data w σ = σ := by
  funext i; unfold KL.System.beside; split_ifs with a b
  · rw [a]; exact five.symm
  · exact (d i b).symm
  · rfl

theorem carries_iff (passes : S.passes) {data σ : Leaves (ZMod p128)} (d : ∀ i ∈ (S.toPair.side true).once.book.base, σ i = data i) :
    (∀ c ∈ S.index.carried, c.Holds σ 0 0) ↔ S.Carries data (σ 5) := by
  have reads : S.index.reads ⊆ S.guard.once.book.base := (of_decide_eq_true (of_decide_eq_true passes).2.2.2.1.2).2.2.2.2.2.1.2
  refine forall₂_congr fun c mc => KL.Claim.holds_congr _ fun i mi => ?_
  by_cases h : i = 5
  · subst h; exact (Function.update_self 5 (σ 5) data).symm
  · refine (d i (reads ?_)).trans (Function.update_of_ne h (σ 5) data).symm
    exact List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, mc, mi⟩, decide_eq_true h⟩

/-- Tables that meet the page's one-time conditions, with any batch tables, are the implementation's witnesses. `W₀` supplies
the tables for rows that the page's prover never commits to. -/
theorem witnesses_exist (passes : S.passes) (blind : S.Blind) (W₀ : S.Witnesses) (meets : S.Meets H W₀)
    (spare : List Bytes → S.Secrets → List ℕ → ZMod p128) (model : (List ℕ → ZMod p128) → Leaves (ZMod p128))
    (safe : List Bytes → (List ℕ → ZMod p128) → Leaves (ZMod p128))
    (ok : ∀ (x : S.Secrets) s, OnceOk S H false s x.1.1 (model x.1.1) ∧
      OnceOk S H true s (S.full x.2.1 (spare s x)) (safe s (S.full x.2.1 (spare s x)))) (batch admits verdict) :
    ∃ W : S.Witnesses, (W.batch = batch ∧ W.admits = admits ∧ W.verdict = verdict) ∧
      (S.model.Total (S.plansOf H false) W.model ∧ ∀ s, (S.at s).safe.Total (S.plansOf H true) (W.safe s)) ∧
      ∀ x, OnceFor S W x (fun s => S.full x.2.1 (spare s x))
        fun g s => bif g then safe s (S.full x.2.1 (spare s x)) else model x.1.1 := by
  let used s (r : (S.at s).safe.Weights) : Prop := ∃ x : S.Secrets, S.full x.2.1 (spare s x) = r.1
  have carries s (x : S.Secrets) : (S.at s).Shaped (S.full x.2.1 (spare s x)) := by
    have k := (ok x s).2
    refine ⟨(blind _ (KL.clip_clip _ _)).1.1 ((congrArg S.Shaped (Guarded.bare_full x.2 _)).mpr x.2.2.2), ?_⟩
    exact k.five ▸ (carries_iff passes k.data).1 (k.carried rfl)
  let W : S.Witnesses := ⟨{ branch := fun _ => 0, once := fun w => model w.1, batch := nofun, admits := nofun, blank := W₀.model.blank },
    fun s => { branch := fun r => if used s r then 0 else (W₀.safe s).branch r
               once := fun r => if used s r then safe s r.1 else (W₀.safe s).once r
               batch := nofun, admits := nofun, blank := (W₀.safe s).blank },
    spare, carries, W₀.blank, batch, admits, verdict⟩
  have mine (w : S.model.Weights) : S.model.beside false S.model.onceData w (model w.1) = model w.1 :=
    have k := (ok (w, W₀.blank) []).1; beside_once k.five k.data
  have theirs s (r : (S.at s).safe.Weights) (u : used s r) : OnceOk S H true s r.1 (safe s r.1) := u.elim fun x e => e ▸ (ok x s).2
  have kept s (r : (S.at s).safe.Weights) (u : used s r) : (S.at s).safe.beside false (S.at s).safe.onceData r ((W.safe s).once r) = safe s r.1 :=
    (congrArg _ (if_pos u)).trans (beside_once (theirs s r u).five (theirs s r u).data)
  refine ⟨W, ⟨rfl, rfl, rfl⟩, ⟨fun w => ⟨Nat.zero_lt_of_lt (meets.1 w).1, ?_, nofun⟩, fun s r => ?_⟩,
    fun x => ⟨rfl, fun s => if_pos ⟨x, rfl⟩, fun _ => rfl, fun _ => mine _, fun s => kept s _ ⟨x, rfl⟩,
      fun _ => rfl, fun s => if_pos ⟨x, rfl⟩⟩⟩
  · have k := (ok (w, W₀.blank) []).1
    show KL.Props.Holds _ (S.model.beside false S.model.onceData w (model w.1)) _ _ _
    rw [mine]; exact (holds_free (G := S.toGround) (k.five.symm ▸ w.2.2) _).1 k.owed
  have old := meets.2.1 s r
  by_cases u : used s r
  · rw [kept s r u, show (W.safe s).branch r = 0 from if_pos u]
    have k := theirs s r u
    exact ⟨Nat.zero_lt_of_lt old.1, (holds_free (G := (S.at s).safe.toGround) (k.five.symm ▸ r.2.2) _).1 k.owed, nofun⟩
  · rw [show (W.safe s).branch r = _ from if_neg u, show (W.safe s).once r = _ from if_neg u]
    exact ⟨old.1, old.2.1, nofun⟩

/-- The implementation's one-time tables on branch 0 meet the page's conditions. -/
theorem onceOk_of_meets (passes : S.passes) {W : S.Witnesses} (meets : S.Meets H W) (x : S.Secrets) (s) :
    (W.model.branch x.1 = 0 → OnceOk S H false s x.1.1 (S.model.beside false S.model.onceData x.1 (W.model.once x.1))) ∧
    ((W.safe s).branch (W.load s x).2 = 0 → OnceOk S H true s (W.load s x).2.1
      ((S.at s).safe.beside false (S.at s).safe.onceData (W.load s x).2 ((W.safe s).once (W.load s x).2))) := by
  have data {Y : KL.System p128} (n : 5 ∉ Y.once.book.base) (d w σ) : ∀ i ∈ Y.once.book.base, Y.beside false d w σ i = d i :=
    fun i b => (if_neg fun e : i = 5 => n (e ▸ b)).trans (if_pos b)
  have five {Y : KL.System p128} (d w σ) : Y.beside false d w σ 5 = w.1 := if_pos rfl
  refine ⟨fun z => ⟨five .., data (Y := S.model) (once_apart passes false) _ _ _, ?_, nofun⟩, fun z => ?_⟩
  · exact (holds_free (G := S.toGround) ((congrArg _ (five ..)).mpr x.1.2.2) _).2 (z ▸ (meets.1 x.1).2.1)
  have d := data (Y := (S.at s).safe) (once_apart passes true) (S.at s).safe.onceData (W.load s x).2 ((W.safe s).once (W.load s x).2)
  refine ⟨five .., d, ?_, fun _ => (carries_iff passes d).2 ((congrArg _ (five ..)).mpr (W.carries s x).2)⟩
  exact (holds_free (G := (S.at s).safe.toGround) ((congrArg _ (five ..)).mpr (W.load s x).2.2.2) _).2 (z ▸ (meets.2.1 s (W.load s x).2).2.1)

end Once

/-- The page's one-time condition, for any meaning of the files, since `OnceOk` doesn't depend on it. -/
theorem onceOk_iff (F : KL.Final.PublicFiles) (X : KL.Klv.Scrolls) (g c s) (M : List ℕ → Scalar) (σ : Arrays Scalar) :
    σ 5 = M ∧ (oneTimeProgramOf F X g false).Rules ((formatOf F.schedules g c).arrays s) σ ↔
      OnceOk F.kernel (X.plans F.schedules.pair) g s M σ := by
  have pub : ∀ i ∈ (F.kernel.toPair.side g).once.book.base,
      (formatOf F.schedules g c).arrays s i = (bif g then F.kernel.feed s F.kernel.guardData else F.kernel.onceData) i := by
    intro i b
    cases g
    · exact (congrFun₂ (ReadingEq.public_eq F.schedules F.meaning false F.schedules.model.part F.schedules.model.data) s i).trans (if_pos b)
    · exact (congrFun₂ (ReadingEq.public_eq F.schedules F.meaning true F.schedules.guard.part F.schedules.guard.data) s i).trans (if_pos b)
  have r := Top.once_rules F X (free F.kernel.toGround) g ((formatOf F.schedules g c).arrays s) σ rfl trivial
  refine ⟨fun ⟨a, b⟩ => ?_, fun k => ⟨k.five, r.2 ⟨fun i b => (k.data i b).trans (pub i b).symm, k.owed, ?_⟩⟩⟩
  · obtain ⟨d, o, k⟩ := r.1 b
    exact ⟨a, fun i b => (d i b).trans (pub i b), o, fun e => by subst e; exact k⟩
  · cases g; exacts [nofun, k.carried rfl]

/-- The page's matrix with spare rows is the implementation's. -/
theorem full_eq (S : Guarded p128) (spare : S.index.spare < S.guard.rows) (a b : List ℕ → Scalar) :
    (within [S.guard.code.len - S.guard.tail - 1, S.guard.rows - S.index.spare + S.index.spare - 1]
      fun l => if l.getD 1 0 < S.guard.rows - S.index.spare then a l else b l) = S.full a b := by
  rw [Nat.sub_add_cancel spare.le]
  funext l
  by_cases h : KL.In l S.guard.shape
  · refine (if_pos h).trans (.trans (if_congr ?_ rfl rfl) (if_pos h).symm)
    obtain _ | ⟨h₁, _ | ⟨h₂, _ | _⟩⟩ := h
    simp only [KL.In, KL.Pair.bare, List.forall₂_cons, List.Forall₂.nil, and_true, List.getD_cons_succ, List.getD_cons_zero]
    omega
  · exact (if_neg h).trans (if_neg h).symm

end Proofs.Witnesses
