-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BondServe.lean: bonds and twins are complete, and each hides when it is seen alone with its two stacks. -/
import KL.CardsBond
import KL.CardsThinHide
import KL.IndexValid
import KL.Estates
import KL.AnyTexts
namespace KL.Bond
open KL.Klv KL.Bridge Spec HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Function
open scoped ENNReal NNRat
/-- No place of the first word is paired twice. -/
def apart (P : Pairs) (shape : List ℕ) : Bool := P.Pairwise (fun q r => (q.1.getD 1 (num 0)).most < (r.1.getD 1 (num 0)).c ∨ (r.1.getD 1 (num 0)).most < (q.1.getD 1 (num 0)).c) ∧
  ∀ q ∈ P, inShape q.1 shape ∧ (∀ a ∈ q.1, a.tells) ∧ q.2.flatMap Aff.vars ⊆ q.1.flatMap Aff.vars
theorem exists_first {P shape} (c : apart P shape) (s : Rows) : ∃ a, clip shape a = a ∧ Equal P a s := by
  classical
  obtain ⟨two, one⟩ := of_decide_eq_true c
  refine ⟨clip shape fun l => if h : ∃ x : (List Aff × List Aff) × Env, x.1 ∈ P ∧ Ok x.2 ∧ x.1.1.map (Aff.val x.2) = l then s (h.choose.1.2.map (Aff.val h.choose.2)) else 0, clip_clip _ _, fun q m e he => ?_⟩
  have h : ∃ x : (List Aff × List Aff) × Env, x.1 ∈ P ∧ Ok x.2 ∧ x.1.1.map (Aff.val x.2) = q.1.map (Aff.val e) := ⟨(q, e), m, he, rfl⟩
  rw [clip_in _ (RulesKit.inShape_val (one q m).1 he), dif_pos h]
  obtain ⟨m', he', same⟩ := h.choose_spec; generalize h.choose = x at *; obtain ⟨r, e'⟩ := x; dsimp only at m' he' same ⊢
  obtain rfl : r = q := by_contra fun ne => by
    have row : (r.1.getD 1 (num 0)).val e' = (q.1.getD 1 (num 0)).val e := (List.getD_map ..).symm.trans ((congrArg (·.getD 1 0) same).trans (List.getD_map _ (num 0) (Aff.val e)))
    have : Std.Symm fun q r : List Aff × List Aff => (q.1.getD 1 (num 0)).most < (r.1.getD 1 (num 0)).c ∨ (r.1.getD 1 (num 0)).most < (q.1.getD 1 (num 0)).c := ⟨fun _ _ => Or.symm⟩
    have : _ ∨ _ := two.forall m' m ne
    have := (r.1.getD 1 (num 0)).val_le he'; have := (r.1.getD 1 (num 0)).c_le e'; have := (q.1.getD 1 (num 0)).val_le he; have := (q.1.getD 1 (num 0)).c_le e
    omega
  refine congrArg s (List.map_congr_left fun b k => b.congr fun v n => ?_)
  obtain ⟨a, x, y⟩ := List.mem_flatMap.1 ((one r m).2.2 (List.mem_flatMap.2 ⟨b, k, n⟩))
  exact Aff.told he' he ((one r m).2.1 a x) (List.map_inj_left.1 same a x) v y
def idle (c : Claim) : Bool := c.pending = [] ∧ ∀ t ∈ c.terms, t.coef % prime = 0
theorem idle_ok {c} (h : idle c) (σ : Leaves (ZMod p128)) : c.Holds σ 0 0 := fun _ _ _ _ => by
  obtain ⟨a, b⟩ := of_decide_eq_true h; rw [a]
  exact List.sum_eq_zero (List.forall_mem_map.2 fun t k => mul_eq_zero_of_left ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 (prime_eq ▸ Int.dvd_of_emod_eq_zero (b t k))) _)
theorem holds_ground {P : Props} {G G' : Ground p128} {σ} (h : P.Holds G σ 0 0) (pt : G.pt = G'.pt) (f : G.Format = G'.Format) : P.Holds G' σ 0 0 := by
  cases G; cases G'; cases pt; cases f; exact ⟨h.1, fun x n => by have := h.2 x n; cases x <;> exact this⟩

variable (R : Root) (T : Papers) (Y : Setup) (guard : Bool) (M : Meaning) (X Z : Scrolls)
/-- The plans: the plan's own for its stack, and none for an index. -/
def scrolls : Scrolls := if guard then { Z with guard := X.guard, guardLink := X.guardLink, fills := [] } else { Z with model := X.model, link := X.link, fills := [] }
/-- The honest side commits the plan's stack in its format, and any root. -/
noncomputable abbrev Root.spun : Spun p128 := (R.on T guard).guarded (R.meant T guard (if guard then fun _ => True else M.Format) (if guard then M.Shaped else fun _ => True))
/-- **The check**: the plans pass; the root's program asks nothing, and the batch only that the pairs are equal and the verdict is 0. -/
def Root.planned (most : ℕ) : Bool := let B := R.on T guard; let H := (scrolls guard X Z).core B.pair; let only (P : Props) (ok : Claim → Bool) := P.debts.isEmpty && P.claims.all ok
  honest B (scrolls guard X Z) R.proofs most && decide ((B.verdicts = 1 ∧ B.told ∈ B.own ∧ B.terms.keys.getD (B.own.idxOf B.told) "" = "") ∧ 0 < (R.half guard).part.rules.length ∧ only ((H.side B.pair !guard).owed (B.pair.side !guard) false 0) idle ∧
    (∀ d < B.part.rules.length, only (H.owed B.pair.toPrograms true d) fun c => idle c ∨ c ∈ R.pairs.map stated ∨ c = zero (leaf B.told [])) ∧ if guard then apart R.pairs R.papers.model.shape else apart (R.pairs.map .swap) R.papers.guard.shape)
/-- **The check for a place beside the plan's batches**: one slot, which takes the request; first bytes of its own, also before a tag; and a twin has no index and has the plan's matrices. -/
def Root.beside (text : List Token × List Token) : Bool := let B := R.on T guard; let h := R.half guard; let h' := if guard then T.model else T.guard; let far (a b : Bytes) : Bool := ¬ a <+: b ∧ ¬ b <+: a
  (B.slots = 1 ∧ (text.1 ≠ [] ∧ text.1.headD 0 < B.classes ∧ ∀ word ∈ text.1.tail.length :: text.2.length :: text.1.tail ++ text.2, word < 2 ^ 32) ∧ (Ends.request text.1 text.2).Valid B.terms) ∧
    (B.describe.length = 128 ∧ far B.describe T.describe) ∧ h.frame ≠ h'.frame ∧ (far (h.bound ++ h.frame) (h'.bound ++ h'.frame) ∧ (h'.part.near.isSome → far (h.bound ++ h.frame) h'.bound)) ∧
    (guard = false → R.papers.index = {} ∧ drawnKinds R.papers.kinds (Bridge.movesOf T.model) = drawnKinds T.kinds (Bridge.movesOf T.model))
def Root.Valid (x : (R.spun T guard M).Secrets) : Prop := Equal R.pairs x.1.1 x.2.1
variable {R T Y guard M X Z} (owed : Owed T M.Format) (yes : (R.ahead T Y guard ()).isSome) {most} (ok : R.planned T guard X Z most)
local notation "G" => Root.spun R T guard M
local notation "H" => Scrolls.plans (scrolls guard X Z) (Papers.pair (Root.on R T guard))
include owed yes ok
theorem batch_met (W : (G).Witnesses) (none : ∀ m x t s, W.verdict m x t s = 0) (lt : ∀ w, W.model.branch w < (R.on T guard).part.rules.length) (string x) (valid : R.Valid T guard M x) (requests : List ClientRequest) (few : requests.length ≤ (G).slots) :
    ((G).at string).Met H (W.at string x) (W.load string x) () requests := by
  have k := (Root.settled owed yes (if guard then fun _ => True else M.Format) (if guard then M.Shaped else fun _ => True)).1; have pass : (G).passes := k.1
  obtain ⟨⟨one, told, key⟩, -, -, only, -⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 ok).2
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  have rules := (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).1).1).2.2.1
  refine ⟨few, ?_⟩
  intro texts ω owed
  have low {i} (h : i < 13 ∧ i ≠ 7) : i ∉ (G).batch.book.base := fun a => absurd (Pair.big pass (List.mem_append_left _ a)) (by omega)
  have all (mine : Leaves (ZMod p128)) (zero : mine (G).told [] = 0) : owed.Holds (G).toGround (withOwn (G).config ω mine) 0 0 := by
    have a : withOwn (G).config ω mine wts = x.1.1 := (if_neg (Pair.low pass (by decide)).2).trans (if_pos rfl)
    have b : withOwn (G).config ω mine guardWts = (G).full x.2.1 (W.index string x) := (if_neg (Pair.low pass (by decide)).2).trans ((if_neg (by decide)).trans ((if_neg (low (by decide))).trans (update_self ..)))
    have d := lt x.1; obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 (only _ d)
    have e : owed = (((G).batch.rules.getD (W.model.branch x.1) {}).add (((((scrolls guard X Z).core (G).toPair).promised.getD (W.model.branch x.1) {})).add ⟨(((scrolls guard X Z).fills.getD (W.model.branch x.1) {})).held (G).toPair, []⟩)) :=
      congrArg (Props.add _) ((List.getD_eq_getElem _ _ (d.trans_eq (List.length_range.symm.trans (List.length_map _).symm))).trans ((List.getElem_map _).trans (by rw [List.getElem_range]; rfl)))
    rw [e, show (scrolls guard X Z).fills = [] by cases guard <;> rfl]
    have split {α} {a b c : List α} {z} (m : z ∈ a ++ (b ++ c)) : z ∈ a ++ b ∨ z ∈ c := List.mem_append.1 (List.append_assoc .. ▸ m)
    refine ⟨fun c m => ?_, fun c m => absurd (List.isEmpty_iff.1 u ▸ (split m).resolve_right List.not_mem_nil : c ∈ []) List.not_mem_nil⟩
    rcases split m with m | m
    · rcases of_decide_eq_true (List.all_eq_true.1 v c m) with z | z | rfl; · exact idle_ok z _
      swap
      · intro e _ ρ _
        have : withOwn (G).config ω mine (R.on T guard).told [] = 0 := (congrFun (if_pos (List.mem_cons_of_mem _ told)) []).trans zero
        simp [KL.zero, KL.one, leaf, sumT, Term.val, sumOver, prodF, Head.val, this]
      obtain ⟨q, z', rfl⟩ := List.mem_map.1 z
      intro e he ρ _
      have fit : In (q.2.map (Aff.val e)) (G).toPair.bare := RulesKit.inShape_val (rules _ (List.getElem_mem d) q z').2 he
      have := valid q z' e he
      simp only [stated, cube, sumT, Term.val, sumOver, prodF, Head.val, List.map, a, b, List.prod_cons, List.sum_cons, List.prod_nil, List.sum_nil, this]
      rw [Guarded.full, clip_in _ (Guarded.bare_in fit), if_pos fit]; simp
    · obtain ⟨c, m', rfl⟩ := List.mem_map.1 ((List.mem_append.1 m).resolve_right List.not_mem_nil)
      obtain ⟨-, -, -, -, -, reads, -⟩ := of_decide_eq_true (of_decide_eq_true pass).2.2.2.1.2
      refine (c.holds_reid _).2 ((c.holds_congr fun i j => ?_).2 ((W.carries string x).2 c m'))
      by_cases q : i = wts; · subst q; exact b
      have r : i ∈ (G).index.reads := List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, m', j⟩, decide_eq_true q⟩
      rw [update_of_ne q, comp_apply, show reidBy [(wts, guardWts)] i = i by simp [reidBy, List.lookup, beq_false_of_ne q]]
      exact (if_neg (Pair.based pass i (reads.1 r)).2).trans ((if_neg q).trans ((if_pos (reads.1 r)).trans (congrArg (Option.elim _ · _) ((k.2.2.2 ()).2 i r))))
  exact ⟨fun P sub a => (P.congr fun i m => if_neg (a i m)).1 ((all 0 rfl).sub sub), fun slot text _ _ mine m => all mine (by
    obtain ⟨_, m', rfl⟩ := Option.map_eq_some_iff.1 m; cases (Option.ite_none_right_eq_some.1 m').2
    exact (congrArg (fun k => ((Ends.Request.own _ _ slot k [] : ℤ) : ZMod p128)) key).trans (by simp [Ends.Request.own])),
    fun slot _ => ⟨(none ..).trans_lt (Nat.one_pos.trans_eq one.symm), all _ ((congrFun (update_self ..) []).trans ((congrArg (Nat.cast (R := ZMod p128)) (none ..)).trans Nat.cast_zero))⟩⟩
variable (W₀ : Spun.Witnesses (T.guarded M)) 
  (meets : (T.guarded M).model.Total ((T.guarded M).plansOf (X.plans T.pair) false) W₀.model ∧ ∀ s, ((T.guarded M).at s).safe.Total ((T.guarded M).plansOf (X.plans T.pair) true) (W₀.safe s))
include meets in
/-- Tables and index of the plan's honest side give the bond's. -/
theorem witnesses' : ∃ W : (G).Witnesses, (Spun.Valid.Meets (G) H W (R.Valid T guard M) ∧ (∀ m x t s, W.verdict m x t s = 0) ∧ ∀ m requests, W.admits m requests ↔ requests.length ≤ (G).slots) ∧
    (guard → ∀ s y z, y.2.1 = z.1 → W.index s y = W₀.index s (W₀.model.blank, z)) := by
  obtain ⟨-, some, root, -, two⟩ := of_decide_eq_true (Bool.and_eq_true_iff.1 ok).2
  have len : (G).once.rules.length = (G).batch.rules.length := (of_decide_eq_true (honest_plain (S := G) (Bool.and_eq_true_iff.1 ok).1 rfl rfl rfl).1.1).2.1
  obtain ⟨u, v⟩ := Bool.and_eq_true_iff.1 root
  have free {Gr σ} : (((scrolls guard X Z).core (G).toPair).side (G).toPair (!guard) |>.owed ((G).toPair.side !guard) false 0).Holds Gr σ 0 0 := ⟨fun c m => idle_ok (List.all_eq_true.1 v c m) _, fun c m => absurd (List.isEmpty_iff.1 u ▸ m) List.not_mem_nil⟩
  have few {requests : List ClientRequest} {n} (h : requests.length ≤ n ∨ requests = []) : requests.length ≤ n := h.elim id fun e => e ▸ n.zero_le
  cases guard
  · obtain ⟨a, fit, eq⟩ := exists_first two W₀.model.blank.1
    let W : (R.spun T false M).Witnesses := ⟨⟨W₀.model.branch, W₀.model.once, nofun, nofun, W₀.model.blank, nofun, nofun⟩, fun _ => ⟨0, 0, nofun, nofun, ⟨a, fit, trivial, nofun⟩, nofun, nofun⟩, 0, fun _ _ => ⟨trivial, nofun⟩, ⟨a, fit, trivial⟩, 0, fun _ r => r.length ≤ R.papers.slots, 0⟩
    have lt w : W.model.branch w < (R.on T false).part.rules.length := ((meets.1 w).1.trans_eq (List.length_map _)).trans_eq len
    exact ⟨W, ⟨⟨fun w => ⟨(meets.1 w).1, holds_ground (meets.1 w).2.1 rfl rfl, nofun⟩, fun _ _ => ⟨some.trans_eq (List.length_map _).symm, free, nofun⟩, by simpa [Root.Valid] using eq.swap,
      fun s x _ r valid k => batch_met owed yes ok W (fun _ _ _ _ => rfl) lt s x valid r (few k)⟩, fun _ _ _ _ => rfl, fun _ _ => .rfl⟩, nofun⟩
  · obtain ⟨a, fit, eq⟩ := exists_first two W₀.blank.1
    let W : (R.spun T true M).Witnesses := ⟨⟨0, 0, nofun, nofun, ⟨a, fit, trivial⟩, nofun, nofun⟩, fun s => ⟨(W₀.safe s).branch, (W₀.safe s).once, nofun, nofun, (W₀.safe s).blank, nofun, nofun⟩,
      fun s x => W₀.index s (W₀.model.blank, x.2), fun s x => W₀.carries s (W₀.model.blank, x.2), W₀.blank, 0, fun _ r => r.length ≤ R.papers.slots, 0⟩
    exact ⟨W, ⟨⟨fun _ => ⟨some.trans_eq (List.length_map _).symm, free, nofun⟩, fun s w => ⟨(meets.2 s w).1, (meets.2 s w).2.1, nofun⟩, eq,
      fun s x _ r valid k => batch_met owed yes ok W (fun _ _ _ _ => rfl) (fun _ => some.trans_eq len) s x valid r (few k)⟩, fun _ _ _ _ => rfl, fun _ _ => .rfl⟩, fun _ s _ _ e => congrArg (W₀.index s ⟨_, ·⟩) (Subtype.ext e)⟩
include meets in
theorem witnesses : ∃ W : (G).Witnesses, Spun.Valid.Meets (G) H W (R.Valid T guard M) ∧ (∀ m x t s, W.verdict m x t s = 0) ∧ ∀ m requests, W.admits m requests ↔ requests.length ≤ (G).slots :=
  (witnesses' owed yes ok W₀ meets).imp fun _ => And.left
/-- **B5.** Whatever tables and index meet the rules: at every pair of stacks with equal rows the clients of a bond are served and bit checks answered in every run, and both commitments, their proofs, the bonds, receipts and reports
show nothing but what is told, to one simulator for all pairs. No batch of the plan is in this view. -/
theorem serves (blind : ∀ rows, clip T.pair.guard.shape rows = rows → (M.Shaped (clip T.pair.bare rows) ↔ M.Shaped rows)) (W : (G).Witnesses) (k : Spun.Valid.Meets (G) H W (R.Valid T guard M)) (batches queries bitChecks) (x) (valid : R.Valid T guard M x)
    (few : batches ≤ (scrolls guard X Z).serves (G).toPair) :
    (ZeroKnowledgeBy (Spun.Valid.kernel (G) H W () (R.Valid T guard M)).simulator (((Spun.Valid.kernel (G) H W () (R.Valid T guard M)).service x).underRule endRule) ((G).tells W x) ⟨W.admits, batches, queries, bitChecks⟩
      (closedError (1 / 2 ^ 180) (2 ^ 24) most batches queries + 1 / 2 ^ 250) ∧ ((∀ m x t s, W.verdict m x t s = 0) → ∀ x', (G).tells W x = (G).tells W x')) ∧
    let A := (G).bitCheckedService H W batches queries bitChecks
    HoldsInEveryRun ((ruledBitCheck A).service x.2 x.1) A.limits fun hash view => (ruledBitCheck A).ServesClients x.2 x.1 hash (view.onRequests fun _ => id) ∧ (ruledBitCheck A).ServesBits x.2 x.1 hash (view.onRequests fun _ => id) := by
  obtain ⟨⟨pass, -, -, granted⟩, each, -⟩ := Root.settled owed yes (if guard then fun _ => True else M.Format) (if guard then M.Shaped else fun _ => True)
  have h := (Bool.and_eq_true_iff.1 ok).1
  obtain ⟨⟨a, b, d, e⟩, rare, guess, u, v, y, z⟩ := honest_plain (S := G) h rfl rfl rfl
  simp only [Klv.honest, KL.Klv.efforts, KL.Klv.measured, Bool.and_eq_true, decide_eq_true_eq] at h
  have := Spun.Valid.serves (S := G) () pass a (fun s => ⟨(each s).1, ⟨Guarded.fed pass granted s⟩⟩) k ⟨fun s => (each s).2.1, fun rows c => ⟨by cases guard; exacts [.rfl, blind rows c], fun _ w => funext₃ fun _ _ _ => congrArg (Equal R.pairs w) (clip_clip _ _)⟩⟩
    b e h.2.1.1 d batches queries bitChecks x valid
  refine ⟨⟨fun run => (this.1 run).imp_left (·.trans (add_le_add_left (leak_closed (System.overload_zero («H» := (H).toPlans) batches few) v (y.trans h.1.2.2.2.2) queries rare guess u z) _)), fun none x' => funext fun _ => ?_⟩, this.2⟩
  simp only [Spun.tells, Spun.reports, show W.verdict = fun _ _ _ _ => 0 from funext₃ fun _ _ _ => funext (none _ _ _)]; rfl
omit owed ok in
/-- Without links, and on one-time files that begin with 0, the program is this service's client's check and bit check. -/
theorem runs (W : (G).Witnesses) (batches queries bitChecks log root own) (f : Shared) (x : Client) (evidence : List ByteArray) (zero : ∀ a ∈ [f.weights, f.guardWeights], (Quick.Run.L (a.extract 0 1)).head? = some 0) :
    let c := order guard (root, own); let A := ruledBitCheck ((G).bitCheckedService H W batches queries bitChecks); let B := A.bitCheck () false; let files := f.files c.2 x.2.2
    R.verifier T Y guard log root own f (none, none) x evidence = ((A.verify () c.1 x.1 x.2.1 files).evaluate blake2b && ((B.read c (B.shared files) (evidence.map Quick.Run.L)).evaluate blake2b (B.slot files)).isSome) := by
  intro c A B files
  have := plainOn_eq (R.on T guard) (1 / 2 ^ 128) perCheck R.proofs (R.rest T Y guard) _ ((G).bitCheckKinds H) id ((G).staff H W) ((G).lots H) (fun _ _ _ => none) ((G).terms H W batches queries bitChecks) ((G).papers H W) W.blank ((G).bitChecking H W)
    log c.1 c.2 f [x] evidence x.2.2
  unfold spunSystem spunBitCheck at this; rw [show (before _ _ _ _ (R.rest T Y guard)).isSome = true from yes] at this
  have e : linkedOn (R.on T guard) (R.ahead T Y guard) log c.1 c.2 f (none, none) [x] evidence = plainOn (R.on T guard) (R.ahead T Y guard) log c.1 c.2 f [x] evidence := by
    simp only [linkedOn, plainOn, checkedLinked, Klv.checked, File.linked, zero _ (.head _), zero _ (.tail _ (.head _)), if_true, told_eq]
  exact (congrArg (fun s : List Bool × Option (List (ℕ × ℕ)) => s.1.headD false && (s.2.bind (·.lookup _)).isSome) e).trans (congrArg₂ (· && ·) (congrArg (List.headD · false) this.1) (congrArg (fun v : ℕ → Option ℕ => (v _).isSome) this.2.2))
omit owed yes in
/-- A copy serves some bonds, and each stack of the plan has a root with equal rows. -/
theorem some_root : 0 < (scrolls guard X Z).serves (R.on T guard).pair ∧ ∀ s : Rows, ∃ y, clip (R.half guard).shape y = y ∧ if guard then Equal R.pairs y s else Equal R.pairs s y := by
  obtain ⟨h, c⟩ := Bool.and_eq_true_iff.1 ok; obtain ⟨-, -, -, -, two⟩ := of_decide_eq_true c
  simp only [Klv.honest, KL.Klv.efforts, KL.Klv.measured, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.2.2.1, fun s => ?_⟩
  cases guard <;> obtain ⟨y, u, v⟩ := exists_first two s
  exacts [⟨y, u, by simpa using v.swap⟩, ⟨y, u, v⟩]
end KL.Bond
