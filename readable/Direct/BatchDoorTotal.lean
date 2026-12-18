-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest list of readers, and the filling that serves them. -/
import Direct.BatchDoorJoint
import Direct.BaseWorld
import KL.BridgeOnto
noncomputable section
open scoped Classical
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bridge Function
open KL.Klv hiding owning
open Direct (Arrays owning owns_owning Coherent baseWorld baseWorld_based)
local notation "Z" => ZMod HashCore.F128.p128

/-- All who are served: clients in the relation, and a reader of bits for each slot. -/
def readers {p} [Big p] (S : Guarded p) (m : S.Mode) (w : S.Weights) (texts : Texts) (verdict : ℕ → ℕ) : List (Leaves (ZMod p)) :=
  (texts.zipIdx.filterMap fun q => if S.relation w m q.1.1 q.1.2 then S.input m q.2 q.1.1 q.1.2 else none) ++
    (List.range S.slots).map fun i => S.reading m i (verdict i)
theorem mem_readers {p} [Big p] {S : Guarded p} {m w texts verdict a} : a ∈ readers S m w texts verdict ↔ (∃ i, ∃ t ∈ texts[i]?,
    S.relation w m t.1 t.2 ∧ S.input m i t.1 t.2 = some a) ∨ ∃ i < S.slots, S.reading m i (verdict i) = a := by
  simp only [readers, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_range, Option.ite_none_right_eq_some, List.mem_zipIdx_iff_getElem?]
  exact or_congr_left ⟨fun ⟨q, a, b⟩ => ⟨q.2, q.1, a, b⟩, fun ⟨i, t, a, b⟩ => ⟨(t, i), a, b⟩⟩
theorem met_of_readers {p} [Big p] {S : Guarded p} {P : PairPlans} (some : 0 < S.slots) {W : S.Witnesses} {x m r} (zero : W.model.branch x.1 = 0) (short : List.length r ≤ S.slots) :
    let t := System.texts r; (∀ i, W.verdict m x t i < S.verdicts) → (∀ a ∈ readers S m x.1 t (W.verdict m x t), (P.owed S.toPrograms true 0).Holds S.toGround
      (withOwn S.config (S.beside true (S.batchData m) x.1 (update (W.batch m x t) guardWts x.2.1)) a) 0 0) → S.Met P W x m r := fun few batch => by
  have h a b := batch a (mem_readers.2 b)
  unfold Guarded.Met; rw [zero]
  refine ⟨short, fun Q s n => ?_, fun i t a b c d => h _ (.inl ⟨i, t, a, b, d⟩), fun i lt => ⟨few .., h _ (.inr ⟨i, lt, rfl⟩)⟩⟩
  have := h _ (.inr ⟨0, some, rfl⟩)
  exact (Q.congr fun i u => if_neg (n i u)).1 ⟨fun c u => this.1 c (s.1 u), fun c u => this.2 c (s.2 u)⟩
theorem meets_of_readers {p} [Big p] {S : Guarded p} {P : PairPlans} (x₀ : S.Secrets) (some : 0 < S.slots) (one : S.once.rules ≠ [] ∧ S.guard.once.rules ≠ [])
    (model : ∀ w, ∃ ω, ((S.plansOf P false).owed S.model.toPrograms false 0).Holds S.model.toGround (S.model.beside false S.onceData w ω) 0 0)
    (safe : ∀ s, ∃ ω, ((S.plansOf P true).owed S.safe.toPrograms false 0).Holds S.safe.toGround (S.safe.beside false S.guardData s ω) 0 0)
    (places : S.Mode → Texts → Prop) (empty : ∀ m, places m []) (said : S.Mode → S.Secrets → Texts → ℕ → ℕ) (few : ∀ m x t i, said m x t i < S.verdicts)
    (batch : ∀ m (x : S.Secrets) t, t.length ≤ S.slots → places m t → ∃ ω, ∀ a ∈ readers S m x.1 t (said m x t), (P.owed S.toPrograms true 0).Holds S.toGround
      (withOwn S.config (S.beside true (S.batchData m) x.1 (update ω guardWts x.2.1)) a) 0 0) :
    ∃ W : S.Witnesses, S.Meets P W ∧ (∀ m r, W.admits m r ↔ r.length ≤ S.slots ∧ places m (System.texts r)) ∧ W.verdict = said := by
  choose o model using model; choose g safe using safe; choose! ω batch using batch
  refine ⟨⟨{ branch _ := 0, once := o, batch := nofun, admits := nofun, blank := x₀.1 }, { branch _ := 0, once := g, batch := nofun, admits := nofun, blank := x₀.2 },
    ω, fun m r => r.length ≤ S.slots ∧ places m (System.texts r), said⟩, ⟨fun w => ⟨?_, model w, nofun⟩, fun s => ⟨?_, safe s, nofun⟩, fun x m r k => ?_⟩,
    fun _ _ => .rfl, rfl⟩
  · exact (List.length_pos_iff.2 one.1).trans_eq (List.length_map _).symm
  · exact (List.length_pos_iff.2 one.2).trans_eq (List.length_map _).symm
  have k : r.length ≤ S.slots ∧ places m (System.texts r) := k.elim id fun e => e ▸ ⟨Nat.zero_le _, empty m⟩
  exact met_of_readers some rfl k.1 (few _ _ _) (batch m x _ ((List.length_map _).trans_le k.1) k.2)

/-! ## Rules read own arrays inside their shapes -/
def topOf : Spec.Ix → ℕ | .num n => n | .on vs => KL.volume (KL.tops vs) - 1
variable (T : Ends.Terms) (own : Shapes)
def exInside : Spec.Ex → Bool
  | .leaf n ixs => n.kind = .own → ∃ q ∈ own, T.keys.getD ((own.map (·.1)).idxOf q.1) "" = n.key ∧ List.Forall₂ (topOf · ≤ ·) ixs q.2
  | .add a b | .mul a b => exInside a && exInside b
  | .sum _ a => exInside a
  | _ => true
def ownInside (R : Rules) : Bool := R.zero.all (exInside T own) && (R.bits.map (·.1.table) ++ R.within.map (·.1)).all (·.kind ≠ .own)
variable {T own} {W : Spec.World} {a a' : Arrays}
theorem le_topOf {e} (he : Ok e) : ∀ i : Spec.Ix, i.val e ≤ topOf i
  | .num _ => le_rfl
  | .on vs => Nat.le_sub_one_of_lt (by rw [Ix.val_on, val_radix]; exact flat_lt (Ok.tops he vs))
theorem owning_other {n} (h : n.kind ≠ .own) : owning W a n = W n := funext fun _ => if_neg h
theorem val_inside {W' : Spec.World} (h : ∀ n l, (n.kind = .own → ∃ q ∈ own, T.keys.getD ((own.map (·.1)).idxOf q.1) "" = n.key ∧ In l q.2) → W n l = W' n l) :
    ∀ (x : Spec.Ex) (e), exInside T own x → Ok e → x.val W e = x.val W' e
  | .num _, _, _, _ | .tie .., _, _, _ => rfl
  | .add x y, e, k, he | .mul x y, e, k, he => have k := Bool.and_eq_true_iff.1 k; congrArg₂ _ (val_inside h x e k.1 he) (val_inside h y e k.2 he)
  | .sum v x, e, k, he => Finset.sum_congr rfl fun i m => val_inside h x _ k (he.update (Nat.le_of_lt_succ (Finset.mem_range.1 m)))
  | .leaf n ixs, e, k, he => h _ _ fun o => let ⟨q, m, u, v⟩ := of_decide_eq_true k o
      ⟨q, m, u, List.forall₂_map_left_iff.2 (v.imp fun i _ => (le_topOf he i).trans)⟩
theorem hold_inside (h : Inside own (leavesOf T (own.map (·.1)) a) (leavesOf T (own.map (·.1)) a')) {R : Rules} (k : ownInside T own R)
    (x : R.Hold (owning W a)) : R.Hold (owning W a') := fun e he => by
  simp only [ownInside, Bool.and_eq_true, List.all_eq_true, List.forall_mem_append, List.forall_mem_map, decide_eq_true_eq] at k
  refine ⟨fun z m => val_inside (W := owning W a) (fun n l y => ?_) z e (k.1 z m) he ▸ (x e he).zero z m, fun q m => ?_, fun q m => ?_⟩
  · unfold owning; split; swap; · rfl
    obtain ⟨q, m, u, v⟩ := y ‹_›; have := h q m l v
    simp only [leavesOf, u] at this; rw [this]
  · simpa only [Spec.Cell.bits, owning_other (k.2.1 q m)] using (x e he).bits q m
  · simpa only [owning_other (k.2.2 q m)] using (x e he).within q m

/-- One number is 1, and only a reader of bits has a verdict. -/
def OneSeat (slots : ℕ) (used : ℕ → Prop) (a : Arrays) : Prop := ∃ i < slots, ∃ bits : Bool, (∀ j,
  a "number" [j] = (if j = i ∧ ¬bits then 1 else 0) ∧ a "reveal" [j] = if j = i ∧ bits then 1 else 0) ∧ (¬bits → a "verdict" [] = 0 ∧ used i)
theorem tensors_small (kind laid) (w : List ℕ → Z) (i k l) : 2 * |tensors kind laid w i k l| < Spec.prime := least_small prime_eq _
/-- Fulfils, with a filling that also meets Q', which gives Q and reads no own array. -/
structure FulfilsIf {p} (Q Q' : Spec.World → Prop) (q : Branch × Branch.Honest) (M : Modes p) (E : M.Mode → Spec.Data) (places : M.Mode → Texts → Prop)
    (said : M.Mode → Tensors → Tensors → Texts → ℕ → ℕ) (Y : Ends.Terms) (slots verdicts : ℕ) : Prop extends Fulfils q M E places said Y slots verdicts where
  more : ∀ L w g texts, q.2.Valid w → q.2.Shaped g → texts.length ≤ slots → places L texts → Fills (·.kind = .cell) fun W => Based (q.1.data ++ E L) W →
    W.weights = w → W.guard = g → ∀ own, ((∃ i, ∃ text ∈ texts[i]?, q.1.claim w text.1 text.2 ∧ own = M.own L (request text.1 text.2) i) ∨
      ∃ i < slots, own = unveilOwn i (said L w g texts i)) → Owns Y W own → (q.1.rules.Hold W ∧ q.2.promised.Hold W) ∧ Q' W
  (le : ∀ W, Q' W → Q W) (blind : ∀ W a a', Q' (owning W a) → Q' (owning W a'))
theorem fulfils_if {p q} {M : Modes p} {E places said Y s v} (h : Fulfils q M E places said Y s v) : FulfilsIf (fun _ => True) (fun _ => True) q M E places said Y s v :=
  ⟨h, by simpa only [and_true] using h.batch, fun _ => id, fun _ _ _ => id⟩
namespace Job
variable (J : Job) (T : Papers) (L : Setup) (N : Meaning)
/-- **What the honest prover has**: weights in the format, and a filling within the promised bounds for all in the list. -/
def Filled (σ : Leaves Z) : Prop := let R := Listed (holders T) T.part.own (σ roll)
  J.b.Format (weightsAt L (σ wts)) ∧ J.Served T L (J.b.rules ++ J.H.promised) J.kept σ R ∧
    ∀ a, R a → ∃ own, OneSeat T.slots (∃ m t, J.places m t ∧ · < t.length) own ∧ Inside T.part.own (leavesOf T.terms T.own own) a
def Neatly (σ : Leaves Z) : Prop := J.Filled T L σ ∧ Tidy L.tidy (σ wts)
structure Fills : Prop where
  (fulfils : FulfilsIf J.met J.kept (J.b, J.H) J.M J.E J.places J.said T.terms T.slots T.verdicts) (empty : ∀ m, J.places m [])
  (valid : ∀ w, N.Format w → J.H.Valid (weightsAt L w)) (shaped : ∀ s, N.Shaped s → J.H.Shaped (guardAt L s))
  (held : ∀ m r i, ∃ j ≤ i, ∀ key ∈ ["number", "reveal", "verdict"], J.M.own m r i key = r.own T.terms j key)
  room : T.classes = 42 ∧ 0 < T.slots
/-- The promises. -/
def vow : Props := anyProps ((roll, rollShape (holders T) T.part.own) :: J.shared T) (J.Neatly T L)
def mine : Props := anyProps ((roll, rollShape (holders T) T.part.own) :: T.part.own) fun σ : Leaves Z => Listed (holders T) T.part.own (σ roll) σ
/-- The one-time programs have witnesses. -/
def Once (S : Guarded HashCore.F128.p128) (P : PairPlans) : Prop := (S.once.rules ≠ [] ∧ S.guard.once.rules ≠ []) ∧
  (∀ w, ∃ ω, ((S.plansOf P false).owed S.model.toPrograms false 0).Holds S.model.toGround (S.model.beside false S.onceData w ω) 0 0) ∧
  ∀ s, ∃ ω, ((S.plansOf P true).owed S.safe.toPrograms false 0).Holds S.safe.toGround (S.safe.beside false S.guardData s ω) 0 0
/-- All that the way back asks beside the function's side. -/
structure Backed (P : PairPlans) : Prop where
  (data : ∀ m, Coherent (J.b.data ++ J.E m)) (near : ownInside T.terms T.part.own (J.b.rules ++ J.H.promised))
  (rules : T.part.rules = [J.rule T L]) (promised : P.promised = [(J.vow T L).add (mine T)]) (once : Once (J.system T N) P)
variable {J T L N}
theorem Placed.filled (a : J.Placed T L) (σ τ) (i : Inside ((roll, rollShape (holders T) T.part.own) :: J.shared T) σ τ) (h : J.Filled T L σ) : J.Filled T L τ :=
  have e c (k : Listed _ _ (τ roll) c) := k.congr (fun l j => (i _ (.head _) l j).symm) fun _ _ _ _ => rfl
  ⟨by unfold weightsAt; rw [← a.lies.weights, ← clip_congr (i _ (.tail _ (.head _))), a.lies.weights]; exact h.1,
    a.reads _ _ _ _ (fun q m => i q (.tail _ m)) e h.2.1, fun c k => h.2.2 c (e c k)⟩
theorem Placed.neatly (a : J.Placed T L) (σ τ) (i : Inside ((roll, rollShape (holders T) T.part.own) :: J.shared T) σ τ) (h : J.Neatly T L σ) : J.Neatly T L τ :=
  ⟨a.filled _ _ i h.1, by rw [← a.lies.tidy, ← clip_congr (i _ (.tail _ (.head _))), a.lies.tidy]; exact h.2⟩
theorem Placed.vow_iff (a : J.Placed T L) {G σ ρ now} : (J.vow T L).Holds G σ ρ now ↔ J.Neatly T L σ := anyProps_iff a.neatly
theorem mine_iff {G} {σ : Leaves Z} {ρ now} : (mine T).Holds G σ ρ now ↔ Listed (holders T) T.part.own (σ roll) σ :=
  anyProps_iff fun _ _ i k => k.congr (i _ (.head _)) fun q m => i q (.tail _ m)
/-- One batch, filled for any weights, safeguards and places among which it lies. -/
theorem Placed.batch {P N'} (fit : J.Placed T L) (f : J.Means T L N) (ful : J.Fills T L N') (back : J.Backed T L N P) {Valid Shaped places} : let S := J.system T N
    FulfilsIf J.met J.kept (J.b, { J.H with Valid, Shaped }) J.M J.E places J.said T.terms T.slots T.verdicts → ∀ m (x : S.Secrets) t, Valid (weightsAt L x.1.1) → Shaped (guardAt L x.2.1) →
    places m t → t.length ≤ T.slots → J.places m t → ∃ ω, ∀ a ∈ readers S m x.1 t (J.said m (weightsAt L x.1.1) (guardAt L x.2.1) t), (P.owed S.toPrograms true 0).Holds S.toGround
      (withOwn S.config (S.beside true (S.batchData m) x.1 (update ω guardWts x.2.1)) a) 0 0 := by
  intro S more m x t valid shaped lies few placed
  obtain ⟨V, small, fills⟩ := more.more m _ _ t valid shaped few lies
  generalize e : readers S m x.1 t _ = all
  have len : all.length ≤ holders T := by
    rw [← e]; unfold readers; rw [List.length_append]; refine le_trans (add_le_add (List.length_filterMap_le ..) le_rfl) ?_
    simp only [List.length_zipIdx, List.length_map, List.length_range, holders, ful.room.1]
    have : S.slots = T.slots := rfl
    omega
  refine ⟨fun _ => clip (rollShape (holders T) T.part.own) (rollOf T.part.own all), fun a u => ?_⟩
  set τ := S.beside true (S.batchData m) x.1 _ with hτ
  have r : τ roll = clip _ (rollOf T.part.own all) := (if_neg (by decide)).trans ((if_neg (fit.hid _ (by simp))).trans (update_of_ne (by decide) ..))
  have w : τ wts = x.1.1 := if_pos rfl
  have s : τ guardWts = x.2.1 := (if_neg (by decide)).trans ((if_neg (fit.hid _ (by simp))).trans (update_self ..))
  have is {c} : Listed (holders T) T.part.own (τ roll) c ↔ _ := r ▸ listed_rollOf len (List.ne_nil_of_mem u)
  let W : Spec.World := fun k => if k.kind = .cell then V k else baseWorld (J.b.data ++ J.E m) (weightsAt L x.1.1) (guardAt L x.2.1) 0 k
  have data := back.data m
  have based c : Based (J.b.data ++ J.E m) (owning W c) := have B := baseWorld_based (own := 0) data (tensors_small _ _ x.1.1) (tensors_small _ _ x.2.1)
    ⟨fun k l => by unfold owning W; split; exact least_small prime_eq _; split; exacts [small .., B.small ..],
      fun q v l i => by rw [owning_other (by simp [data.kind q v])]; exact (congrFun (if_neg (by simp [data.kind q v])) l).trans (B.data q v l i)⟩
  have real c (v : c ∈ all) : ∃ y, OneSeat T.slots (∃ m t, J.places m t ∧ · < t.length) y ∧ Inside T.part.own (leavesOf T.terms T.own y) c ∧
      (J.b.rules ++ J.H.promised).Hold (owning W y) ∧ J.kept (owning W y) := by
    have go (y : String → List ℕ → ℤ) q := And.imp_left (And.elim Bridge.hold_append)
      (fills (owning W fun k l => y k l) (fun k z => (owning_other (by simp [z])).trans (if_pos z)) (based _) rfl rfl y q owns_owning)
    rcases mem_readers.1 (e ▸ v) with ⟨i, y, z, ⟨claim, -⟩, j⟩ | ⟨i, lt, rfl⟩
    · obtain ⟨_, j', rfl⟩ := Option.map_eq_some_iff.1 j; obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 j'
      obtain ⟨n, le, k⟩ := ful.held m (request y.1 y.2) i
      have lt := le.trans_lt (List.getElem?_eq_some_iff.1 z).1
      exact ⟨_, ⟨n, lt.trans_le few, false, by simp [k, Request.own], fun _ => ⟨by simp [k, Request.own], m, t, placed, lt⟩⟩, fun _ _ _ _ => rfl,
        go _ (.inl ⟨i, y, z, (congrFun₂ (f.claim _) _ _).mp claim, rfl⟩)⟩
    · exact ⟨_, ⟨i, lt, true, by simp [unveilOwn]⟩, fun q k l _ => (congrFun (reading_eq fit.told (List.mem_map_of_mem k)) l).symm, go _ (.inr ⟨i, lt, rfl⟩)⟩
  have served : J.Served T L (J.b.rules ++ J.H.promised) J.kept τ (Listed (holders T) T.part.own (τ roll)) :=
    ⟨m, fun q v l _ => congrFun ((if_neg fun z : q.1 = wts => fit.hid wts (by simp) (z ▸ fit.base q v)).trans (if_pos (fit.base q v))) l, W, w ▸ rfl, s ▸ rfl,
      fun c v => let ⟨_, v, i⟩ := is.1 v; let ⟨_, _, j, k⟩ := real _ v; ⟨⟨based c, hold_inside (j.trans i) back.near k.1⟩, ful.fulfils.blind _ _ _ k.2⟩⟩
  have rule := rollRule_holds (G := S.toGround) (ρ := 0) (now := 0) (fit.reads (rules := J.b.rules)) fit.apart len u r (fun _ _ _ _ => rfl)
    (served.imp fun _ => .imp_right (.imp fun _ v => ⟨v.1, v.2.1, fun c k => (v.2.2 c (is.2 k)).imp (.imp_right (Model.hold_append · |>.1)) (ful.fulfils.le _)⟩))
  rw [Plans.owed, show (S.part true).rules = _ from back.rules, if_pos rfl, back.promised]
  refine Props.holds_add.2 ⟨rule, Props.holds_add.2 ⟨fit.vow_iff.2 (fit.neatly τ _ (fun q k l _ => congrFun (if_neg ?_).symm l)
    ⟨⟨f.format _ x.1.2.2, served, fun c v => ?_⟩, f.tidy _ x.1.2.2⟩), mine_iff.2 ((rollRule_iff fit.reads).1 rule).1⟩⟩
  · exact (List.mem_cons.1 k).elim (· ▸ fit.apart.roll) (fit.apart.shared q · |>.1)
  · obtain ⟨_, v, i⟩ := is.1 v; obtain ⟨y, z, j, -⟩ := real _ v; exact ⟨y, z, j.trans i⟩
theorem Placed.total {P} (fit : J.Placed T L) (f : J.Means T L N) (ful : J.Fills T L N) (back : J.Backed T L N P) : let S := J.system T N
    ∀ _ : S.Secrets, ∃ W : S.Witnesses, S.Meets P W ∧ (∀ m r, W.admits m r ↔ r.length ≤ T.slots ∧ J.places m (System.texts r)) ∧
      ∀ m x, W.verdict m x = J.said m (weightsAt L x.1.1) (guardAt L x.2.1) := fun x₀ =>
  (meets_of_readers x₀ ful.room.2 back.once.1 back.once.2.1 back.once.2.2 J.places ful.empty (fun m x => J.said m (weightsAt L x.1.1) (guardAt L x.2.1))
    (fun _ _ _ _ => ful.fulfils.verdict ..) fun m x t few placed => fit.batch f ful back ful.fulfils m x t (ful.valid _ x.1.2.2) (ful.shaped _ x.2.2.2) placed few placed).imp
    fun _ k => ⟨k.1, k.2.1, congrFun₂ k.2.2⟩
end Job
end Readable.Roll
