-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysLend.lean: kits with one model side as a band of troupes; the stacks lend their copies. After KL/StarServe. -/
import KL.KeysTroupe
import KL.KeysRooms
import KL.StarServe
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 KL.Final
section
variable {p : ℕ} [Big p]
theorem System.SameOnce.word {A B : System p} (k : A.SameOnce B) : (A.codeAt true = B.codeAt true ∧ A.rows = B.rows ∧ A.tail = B.tail) ∧ A.wordOf = B.wordOf ∧
    ∀ (w : A.Weights) (w' : B.Weights) τ i, w.1 = w'.1 → B.CpIndex w' τ i → A.CpIndex w τ i := by
  obtain ⟨⟨⟩, ⟨⟩, rfl⟩ := A; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := B; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, -⟩ := k
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, fun ⟨_, _⟩ ⟨_, _⟩ _ _ e h => by cases e; exact h⟩
/-- A one-time proof passes beside other data that its program doesn't list. -/
theorem System.lent_data {B : System p} (b : B.accepts) {H W} (plans : H.accepts B.toPrograms) (one : B.OneSetting) (total : B.Total H W) (name) {data F} (same : ∀ i ∈ B.once.book.base, data i = B.onceData i)
    {w : B.Weights} {w' : System.Weights { B with onceData := data, Format := F }} (e : w'.1 = w.1) (d s next) : let A : System p := { B with onceData := data, Format := F }; let τ := B.tailOf H d
    (∀ index, A.CpIndex w' (τ 1) index → next [(name, ⟨(A.codeAt true).n, 16 * A.rows⟩, column A.rows (A.wordOf (τ 1) w'.1))] (index, [])) →
      (A.renamed name).Accepts s ⟨w', τ 0, fun _ _ => column B.rows (B.wordOf (τ 1) w.1), fun _ => B.attemptOnce H W false w d⟩ 1 next := by
  intro A τ h
  obtain ⟨w, a⟩ := w; obtain ⟨w', _⟩ := w'; cases e
  obtain ⟨u, v, t⟩ := System.once_accepts b plans one total name s ⟨_, a⟩ d (next := next) fun i ⟨x, e⟩ => h i ⟨x, e⟩
  refine ⟨u, v, fun point second l => ⟨(t point second l).1, ?_⟩⟩
  have := (t point second l).2
  change Iop.Verifier.Accepts _ _ (B.proofOnce (B.tie false second) _ _) _ _ at this
  rw [← System.proofOnce_data (F := F) (System.runs b) same false second] at this
  exact this
namespace Troupe
variable {I : Type} (C : Troupe p I)
/-- The two stacks of a troupe, without the string. -/
def modelStack {Root : Type} (root : Root → C.S.model.Weights) (blank : Root) : Stack p := ⟨Root, C.S.model, C.S.plansOf C.H false, C.W.model, root, blank, false⟩
def guardStack (blank : C.S.Bare) : Stack p := ⟨C.S.Bare, (C.S.at []).safe, C.S.plansOf C.H true, C.W.safe [], fun s => (C.W.load [] (C.W.model.blank, s)).2, blank, true⟩
variable {C} {w b n once : ℕ} {g ε : ℝ≥0∞}
theorem Steady.firm (r : C.Steady w b n g ε) (cheap : C.S.toPair.sizes.start ≤ once) {Root} (root : Root → _) (blank blank') : (C.modelStack root blank).Firm w once ε ∧ (C.guardStack blank').Firm w once ε := by
  have k := r.1 [] (root blank, blank')
  obtain ⟨certs, tails, h, le⟩ := k.base.2
  obtain ⟨tailed, -⟩ := of_decide_eq_true h.hopes
  have a := Guarded.sides k.base.1.passes; have b := k.sides; have one := k.base.1.settled; have c : C.S.model.OneSetting := ⟨one.1.1, nofun⟩
  have long := C.S.lengths; have wide : C.S.widest ≤ w := k.small.1
  refine ⟨⟨a.1, b.1, c, k.once.1, long.1.trans wide, (le_self_add.trans le_self_add).trans cheap, fun x point => ((tails.tails.mean false (C.W.model.branch (root x)) fun d => ?_).trans (up_mono le_self_add)).trans le⟩,
    ⟨a.2, b.2, one.2, k.once.2, long.2.1.trans wide, (le_add_self.trans le_self_add).trans cheap, fun x point =>
      (((tails.side true).mean false ((C.W.safe []).branch ((C.guardStack blank').root x)) fun d => ?_).trans (up_mono le_add_self)).trans le⟩⟩
  · obtain ⟨q, t, -⟩ := System.cp_core_once (ω := C.W.model.once (root x)) (w := root x) a.1 b.1 d (digestBytes point) false
    exact (System.once_dropped a.1 b.1 c k.once.1 _ _ _).trans
      (System.tails_run (b := false) (tails := tails.side false) a.1 b.1 (k.once.1 _).1 h.overflow (tailed false) c.1 q t rfl fun P sub _ => (k.once.1 _).2.1.sub sub)
  · obtain ⟨q, t, -⟩ := System.cp_core_once (S := (C.S.at []).safe) (ω := (C.W.safe []).once ((C.guardStack blank').root x)) (w := (C.guardStack blank').root x) a.2 b.2 d (digestBytes point) false
    exact (System.once_dropped (S := (C.S.at []).safe) a.2 b.2 one.2 k.once.2 _ _ _).trans
      (System.tails_run (S := (C.S.at []).safe) a.2 b.2 (k.once.2 _).1 h.overflow (tailed true) one.2.1 q t rfl fun P sub _ => (k.once.2 _).2.1.sub sub)
end Troupe
end
theorem System.retaped {A : System p128} {H : Plans} (u : A.accepts) (v : H.accepts A.toPrograms) {a b} (y : Tape p128 a b) : A.tailOf H (Tied.retape [A.tail - 1, A.rows - 1] y) 1 = tapeLeaf y 1 [A.tail - 1, A.rows - 1] := by
  obtain ⟨tail, two, room, -⟩ := of_decide_eq_true v; have rows := (of_decide_eq_true u).2.2.1
  exact Final.Proof.retape_leaf _ two (le_of_eq_of_le (by simp only [volume_cons]; erw [Nat.sub_add_cancel tail, Nat.sub_add_cancel rows]; exact congrArg _ (Nat.mul_one _)) room)
/-- Troupes on the first stack of the first. Each finds its string in the joined one. -/
def Band.of {last : ℕ} {I : Fin (last + 1) → Type} (C : ∀ k, Troupe p128 (I k)) {Root : Type} (root : ∀ k, Root → (C k).S.model.Weights) (blank : Root) (blanks : ∀ k, (C k).S.Bare) (trees : ℕ) : Band p128 :=
  let pieces := (List.finRange (last + 1)).flatMap fun k => (C k).S.index.pieces
  ⟨last + 1, I, C, (C 0).modelStack (root 0) blank, fun k => (C k).guardStack (blanks k), fun k x => (root k x.1, x.2), fun _ d => (Tied.retape [(C 0).S.model.tail - 1, (C 0).S.model.rows - 1] d.1, d.2),
    pieces, fun k s => (C k).S.index.pieces.map fun x => s.getD (pieces.idxOf x) [], trees⟩
section
variable {last : ℕ} {I : Fin (last + 1) → Type} {C : ∀ k, Troupe p128 (I k)} {Root : Type} {root : ∀ k, Root → (C k).S.model.Weights} {blank : Root} {blanks : ∀ k, (C k).S.Bare} {trees w b n : ℕ} {g ε : ℝ≥0∞}
theorem Band.of_pieces {once} (cheap : ∀ k, (C k).S.toPair.sizes.start ≤ once) : (Band.of C root blank blanks trees).pieces.length ≤ (last + 1) * once := by
  refine (List.length_flatMap.trans_le (List.sum_le_card_nsmul _ once (List.forall_mem_map.2 fun k _ => le_trans ?_ (le_add_self.trans (cheap k))))).trans_eq (by simp)
  simp [Index.pieces, Index.counts, List.length_flatMap]
end
namespace Troupe
variable {I J : Type} {C : Troupe p128 I} {B : Troupe p128 J} {w b n : ℕ} {g ε : ℝ≥0∞} (r : C.Steady w b n g ε) (r' : B.Steady w b n g ε) (same : C.S.model.SameOnce B.S.model)
  {Root : Type} {root : Root → B.S.model.Weights} {blank : Root} {blank' : C.S.Bare} {x : Root} {y : C.Secrets} (one : y.1.1 = (root x).1) (deaf : ∀ s, (C.W.load s y).2.1 = (C.W.load [] (C.W.model.blank, y.2)).2.1)
  (d : B.S.model.Drawn (B.S.plansOf B.H false)) (e : C.S.safe.Drawn (C.S.plansOf C.H true))
abbrev moved : C.S.model.Drawn (C.S.plansOf C.H false) := Tied.retape [B.S.model.tail - 1, B.S.model.rows - 1] d
include r same
theorem Steady.lent_tail : C.S.model.tailOf (C.S.plansOf C.H false) (moved d) 1 = B.S.model.tailOf _ d 1 := by
  have := System.retaped (A := C.S.model) (H := C.S.plansOf C.H false) (Guarded.sides r.one.base.1.passes).1 r.one.sides.1 d
  rwa [same.word.1.2.1, same.word.1.2.2] at this
include one deaf
theorem Steady.lent_copies (s) : [(B.modelStack root blank).store.copy x d, (C.guardStack blank').store.copy y.2 e] = clothe (C.words y (moved d, e) s) := by
  obtain ⟨⟨c, rows, -⟩, word, -⟩ := same.word
  show [(KL.given, Iop.Size.tree ⟨(B.S.model.codeAt true).n, 16 * B.S.model.rows⟩ (.salted 2 false, false), fun i => (([] : Bytes), column B.S.model.rows (B.S.model.wordOf (B.S.model.tailOf _ d 1) (root x).1) i)),
      (guardWord, Iop.Size.tree ⟨(C.S.safe.codeAt true).n, 16 * C.S.safe.rows⟩ (.salted 2 false, false), fun i => ([], column C.S.safe.rows (C.S.safe.wordOf (C.S.safe.tailOf _ e 1) (C.W.load [] (C.W.model.blank, y.2)).2.1) i))] =
    [(KL.given, Iop.Size.tree ⟨(C.S.model.codeAt true).n, 16 * C.S.model.rows⟩ (.salted 2 false, false), fun i => ([], column C.S.model.rows (C.S.model.wordOf (C.S.model.tailOf _ (moved d) 1) y.1.1) i)),
      (guardWord, Iop.Size.tree ⟨(C.S.safe.codeAt true).n, 16 * C.S.safe.rows⟩ (.salted 2 false, false), fun i => ([], column C.S.safe.rows (C.S.safe.wordOf (C.S.safe.tailOf _ e 1) (C.W.load s y).2.1) i))]
  rw [r.lent_tail same, c, rows, congrFun₂ word, one, deaf]
theorem Steady.lent_index (s a a') (u : (B.modelStack root blank).store.Fit x d a) (v : (C.guardStack blank').store.Fit y.2 e a') : C.Indexed y (moved d, e) s a.1 a'.1 :=
  ⟨Eq.mpr (congrArg (C.S.model.CpIndex y.1 · a.1) (r.lent_tail same d)) (same.word.2.2 _ _ _ _ one u), v.imp fun z v =>
    v.trans (congrArg (fun t => writeLeaf [1] z ++ writeLeaf [1, C.S.safe.rows - 1] (answersF C.S.safe.code C.S.safe.rows z (C.S.safe.rowsOf (C.S.safe.tailOf _ e 1) t))) (deaf s).symm)⟩
include r'
theorem Steady.lent_hands (unfed : ∀ i ∈ C.S.guard.once.book.base, C.S.index.made.lookup i = none) : let S : Spun p128 := C.S
    ∃ c, S.Hands C.H C.W c y (moved d, e) ∧ (c.model.secret = y.1 ∧ (c.safeguard _ rfl).secret = y.2) ∧
      ∀ s σ, S.stack C.H c false s σ = (B.modelStack root blank).store.release x (d, σ) ∧ S.stack C.H c true s σ = (C.guardStack blank').store.release y.2 (e, σ) := by
  intro S
  have k0 := r'.1 [] (root x, B.W.blank); have k1 := r.1 [] y; have yes := Guarded.sides k1.base.1.passes
  have node := System.lent (A := C.S.model) (B := B.S.model) (H := B.S.plansOf B.H false) (W := B.W.model) same yes.1 (Guarded.sides k0.base.1.passes).1 k0.sides.1 ⟨k0.base.1.settled.1.1, nofun⟩ k0.once.1 KL.given one d
  let A := B.S.model; let τ := A.tailOf _ d
  let q : C.S.model.scheme.Prover := ⟨y.1, τ 0, fun _ _ => column A.rows (A.wordOf (τ 1) (root x).1), fun _ => A.attemptOnce _ B.W.model false (root x) d⟩
  let q₀ := (C.guardStack blank').bare y.2 e
  let q' : C.S.indexScheme.Prover := ⟨y.2, (q₀.randomness, (C.W.index · y)), q₀.copy, q₀.attempt⟩
  refine ⟨⟨q, fun _ h => Option.some.inj h ▸ q'⟩, hands_of (S := C.S) (r.lent_tail same d) rfl node.1 fun s next => ?_, ⟨rfl, rfl⟩, fun s σ => ⟨node.2 _ _ _ s [] σ, ?_⟩⟩
  · exact System.lent_data (B := (C.S.at []).safe) (H := C.S.plansOf C.H true) (W := C.W.safe []) yes.2 k1.sides.2 k1.base.1.settled.2 k1.once.2 guardWord (data := C.S.feed s C.S.guardData) (F := (C.S.at s).Shaped)
      (fun i m => by simp only [Guarded.safe, Guarded.at, Guarded.feed, make, unfed i m]; rfl) (w' := (C.W.load s y).2) (deaf s) e s next
  exact Final.Proof.release_eq (q := q') (q' := q₀) σ rfl ⟨rfl, congrArg (fun z => column C.S.safe.rows (C.S.safe.wordOf q₀.randomness z false)) (deaf s),
    congrArg (fun z point => writeLeaf [1, C.S.safe.rows - 1] (answersF C.S.safe.code C.S.safe.rows (samplePoints p128 point) (C.S.safe.rowsOf q₀.randomness z))) (deaf s), rfl, rfl⟩
end Troupe
theorem Band.of_lends {last : ℕ} {I : Fin (last + 1) → Type} {C : ∀ k, Troupe p128 (I k)} {Root : Type} {root : ∀ k, Root → (C k).S.model.Weights} {blank : Root} {blanks : ∀ k, (C k).S.Bare} {trees w b n : ℕ} {g ε : ℝ≥0∞}
    (r : ∀ k, (C k).Steady w b n g ε) (same : ∀ k, (C k).S.model.SameOnce (C 0).S.model) (one : ∀ k x, (root k x).1 = (root 0 x).1)
    (deaf : ∀ k s x, ((C k).W.load s x).2.1 = ((C k).W.load [] ((C k).W.model.blank, x.2)).2.1) (unfed : ∀ k, ∀ i ∈ (C k).S.guard.once.book.base, (C k).S.index.made.lookup i = none) :
    (Band.of C root blank blanks trees).Lends := by
  refine ⟨⟨rfl, fun _ => rfl⟩, fun k x d => (r k).lent_copies (same k) (y := (root k x.1, x.2)) (one k x.1) (deaf k · _) d.1 d.2, fun k x d => (r k).lent_index (same k) (y := (root k x.1, x.2)) (one k x.1) (deaf k · _) d.1 d.2,
    fun k f => List.map_congr_left fun x m => ?_, fun k x d => (r k).lent_hands (r 0) (same k) (y := (root k x.1, x.2)) (one k x.1) (deaf k · _) d.1 d.2 (unfed k)⟩
  have := List.idxOf_lt_length_of_mem (List.mem_flatMap.2 ⟨k, List.mem_finRange k, m⟩ : x ∈ (Band.of C root blank blanks trees).pieces)
  exact (List.getD_eq_getElem _ _ (this.trans_eq (List.length_map _).symm)).trans ((List.getElem_map _).trans (congrArg f (List.getElem_idxOf this)))
namespace Final.Sets
open KL.Klv KL.Bridge
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- The kits have one side of the weights, with the same matrices; no safeguard's side reads the string. -/
structure OneCopy : Prop where
  one : OneModel sets
  half : ∀ kit, ((sets kit).files 0).schedules.model = ((sets 0).files 0).schedules.model
  kinds : let moves := Bridge.movesOf ((sets 0).files 0).schedules.model; ∀ kit, drawnKinds ((sets kit).files 0).schedules.kinds moves = drawnKinds ((sets 0).files 0).schedules.kinds moves
  unfed : ∀ kit, CommitKey.Unfed ((sets kit).files 0).schedules
  reads : ∀ kit, ((sets kit).files 0).schedules.index.reads = []
variable {sets} (staff : ∀ kit, (sets kit).Staff) (blank : Weights sets) (blanks : ∀ kit, (sets kit).Safeguard)
def band : Band p128 := Band.of (fun k => (staff k).troupe.best) (fun k (w : Weights sets) => w.1 k) blank blanks (2 ^ 26)
theorem OneCopy.sameOnce (one : OneCopy sets) (kit) : ((sets kit).setup 0).kernel.model.SameOnce ((sets 0).setup 0).kernel.model := by
  let S := ((sets 0).setup 0).kernel; have half := one.half kit
  refine ⟨congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, S.model.maskShape)) half, congrArg (fun h : Half => (({ S.toPrograms with once := h.part }).alone.once, h.ties.at, (h.tries true).at, h.bound, h.frame)) half,
    rfl, congrArg (fun h : Half => h.data.leaves h.part) half, fun l s => ?_⟩
  have e := one.kinds kit; rw [← half] at e
  have := @draws_eq _ _ _ _ e (tries_mem ((sets kit).files 0).schedules.model l s) ((sets kit).setup 0).kernel.toGround S.toGround rfl rfl
  cases l <;> exact @this
theorem band_lends (one : OneCopy sets) (deaf : ∀ kit, (staff kit).Deaf) : (band staff blank blanks).Lends :=
  Band.of_lends (fun k => (Rooms.Proof.steady (staff k)).1.1) one.sameOnce (fun k w => w.2 k) deaf one.unfed
theorem band_firm {once} (le : 2 ^ 48 ≤ once) : let B := band staff blank blanks; B.model.Firm (2 ^ 24) once (1 / 2 ^ 180) ∧ ∀ k, (B.guard k).Firm (2 ^ 24) once (1 / 2 ^ 180) :=
  have k kit := (Rooms.Proof.steady (staff kit)).1.1.firm ((Rooms.Proof.steady (staff kit)).2.2.1.trans le) (fun w : Weights sets => w.1 kit) blank (blanks kit)
  ⟨(k 0).1, fun kit => (k kit).2⟩
theorem band_pieces : (band staff blank blanks).pieces.length ≤ (last + 1) * 2 ^ 48 := Band.of_pieces fun k => (Rooms.Proof.steady (staff k)).2.2.1
end Final.Sets
end KL
