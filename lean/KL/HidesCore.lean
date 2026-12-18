-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HidesCore.lean. -/
import KL.Start
import KL.HidesCover
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

variable {p : ℕ} [Big p] (S : System p) (H : Plans) (W : Witness S)
theorem Programs.ends_final {S : Programs} {batch ms more rules} (h : S.ends batch ms more rules) : (S.last batch ms).final (S.cfg batch) := by
  obtain ⟨z, hz, g⟩ := (Option.any_eq_true _ _).1 h
  rw [Programs.last, hz]; exact (of_decide_eq_true g).1
theorem System.first_final (yes : S.accepts) (batch) : (S.lastState batch).final (S.cfg batch) := by
  obtain ⟨-, -, a, -, b⟩ := (of_decide_eq_true yes).2.2.2.2.2 false
  cases batch
  exacts [Programs.ends_final (of_decide_eq_true a).1, Programs.ends_final b]
theorem System.big (yes : S.accepts) (batch) {i} (h : i ∈ (S.part batch).book.base ++ (S.part batch).own.map (·.1)) : 8 ≤ i := by
  have := ((of_decide_eq_true yes).2.2.2.2.2 batch).1
  simp only [State.ids, Programs.start, List.map_append, List.append_assoc] at this
  have := fun a => (List.nodup_append.1 this).2.2 i a i (List.mem_append_right _ h) rfl
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, imp_false, not_or, dom, given, givenAns, givenZ, givenVal, wts, copy, mask] at this
  omega
theorem allPass_holds {cfg : Config} {z : State} {σ : Leaves (ZMod p)} {ρ c} (fin : z.final cfg) (pass : allPass cfg z σ ρ) (hc : c ∈ z.checks) (shared : c.shared cfg) : c.Holds σ ρ z.now :=
  have a := fin.2.2 c hc
  (c.holds_congr fun i hi => if_pos ((List.mem_append.1 (a.2.2 hi)).resolve_right (of_decide_eq_true shared i hi))).1
    ((Claim.check_iff a.1 a.2.1).1 (List.all_eq_true.1 pass c (List.mem_filter.2 ⟨hc, shared⟩)))
theorem clip_zero (shape : List ℕ) : clip shape (0 : List ℕ → ZMod p) = 0 := funext fun _ => ite_self _
theorem System.seen_clip {batch data z ans i} (h : 4 ≤ i) (shape) (k : i < 8 ∨ batch = true := by first | exact .inr rfl | exact .inl (by decide)) : i ∈ (S.part batch).book.base ∨ clip shape (S.seen batch data z ans i) = S.seen batch data z ans i := by
  refine or_iff_not_imp_left.2 fun a => ?_
  rw [System.seen, if_neg (by simp only [dom]; omega), if_neg (by simp only [givenAns]; omega), if_neg (by simp only [givenZ]; omega), if_neg a,
    System.beyond_eq, if_neg (by rintro ⟨rfl, m⟩; rcases k with k | rfl; exacts [absurd k (by decide), nomatch m]), clip_zero]
/-- The queries of the given word show its columns. -/
def System.Columns (batch : Bool) (tosses : Tosses) (table : ℕ → Bytes) (σ : Leaves (ZMod p)) : Prop :=
  ∀ id M s i r, .query id given M s i r ∈ S.firstMoves batch → σ id = clip [s.top, r.top] fun l =>
    readLeaf [S.rows - 1] (table (placeOf ((S.toss batch tosses).leaves M) (i.top + 1) (l.headD 0))) l.tail
theorem System.plan_core' (yes : S.accepts) (plans : H.accepts S.toPrograms) (batch : Bool) {d} (hd : d < S.batch.rules.length) (tosses : Tosses) (ω : Leaves (ZMod p))
    (σ₀ : S.Drawn H → Leaves (ZMod p)) (seen : Leaves (ZMod p)) (table : ℕ → Bytes) (extra : Item → ℕ → Finset ℕ)
    (few : ∀ f lo cnt T, .rows f lo cnt T ∈ (H.viewOf batch).items → (H.viewOf batch).weight f * ((H.viewOf batch).answers.filter (·.2.1 = f)).length + asked (S.firstMoves batch) f + #(extra (.rows f lo cnt T) f) ≤ (H.viewOf batch).reach f T)
    (pad : ∀ f lo cnt T, .rows f lo cnt T ∈ (H.viewOf batch).items → f ∈ [given, copy] → S.skipAt batch = 0 ∨ (H.viewOf batch).weight f * ((H.viewOf batch).answers.filter (·.2.1 = f)).length + S.skipAt batch ≤ T ∧
      asked (S.firstMoves batch) f + #(extra (.rows f lo cnt T) f) ≤ S.skipAt batch)
    (clipped : ∀ t, ∀ q ∈ (S.start batch).fixed, q.1 ∈ (S.part batch).book.base ∨ clip q.2 (σ₀ t q.1) = σ₀ t q.1)
    (made : ∀ q ∈ (Plans.start S.toPrograms batch false).made, MadeOk ω (Plans.start S.toPrograms batch false) σ₀ q)
    (dep : ∀ q ∈ (Plans.start S.toPrograms batch false).dep, DepOk (Plans.start S.toPrograms batch false) σ₀ q)
    (based : ∀ (h : Mind) (σ : S.Drawn H → Leaves (ZMod p)), h.z.ids.Nodup → (S.start batch).fixed ⊆ h.z.fixed →
      (∀ t, ∀ i ∈ (Plans.start S.toPrograms batch false).ids, σ t i = σ₀ t i) → Based S.toGround h σ S.toPrograms batch)
    (known : ∀ t, ∀ i ∈ [dom, givenZ] ++ (S.lent batch).map (·.1) ++ (S.part batch).book.base ++ (if batch then [givenAns] else []), σ₀ t i = seen i)
    (columns : batch → ∀ t, ∀ place ∈ S.opened tosses, place < (S.codeAt batch).n → table place = column S.rows (σ₀ t given) place) :
    ∃ seeds : S.Drawn H → Tape p (H.viewOf batch).items.length H.size, ((PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧
      ∀ j : Fin _, (H.viewOf batch).items[j] = .rows given 0 S.rows S.tail → ∃ s : Fin H.slots, (∀ t, σ₀ t tail₀ = tapeLeaf t s [S.tail - 1, S.rows - 1]) ∧ SeedsApart seeds j s) ∧ ∀ t, ∃ σ,
      S.Columns batch tosses (fun place => if place < (S.codeAt batch).n then column S.rows (σ₀ t given) place else []) σ ∧
      (allPass (S.cfg batch) (S.lastState batch) σ (S.toss batch tosses).coins → S.Consistent batch (H.viewOf batch) tosses seen table (seeds t) σ) ∧
      (∀ (j : ℕ) (item : Item), (H.viewOf batch).items[j]? = some item → item.Spare S.toGround (S.lastState batch) (extra item) σ (tapeLeaf (seeds t) j)) ∧
      (∀ i ∈ (S.start batch).ids, σ i = σ₀ t i) ∧ Pub (S.cfg batch) S.toGround tosses (S.start batch) (S.lastState batch) (S.firstMoves batch) σ ∧
      ∀ {α : Type} (result : Leaves (ZMod p) → Coins (ZMod p) → α) keeps, ∃ sent, Sent (S.lastState batch) σ (sent.reverse ++ [(given, ⟨(S.codeAt batch).n, 16 * S.rows⟩, column S.rows (σ₀ t given))]) ∧
        (prover (S.cfg batch) S.toGround ω (tapeLeaf t) result keeps (H.plan batch false d).acts (S.firstMoves batch) (S.start batch) (σ₀ t) 0).play tosses
          [(given, ⟨(S.codeAt batch).n, 16 * S.rows⟩, column S.rows (σ₀ t given))] [] [] = ⟨movesOf (visible (S.lastState batch) σ) (S.firstMoves batch),
            result (visible (S.lastState batch) σ) (S.toss batch tosses).coins, keeps (S.lastState batch) σ (S.toss batch tosses).coins, sent⟩ := by
  obtain ⟨hj, -, -, -, -, starts⟩ := of_decide_eq_true yes
  have hn : 0 < (S.codeAt batch).n := by have := CodesKit.exact_iff.1 (CodesKit.johnson_iff.1 (hj batch)).1; omega
  have apart := (starts batch).1
  obtain ⟨det, all⟩ := (of_decide_eq_true plans).2.2.2.2.2.2.2.2.2 batch
  obtain ⟨h, hh, g⟩ := (Option.any_eq_true _ _).1 (all d hd false).2.2
  obtain ⟨complete, hides, -⟩ := of_decide_eq_true g
  replace hides := hides nofun
  obtain ⟨-, points, -⟩ := of_decide_eq_true det
  have shown : (S.start batch).shown ⊆ (S.start batch).ids := fun i hi => by
    simp only [State.ids, Programs.start, Part.book, List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hi ⊢
    clear * - hi
    tauto
  have word : (given, [(S.codeAt batch).n - 1, S.rows - 1]) ∈ (S.start batch).fixed := by simp [Programs.start]
  obtain ⟨done, σ, left, pub, ⟨priv, timed⟩, play⟩ := walkTimed (G := S.toGround) (tosses := tosses) (z₀ := S.start batch) (σ₀ := σ₀) (done := []) _
    (fun t => ⟨rfl, rfl, apart, shown, ⟨fun _ x => x, fun _ x => x⟩, by simp [Plans.start, Programs.start], nofun, nofun, fun q a _ => clipped t q a⟩)
    ⟨fun i hi => ⟨hi, fun _ => rfl⟩, made, dep⟩ hh
  rw [List.isEmpty_iff.1 (of_decide_eq_true complete).1, List.append_nil] at left
  obtain rfl : done = S.firstMoves batch := left
  have hz : S.lastState batch = h.z := by rw [System.lastState, Programs.last, (pub 0).run]; rfl
  have first (t) : ∀ i ∈ (S.start batch).ids, σ t i = σ₀ t i := fun i hi => (priv.first i (List.mem_append_left _ hi)).2 t
  have b := based h σ (pub 0).apart (pub 0).first.2 fun t i hi => (priv.first i hi).2 t
  have knows (t) : ∀ i ∈ [dom, givenZ] ++ (S.lent batch).map (·.1) ++ (S.part batch).book.base ++ drawn (S.firstMoves batch) ++ (if batch then [givenAns] else []),
      σ t i = S.pub batch tosses seen i := fun i hi => by
    unfold System.pub
    split
    next a => exact ((pub t).draws i a).2
    next a =>
      rw [← known t i (by simp only [List.mem_append] at hi ⊢; clear * - hi a; tauto)]
      refine first t i (shown ?_)
      clear * - hi a
      cases batch <;> simp only [Programs.start, List.mem_append, List.mem_cons, List.not_mem_nil, if_true, Bool.false_eq_true, if_false] at hi ⊢ <;> tauto
  have timed₁ := timed.1 (by cases batch <;> simp [Timed, Plans.start, How.bare])
  obtain ⟨seeds, uniform, fits, solved⟩ : ∃ seeds : S.Drawn H → Tape p (H.viewOf batch).items.length H.size, ((PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧
      ∀ j : Fin _, (H.viewOf batch).items[j] = .rows given 0 S.rows S.tail → ∃ s : Fin H.slots, (∀ t, σ₀ t tail₀ = tapeLeaf t s [S.tail - 1, S.rows - 1]) ∧ SeedsApart seeds j s) ∧
      (∀ t (j : ℕ) (item : Item), (H.viewOf batch).items[j]? = some item → item.Fits h.z (showings S.toGround (S.pub batch tosses seen) (H.viewOf batch) (S.firstMoves batch) (S.skipAt batch)) (σ t) (tapeLeaf (seeds t) j) ∧
        item.Spare S.toGround h.z (extra item) (σ t) (tapeLeaf (seeds t) j)) ∧ (∀ t id how, .made id how ∈ (H.viewOf batch).solve → how.bare → σ t id = how.val 0 0 (σ t) (S.toss batch tosses).coins) := by
    rcases hides with hides | veils
    · skip
      obtain ⟨seeds, uniform, fits⟩ := priv.seedsBy b (extra := extra) (fun u hu q e t => priv.showing b pub hides
        (fun t i hi => knows t i (by simp only [List.mem_append, List.mem_cons] at hi ⊢; clear * - hi; tauto)) points hu e t)
        (priv.rooted (L := [givenZ]) pub hides (fun t i hi => knows t i (by simp only [List.mem_append, List.mem_cons] at hi ⊢; clear * - hi; tauto)) points) hides (fun f lo cnt T hi => by
          rw [points_length]
          exact (few f lo cnt T hi).trans (View.reach_le ..)) fun f lo cnt T hi => padded_showings (few f lo cnt T hi) (pad f lo cnt T hi)
      refine ⟨seeds, ⟨uniform.1, fun j e => ?_⟩, fits, timed₁.made rfl (timed.2 nofun) hides⟩
      · obtain ⟨s, ⟨d, c⟩, g⟩ := uniform.2 j
        refine ⟨s, fun t => ?_, g⟩
        simp only [e, Look.cover, if_neg (show ¬width given ≠ 16 by decide), Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at c
        obtain ⟨q, e5, u, e7, -, slot, e1, _, -, e4⟩ := c
        cases batch <;> cases e5
        cases e7
        exact ((priv.first _ (by simp [Mind.ids, Plans.start])).2 t).symm.trans ((Prod.mk.inj e4).1 ▸ (priv.slotOf e1).2.2 t)
    obtain ⟨seeds, slot, k⟩ := veils p _ _ _ σ tosses _ extra S.prime nofun priv ⟨b.1, b.2, b.3, b.4, b.5⟩ pub timed₁ (timed.2 nofun) (fun t i m x => knows t i (by
      clear * - m x
      cases batch <;> simp only [Plans.start, Programs.start, List.mem_append, List.mem_cons, List.not_mem_nil, if_true, Bool.false_eq_true, if_false] at m x ⊢ <;> tauto)) few pad
    exact ⟨seeds, ⟨k.even, fun j e => ⟨slot j, k.tails j _ (.head _) e, k.apart j e⟩⟩, k.fits, k.made⟩
  refine ⟨seeds, uniform, fun t => ⟨σ t, fun id M s i r hm => ?_, fun pass => ⟨knows t, fun hb id M s i r hm => ?_, fun j item e => hz ▸ (fits t j item e).1, hz ▸ (pub t).clipped,
    fun id ps body hm => hz ▸ ((pub t).did _ hm).2.2.2, fun id g hm => hz ▸ ((pub t).did _ hm _ _ rfl).2.2, fun c hc shared => ?_,
    solved t, b.dom t⟩, fun j item e => hz ▸ (fits t j item e).2, first t, hz ▸ pub t,
    fun result keeps => ?_⟩⟩
  · obtain ⟨-, -, h1, h2, h3⟩ := (pub t).did _ hm
    have := fixed_unique (pub t).apart h2 ((pub t).first.2 word)
    simp only [List.cons.injEq, and_true] at this
    rw [h3, ((pub t).draws M h1).2, first t _ (mem_ids_of word)]
    refine clip_congr fun l hl => ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := hl.two
    beta_reduce
    rw [if_pos ((placeOf_lt i.top.succ_pos _).trans_le (by omega)), column, readLeaf_writeLeaf, List.tail_cons, clip_in _ (In.single (this.2 ▸ hy))]
  · obtain ⟨-, -, h1, h2, h3⟩ := (pub t).did _ hm
    have := fixed_unique (pub t).apart h2 ((pub t).first.2 word)
    simp only [List.cons.injEq, and_true] at this
    rw [h3, ((pub t).draws M h1).2, first t _ (mem_ids_of word)]
    refine clip_congr fun l hl => ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := hl.two
    subst hb
    rw [columns rfl t _ (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨_, hm, by simpa using ⟨x, hx, rfl⟩⟩)) ((placeOf_lt i.top.succ_pos _).trans_le (by omega)),
      column, readLeaf_writeLeaf, List.tail_cons, clip_in _ (In.single (this.2 ▸ hy))]
  · exact allPass_holds (S.first_final yes batch) pass hc shared
  · rw [hz, (pub t).moves (σ' := visible h.z (σ t)) fun i hi => if_pos hi]
    refine play result keeps t _ [] fun f hf => ?_
    obtain rfl : f = given := List.mem_singleton.1 hf
    refine ⟨mem_ids_of word, _, rfl, fun x y e place _ => ?_⟩
    cases fixed_unique apart e word
    rfl
theorem Plans.budget {S : Programs} (plans : H.accepts S) (batch) {f lo cnt T} (hi : .rows f lo cnt T ∈ (H.viewOf batch).items) : (H.viewOf batch).weight f * ((H.viewOf batch).answers.filter (·.2.1 = f)).length +
    asked (Plans.moves S batch false) f + (if f = given then H.spare else if f = copy then H.opens * H.serves else 0) ≤ (H.viewOf batch).reach f T :=
  of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true ((of_decide_eq_true plans).2.2.2.2.2.2.2.2.2 batch).1).2.2 _ hi)
theorem Plans.pad {S : Programs} (plans : H.accepts S) {f lo cnt T} (hi : .rows f lo cnt T ∈ H.viewOnce.items) (kept : f ∈ [given, copy]) : S.code.skip = 0 ∨
    H.viewOnce.weight f * (H.viewOnce.answers.filter (·.2.1 = f)).length + S.code.skip ≤ T ∧ asked (S.offline false).moves f + (if f = given then H.spare else H.opens * H.serves) ≤ S.code.skip :=
  (of_decide_eq_true (of_decide_eq_true plans).2.2.2.2.2.2.1.2).imp_right fun h => by
    have := List.all_eq_true.1 h _ hi
    exact of_decide_eq_true this kept
/-- The pad has room for a sample. -/
theorem Plans.pad_room {S : Programs} (plans : H.accepts S) : S.code.skip = 0 ∨ S.code.skip + 2 ≤ S.tail := by
  obtain ⟨-, -, -, -, -, items, ⟨mem, -⟩, -⟩ := of_decide_eq_true plans
  refine (H.pad plans (items List.mem_cons_self) List.mem_cons_self).imp_right fun h => ?_
  have := Nat.mul_le_mul (show 2 ≤ H.viewOnce.weight given from Nat.le_add_left ..) (List.length_pos_of_mem (List.mem_filter.2 ⟨mem, (decide_eq_true rfl : decide (given = given) = true)⟩ : _ ∈ H.viewOnce.answers.filter (·.2.1 = given)))
  omega
theorem System.plan_core (yes : S.accepts) (plans : H.accepts S.toPrograms) (batch : Bool) {d} (hd : d < S.batch.rules.length) (tosses : Tosses) (ω : Leaves (ZMod p))
    (σ₀ : S.Drawn H → Leaves (ZMod p)) (seen : Leaves (ZMod p)) (table : ℕ → Bytes) (extra : ℕ → Finset ℕ)
    (few : ∀ f, #(extra f) ≤ if f = given then H.spare else if f = copy then H.opens * H.serves else 0)
    (clipped : ∀ t, ∀ q ∈ (S.start batch).fixed, q.1 ∈ (S.part batch).book.base ∨ clip q.2 (σ₀ t q.1) = σ₀ t q.1)
    (made : ∀ q ∈ (Plans.start S.toPrograms batch false).made, MadeOk ω (Plans.start S.toPrograms batch false) σ₀ q)
    (dep : ∀ q ∈ (Plans.start S.toPrograms batch false).dep, DepOk (Plans.start S.toPrograms batch false) σ₀ q)
    (based : ∀ (h : Mind) (σ : S.Drawn H → Leaves (ZMod p)), h.z.ids.Nodup → (S.start batch).fixed ⊆ h.z.fixed →
      (∀ t, ∀ i ∈ (Plans.start S.toPrograms batch false).ids, σ t i = σ₀ t i) → Based S.toGround h σ S.toPrograms batch)
    (known : ∀ t, ∀ i ∈ [dom, givenZ] ++ (S.lent batch).map (·.1) ++ (S.part batch).book.base ++ (if batch then [givenAns] else []), σ₀ t i = seen i)
    (columns : batch → ∀ t, ∀ place ∈ S.opened tosses, place < (S.codeAt batch).n → table place = column S.rows (σ₀ t given) place) :
    ∃ seeds : S.Drawn H → Tape p (H.viewOf batch).items.length H.size, ((PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧
      ∀ j : Fin _, (H.viewOf batch).items[j] = .rows given 0 S.rows S.tail → ∃ s : Fin H.slots, (∀ t, σ₀ t tail₀ = tapeLeaf t s [S.tail - 1, S.rows - 1]) ∧ SeedsApart seeds j s) ∧ ∀ t, ∃ σ,
      S.Columns batch tosses (fun place => if place < (S.codeAt batch).n then column S.rows (σ₀ t given) place else []) σ ∧
      (allPass (S.cfg batch) (S.lastState batch) σ (S.toss batch tosses).coins → S.Consistent batch (H.viewOf batch) tosses seen table (seeds t) σ) ∧
      (∀ (j : ℕ) (item : Item), (H.viewOf batch).items[j]? = some item → item.Spare S.toGround (S.start batch) extra σ (tapeLeaf (seeds t) j)) ∧
      (∀ i ∈ (S.start batch).ids, σ i = σ₀ t i) ∧ givenAns ∈ (S.lastState batch).shown ∧
      ∀ {α : Type} (result : Leaves (ZMod p) → Coins (ZMod p) → α) keeps, ∃ sent,
        (prover (S.cfg batch) S.toGround ω (tapeLeaf t) result keeps (H.plan batch false d).acts (S.firstMoves batch) (S.start batch) (σ₀ t) 0).play tosses
          [(given, ⟨(S.codeAt batch).n, 16 * S.rows⟩, column S.rows (σ₀ t given))] [] [] = ⟨movesOf (visible (S.lastState batch) σ) (S.firstMoves batch),
            result (visible (S.lastState batch) σ) (S.toss batch tosses).coins, keeps (S.lastState batch) σ (S.toss batch tosses).coins, sent⟩ := by
  refine (S.plan_core' H yes plans batch hd tosses ω σ₀ seen table (fun _ => extra) (fun f _ _ _ hi => (Nat.add_le_add_left (few f) _).trans (H.budget plans batch hi))
    (fun f _ _ _ hi kept => by
      cases batch; swap; · exact .inl rfl
      refine (H.pad plans hi kept).imp_right (.imp_right (le_trans (Nat.add_le_add_left ((few f).trans_eq (ite_congr rfl (fun _ => rfl) fun x => if_pos ?_)) _)))
      simpa [x] using kept) clipped made dep based known columns).imp fun seeds h => ⟨h.1, fun t => (h.2 t).imp fun σ ⟨o, a, b, c, pub, e⟩ =>
      ⟨o, a, fun j item g => ?_, c, pub.first.1 (by simp [Programs.start]), fun result keeps => (e result keeps).imp fun _ => And.right⟩⟩
  have := b j item g
  cases item
  exacts [trivial, fun place hp x y hf => this place hp x y (pub.first.2 hf), trivial, trivial, trivial, trivial]
theorem System.once_core' (yes : S.accepts) (plans : H.accepts S.toPrograms) (w : S.Weights) (branch : W.branch w < S.batch.rules.length)
    (tosses : Tosses) (point : Bytes) (places : ℕ → Finset ℕ) (few : ∀ number, #(places number) ≤ if number = 0 then H.spare else H.opens * H.serves) :
    ∃ seeds : S.Drawn H → Tape p H.viewOnce.items.length H.size, ((PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧
      ∀ (j : Fin _) (s : Fin H.slots), H.viewOnce.items[j] = .rows given 0 S.rows S.tail → s.1 = 0 → SeedsApart seeds j s) ∧ ∀ t,
      let play := (S.attemptOnce H W false w t false point).play tosses [(given, ⟨(S.codeAt false).n, 16 * S.rows⟩, column S.rows (S.wordOf (S.tailOf H t 0) w.1 false))] [] []
      play.kept → ∃ σ, (S.Columns false tosses (fun place => if place < (S.codeAt false).n then column S.rows (S.wordOf (S.tailOf H t 0) w.1 false) place else []) σ ∧
        givenAns ∈ (S.lastState false).shown) ∧ S.Consistent false H.viewOnce tosses (S.seenOnce point) (fun _ => []) (seeds t) σ ∧
        play.moves = movesOf (visible (S.lastState false) σ) (S.firstMoves false) ∧
        play.result = (S.index (S.offline false) (visible (S.lastState false) σ), fun _ => []) ∧
        visible (S.lastState false) σ givenAns = answersF S.code S.rows (samplePoints p point) (S.rowsOf (S.tailOf H t 0) w.1) ∧
        ∀ number ≤ 1, ∀ place ∈ places number, place < (S.codeAt (number != 0)).n →
          column S.rows (S.wordOf (S.tailOf H t number) w.1 (number != 0)) place = S.seedColumn H.viewOnce (seeds t) number place := by
  obtain ⟨-, ht, h0, none, ⟨-, skips⟩, -⟩ := of_decide_eq_true yes
  obtain ⟨t0, s2, fit, fresh, -, items, -⟩ := of_decide_eq_true plans
  have high (t) {i} (hi : i ∈ (S.lent false).map (·.1) ∨ i ∈ (S.part false).book.base) : S.startOnce H w t point i = S.seenOnce point i := by
    have a : 8 ≤ i := hi.elim (fun m => le_trans (by decide) (Programs.lent_big m).1) fun hi => S.big yes false (List.mem_append_left _ hi)
    have b : i ∉ [tail₀, tail₁, copyVal] := fun x => fresh i x (by simp only [State.ids, Programs.start, List.map_append, List.mem_append]; exact .inl (hi.imp_left .inr))
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at b
    have ne (j) (hj : j < 8) : i ≠ j := by omega
    simp only [System.startOnce, System.seenOnce, System.seen, if_neg (ne given (by decide)), if_neg (ne givenVal (by decide)), if_neg (ne wts (by decide)),
      if_neg (ne copy (by decide)), if_neg (ne givenAns (by decide)), if_neg b.1, if_neg b.2.1, if_neg b.2.2]
  have base (t) {i} (hi : i ∈ (S.part false).book.base) := high t (.inr hi)
  have vol : volume [S.tail - 1, S.rows - 1] ≤ H.size := by simpa [volume, Nat.sub_add_cancel t0, Nat.sub_add_cancel h0] using fit
  have tail {t t' : S.Drawn H} {s} (e : ∀ u < s + 1, Same t t' u) : S.tailOf H t s = S.tailOf H t' s := (e s s.lt_succ_self).leaf _
  refine (S.plan_core H yes plans false branch tosses (W.once w) (S.startOnce H w · point) (S.seenOnce point) (fun _ => [])
    (fun f => if f = given then places 0 else if f = copy then places 1 else ∅) (fun f => by split_ifs; exacts [few 0, few 1, le_rfl]) (fun t => by
      simp only [Programs.start, List.forall_mem_append, List.forall_mem_cons]
      exact ⟨⟨⟨⟨.inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr w.2.1, .inr (clip_clip _ _),
        S.seen_clip (z := 0) (ans := 0) (by decide) _, nofun⟩, fun q hq => .inr (by rw [high t (.inl (List.mem_map_of_mem hq))]; exact (System.holding yes).2 q hq)⟩, fun q hq => .inl (List.mem_map_of_mem hq)⟩, fun q hq => nomatch (none ▸ hq : q ∈ [])⟩)
    (List.forall_mem_cons.2 ⟨⟨nofun, 0, 0, nofun, decide_eq_true ⟨by omega, vol⟩, fun _ => rfl⟩, List.forall_mem_cons.2 ⟨⟨nofun, 0, 0, nofun, decide_eq_true ⟨by omega, vol⟩, fun _ => rfl⟩,
      List.forall_mem_singleton.2 ⟨by simp [How.reads, Mind.ids, Plans.start, Programs.start, State.ids], 0, 0, nofun, by simp [How.ok, ht, h0],
        fun t => (stacked_one (len := S.code.len) (T := S.tail) (τ := tail₁) (load := wts) h0 (S.startOnce H w t point)).symm⟩⟩⟩)
    (fun q hq => ⟨?ids, ?dep⟩) (fun h σ apart fixed first => ?based) (fun t i hi => ?known) nofun).imp fun seeds ⟨uniform, all⟩ => ?main
  case ids =>
    revert q
    simp +contextual [Mind.ids, Plans.start, Programs.start, State.ids, Part.book, or_imp]
    rintro _ _; refine ⟨?_, ?_⟩ <;> rintro _ s hs rfl - <;> simp only [show ∃ x, (_, x) ∈ _ from ⟨s, hs⟩, true_or, or_true]
  case dep =>
    revert q
    simp only [Plans.start, List.forall_mem_append, List.forall_mem_map, Bool.false_eq_true, if_false]
    refine ⟨⟨⟨⟨?_, fun q hq t t' _ => (high t (.inl (List.mem_map_of_mem hq))).trans (high t' (.inl (List.mem_map_of_mem hq))).symm⟩, fun i hi t t' _ => (base t hi).trans (base t' hi).symm⟩, ?_⟩, ?_⟩
    · exact List.forall_mem_cons.2 ⟨fun _ _ _ => rfl, List.forall_mem_cons.2 ⟨fun _ _ _ => rfl, List.forall_mem_singleton.2 fun _ _ _ => rfl⟩⟩
    · exact List.forall_mem_cons.2 ⟨fun _ _ e => congrArg (S.wordOf · w.1 false) (tail e), List.forall_mem_cons.2
        ⟨fun _ _ e => congrArg (fun τ => answersF S.code S.rows (samplePoints p point) (S.rowsOf τ w.1)) (tail e),
        List.forall_mem_singleton.2 fun _ _ e => congrArg (S.rowsOf · w.1) (tail e)⟩⟩
    · exact List.forall_mem_cons.2 ⟨fun _ _ => tail, List.forall_mem_cons.2 ⟨fun _ _ => tail, List.forall_mem_singleton.2 fun _ _ e => congrArg (S.rowsOf · w.1) (tail e)⟩⟩
  case based =>
    have at' (t i) (hi : i ≤ 10) : σ t i = S.startOnce H w t point i := first t i (by
      interval_cases i <;> simp [Mind.ids, Plans.start, Programs.start, State.ids])
    refine ⟨apart, fun t => at' t _ (by decide), fun _ => ⟨by simpa using ht, (S.codeAt false).n - 1, fixed (by simp [Programs.start]), fun t => ?_⟩,
      fun _ => ⟨by simpa using ht, (S.codeAt true).n - 1, fixed (by simp [Programs.start]), fun t => ?_⟩, fun _ => ⟨skips.trans_lt ht, fun t => ?_⟩⟩
    all_goals simp (disch := decide) only [stacked_one h0, at']
    exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl]
  case known =>
    simp only [Bool.false_eq_true, if_false, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((rfl | rfl) | hi) | hi
    exacts [rfl, rfl, high t (.inl hi), base t hi]
  refine ⟨⟨uniform.1, fun j s e zero => ?_⟩, fun t => ?_⟩
  · obtain ⟨s', a, g⟩ := uniform.2 j e
    have : tapeLeaf (fun u _ => if u = s' then 1 else 0 : S.Drawn H) 0 [S.tail - 1, S.rows - 1] [0, 0] = _ :=
      congrFun (Eq.trans (by rfl) (a fun u _ => if u = s' then 1 else 0)) [0, 0]
    have inside : In [0, 0] [S.tail - 1, S.rows - 1] := In.pair (Nat.zero_le _) (Nat.zero_le _)
    obtain ⟨_, lt⟩ := s
    obtain rfl : _ = 0 := zero
    rw [tapeLeaf, tapeLeaf, clip_in _ inside, clip_in _ inside, dif_pos ⟨lt, (flat_lt inside).trans_le vol⟩, dif_pos ⟨s'.2, (flat_lt inside).trans_le vol⟩] at this
    by_cases x : ⟨0, lt⟩ = s'
    exacts [x ▸ g, by simp [x] at this]
  intro play kept
  obtain ⟨σ, columns, fits, spare, first, shown, run⟩ := all t
  obtain ⟨sent, e⟩ := run (fun σ _ => (S.index (S.offline false) σ, fun _ : ℕ => ([] : Bytes)))
    fun z σ ρ => if false then S.hoped (H.plan false false (W.branch w)) σ else allPass (S.cfg false) z σ ρ
  replace e : play = _ := e
  rw [e] at kept ⊢
  refine ⟨σ, ⟨columns, shown⟩, fits (of_decide_eq_true kept), rfl, rfl, (if_pos shown).trans (first _ (by simp [Programs.start, State.ids])), fun number le place hp lt => ?_⟩
  have key (f) (plain : ¬width f ≠ 16) (hf : .rows f 0 S.rows S.tail ∈ H.viewOnce.items) (fixed : (f, [(S.codeAt (number != 0)).n - 1, S.rows - 1]) ∈ (S.start false).fixed)
      (hp : place ∈ if f = given then places 0 else if f = copy then places 1 else ∅) : column S.rows (S.startOnce H w t point f) place =
      column S.rows (encoded (S.codeAt (number != 0)).n S.tail S.rows (domLeaf S.toGround) (tapeLeaf (seeds t) (H.viewOnce.items.idxOf (.rows f 0 S.rows S.tail)) [S.tail - 1, S.rows - 1])) place := by
    refine writeLeaf_congr fun l hl => ?_
    rcases hl with _ | ⟨hr, _ | _⟩
    rw [encoded_at lt (by omega)]
    refine Eq.trans ?_ ((if_neg plain).mp (spare _ _ (List.getElem?_idxOf hf) place hp _ _ fixed (by omega) _ (by omega)))
    rw [zero_add, first _ (mem_ids_of fixed)]
  interval_cases number
  exacts [key given (by decide) (items (by simp)) (by simp [Programs.start]) hp, key copy (by decide) (items (by simp)) (by simp [Programs.start]) hp]
theorem System.once_core (yes : S.accepts) (plans : H.accepts S.toPrograms) (w : S.Weights) (branch : W.branch w < S.batch.rules.length)
    (tosses : Tosses) (point : Bytes) (places : ℕ → Finset ℕ) (few : ∀ number, #(places number) ≤ if number = 0 then H.spare else H.opens * H.serves) :
    ∃ seeds : S.Drawn H → Tape p H.viewOnce.items.length H.size, (PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧ ∀ t,
      let play := (S.attemptOnce H W false w t false point).play tosses [(given, ⟨(S.codeAt false).n, 16 * S.rows⟩, column S.rows (S.wordOf (S.tailOf H t 0) w.1 false))] [] []
      play.kept → ∃ σ, S.Consistent false H.viewOnce tosses (S.seenOnce point) (fun _ => []) (seeds t) σ ∧
        play.moves = movesOf (visible (S.lastState false) σ) (S.firstMoves false) ∧
        play.result = (S.index (S.offline false) (visible (S.lastState false) σ), fun _ => []) ∧
        visible (S.lastState false) σ givenAns = answersF S.code S.rows (samplePoints p point) (S.rowsOf (S.tailOf H t 0) w.1) ∧
        ∀ number ≤ 1, ∀ place ∈ places number, place < (S.codeAt (number != 0)).n →
          column S.rows (S.wordOf (S.tailOf H t number) w.1 (number != 0)) place = S.seedColumn H.viewOnce (seeds t) number place :=
  (S.once_core' H W yes plans w branch tosses point places few).imp fun _ x => ⟨x.1.1, fun t k => (x.2 t k).imp fun _ => And.right⟩
theorem System.batch_core' (yes : S.accepts) (plans : H.accepts S.toPrograms) (w : S.Weights) (branch : W.branch w < S.batch.rules.length)
    (tosses : Tosses) (mode : S.Mode) (drawn : S.Drawn H) (texts : Texts) (index : Bytes) (table : ℕ → Bytes)
    (shown : ∀ place ∈ S.opened tosses, place < (S.codeAt true).n → table place = column S.rows (S.wordOf (S.tailOf H drawn 1) w.1) place)
    (extra : Item → ℕ → Finset ℕ) (few : ∀ f lo cnt T, .rows f lo cnt T ∈ H.view.items → H.view.weight f * (H.view.answers.filter (·.2.1 = f)).length + asked (S.firstMoves true) f + #(extra (.rows f lo cnt T) f) ≤ H.view.reach f T) :
    ∃ seeds : S.Drawn H → Tape p H.view.items.length H.size, (PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧ ∀ t,
      let play := (S.attemptBatch H W false mode w drawn t texts index false).play tosses
        [(given, ⟨(S.codeAt true).n, 16 * S.rows⟩, column S.rows (S.wordOf (S.tailOf H drawn 1) w.1))] [] []
      play.kept → ∃ σ, (S.Consistent true H.view tosses (S.seenBatch mode index) table (seeds t) σ ∧
        play.moves = movesOf (visible (S.lastState true) σ) (S.firstMoves true) ∧
        play.result = (false, visible (S.lastState true) σ, (S.toss true tosses).coins) ∧
        ∀ slot, ∀ text ∈ texts[slot]?, S.relation w mode text.1 text.2 → S.holds mode play.result slot (S.maskOf H W mode w t texts slot text) text.1 text.2) ∧
        (∀ (j : ℕ) (item : Item), H.view.items[j]? = some item → item.Spare S.toGround (S.lastState true) (extra item) σ (tapeLeaf (seeds t) j)) ∧
        Pub (S.cfg true) S.toGround tosses (S.start true) (S.lastState true) (S.firstMoves true) σ ∧ ∃ more, Sent (S.lastState true) σ (play.sent.reverse ++ more) := by
  have big {i} (a : 6 ≤ i) : S.startBatch H mode w drawn index i = S.seenBatch mode index i := by
    simp (disch := omega) only [System.startBatch, given, givenVal, wts, if_neg]
  refine (S.plan_core' H yes plans true (W.side_lt mode w texts branch) tosses (W.batch mode w texts) (fun _ => S.startBatch H mode w drawn index) (S.seenBatch mode index) table
    extra few (fun _ _ _ _ _ _ => .inl rfl) (fun t => by
      simp only [Programs.start, Programs.lent_batch, List.append_nil, List.forall_mem_append, List.forall_mem_cons]
      refine ⟨⟨⟨.inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr w.2.1, S.seen_clip (z := 0) (ans := 0) (by decide) _,
        S.seen_clip (z := 0) (ans := 0) (by decide) _, nofun⟩, fun q hq => .inl (List.mem_map_of_mem hq)⟩, fun q hq => ?_⟩
      have := S.big yes true (List.mem_append_right _ (List.mem_map_of_mem hq))
      rw [big (by omega)]; exact S.seen_clip (by omega) _)
    nofun (fun q hq => ⟨?ids, fun _ _ _ => rfl⟩) (fun h σ apart _ first => ⟨apart, fun t => first t _ (by simp [Mind.ids, Plans.start, Programs.start, State.ids]),
      (absurd rfl ·), (absurd rfl ·), (absurd rfl ·)⟩) (fun t i hi => ?known) fun _ _ => shown).imp fun seeds ⟨uniform, all⟩ => ?main
  case ids =>
    revert q
    simp +contextual [Mind.ids, Plans.start, Programs.start, State.ids, Part.book, or_imp]
    rintro _ _ _ s hs rfl -
    simp only [show ∃ x, (_, x) ∈ _ from ⟨s, hs⟩, true_or, or_true]
  case known =>
    simp only [if_true, Programs.lent_batch, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with ((rfl | rfl) | hi) | rfl
    exacts [rfl, rfl, big (by have := S.big yes true (List.mem_append_left _ hi); omega), rfl]
  refine ⟨uniform.1, fun t => ?_⟩
  intro play kept
  obtain ⟨σ, -, fits, spare, -, pub, run⟩ := all t
  obtain ⟨sent, words, e⟩ := run (fun σ ρ => ((false, σ, ρ) : Outcome p)) fun z σ ρ => if false then S.hoped (H.plan true false (W.side mode w texts)) σ else
    allPass (S.cfg true) z σ ρ ∧ ∀ slot, ∀ text ∈ texts[slot]?, S.relation w mode text.1 text.2 →
      S.holds mode (false, visible z σ, ρ) slot (S.maskOf H W mode w t texts slot text) text.1 text.2
  replace e : play = _ := e
  rw [e] at kept ⊢
  exact ⟨σ, ⟨fits (@of_decide_eq_true _ (_) kept).1, rfl, rfl, (@of_decide_eq_true _ (_) kept).2⟩, spare, pub, _, words⟩
theorem System.batch_core (yes : S.accepts) (plans : H.accepts S.toPrograms) (w : S.Weights) (branch : W.branch w < S.batch.rules.length)
    (tosses : Tosses) (mode : S.Mode) (drawn : S.Drawn H) (texts : Texts) (index : Bytes) (table : ℕ → Bytes)
    (shown : ∀ place ∈ S.opened tosses, place < (S.codeAt true).n → table place = column S.rows (S.wordOf (S.tailOf H drawn 1) w.1) place) :
    ∃ seeds : S.Drawn H → Tape p H.view.items.length H.size, (PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧ ∀ t,
      let play := (S.attemptBatch H W false mode w drawn t texts index false).play tosses
        [(given, ⟨(S.codeAt true).n, 16 * S.rows⟩, column S.rows (S.wordOf (S.tailOf H drawn 1) w.1))] [] []
      play.kept → ∃ σ, S.Consistent true H.view tosses (S.seenBatch mode index) table (seeds t) σ ∧
        play.moves = movesOf (visible (S.lastState true) σ) (S.firstMoves true) ∧
        play.result = (false, visible (S.lastState true) σ, (S.toss true tosses).coins) ∧
        ∀ slot, ∀ text ∈ texts[slot]?, S.relation w mode text.1 text.2 → S.holds mode play.result slot (S.maskOf H W mode w t texts slot text) text.1 text.2 :=
  (S.batch_core' H W yes plans w branch tosses mode drawn texts index table shown (fun _ _ => ∅) fun _ _ _ _ hi => (Nat.le_add_right _ _).trans (H.budget plans true hi)).imp
    fun _ h => ⟨h.1, fun t kept => (h.2 t kept).imp fun _ => And.left⟩
end KL
