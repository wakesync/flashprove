-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AgainSeeds.lean: seeds of a one-time proof with both kept tails fixed. After HidesCover and HidesCore. -/
import KL.LinkGiven
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p]
/-- Each item has a slot of its own, and a tape follows from each item's seed or slot and the other slots. -/
def SeedsOn {n slots size : ℕ} (seeds : Tape p slots size → Tape p n size) (slot : Fin n → Fin slots) : Prop :=
  Injective slot ∧ ∀ t t', (∀ j, seeds t j = seeds t' j ∨ t (slot j) = t' (slot j)) → (∀ s, (∀ j, slot j ≠ s) → t s = t' s) → t = t'
theorem SeedsOn.both {n slots size : ℕ} {seeds : Tape p slots size → Tape p n size} {slot} (k : SeedsOn seeds slot) {i j : Fin n} (ne : i ≠ j) (a b) :
    (PMF.uniformOfFintype _).map (fun t => update (update (seeds (update (update t (slot i) a) (slot j) b)) i (t (slot i))) j (t (slot j))) = PMF.uniformOfFintype _ := seeds_uniform _ k.1 _ fun t t' e rest => by
  have s : slot i ≠ slot j := fun x => ne (k.1 x)
  have := k.2 (update (update t (slot i) a) (slot j) b) (update (update t' (slot i) a) (slot j) b) (fun u => by
    by_cases x : u = j; · exact .inr (by rw [x, update_self, update_self])
    by_cases y : u = i; · exact .inr (by rw [y, update_of_ne s, update_of_ne s, update_self, update_self])
    exact .inl (by simpa only [update_of_ne x, update_of_ne y] using congrFun e u)) fun u hu => by simp only [update_of_ne (hu _).symm, rest u hu]
  funext u
  by_cases x : u = slot j; · simpa only [update_self, ← x] using congrFun e j
  by_cases y : u = slot i; · simpa only [update_of_ne ne, update_self, ← y] using congrFun e i
  simpa only [update_of_ne x, update_of_ne y] using congrFun this u
/-- The other seeds are uniform whatever the slots of both kept words hold. -/
def SeedsBoth {items : List Item} {slots size : ℕ} (rows tail : ℕ) (seeds : Tape p slots size → Tape p items.length size) (slot : Fin items.length → Fin slots) : Prop :=
  ∀ i j : Fin _, items[i] = .rows given 0 rows tail → items[j] = .rows copy 0 rows tail → ∀ a b,
    (PMF.uniformOfFintype _).map (fun t => update (update (seeds (update (update t (slot i) a) (slot j) b)) i (t (slot i))) j (t (slot j))) = PMF.uniformOfFintype _
section
variable {cfg : Config} {G : Ground p} {tosses : Tosses} {slots size : ℕ} {ω : Leaves (ZMod p)}
variable {h : Mind} {σ₀ σ : Tape p slots size → Leaves (ZMod p)} {I : List ℕ} {S : Programs} {batch : Bool}
theorem Priv.seedsOn (a : Priv ω h σ₀ σ I) (b : Based G h σ S batch) {all : List (Showing p)} {extra : Item → ℕ → Finset ℕ}
    (showing : ∀ u ∈ all, ∀ q, h.look.rowsOf S batch u.f = some q → ∀ t, σ t u.id = encoded u.count q.2.1 (q.2.2.map (·.cnt)).sum u.x (KL.beyond u.skip (σ t q.1)))
    (rooted : Rooted h σ all) {view : View} (hides : h.look.hides S batch view) (few : ∀ f lo cnt T, .rows f lo cnt T ∈ view.items → (pointsOf all f).length + #(extra (.rows f lo cnt T) f) ≤ T)
    (pad : ∀ f lo cnt T, .rows f lo cnt T ∈ view.items → Padded all f T #(extra (.rows f lo cnt T) f)) :
    ∃ (seeds : Tape p slots size → Tape p view.items.length size) (slot : Fin view.items.length → Fin slots), (SeedsOn seeds slot ∧ ∀ j, ∃ d, h.look.cover S batch view.items[j] = some ((slot j).1, d)) ∧
      ∀ t (j : ℕ) (item : Item), view.items[j]? = some item → item.Fits h.z all (σ t) (tapeLeaf (seeds t) j) ∧ item.Spare G h.z (extra item) (σ t) (tapeLeaf (seeds t) j) := by
  obtain ⟨-, g⟩ := of_decide_eq_true hides
  obtain ⟨covers, hc, g'⟩ := (Option.any_eq_true _ _).1 g
  obtain ⟨rfl, some'⟩ := mapM_eq (0, 0) hc
  obtain ⟨below, apart, -⟩ := of_decide_eq_true g'
  choose c hc using fun j : Fin view.items.length => Option.isSome_iff_exists.1 (some' _ (List.getElem_mem j.2))
  have each (j : Fin view.items.length) : (c j).1 < slots ∧ ∃ v : Tape p slots size → Fin size → ZMod p × HashCore.Bf,
      (∀ t t', v t = v t' → (∀ s < (c j).2, Same t t' s) → Same t t' (c j).1) ∧ ∀ t (seeds : Tape p view.items.length size), seeds j = v t →
        view.items[j].Fits h.z all (σ t) (tapeLeaf seeds j) ∧ view.items[j].Spare G h.z (extra view.items[j]) (σ t) (tapeLeaf seeds j) := by
    by_cases plain : view.items[j.1].plain; swap
    · obtain ⟨shape, ⟨h1, h2, h0⟩, y, h3, h4⟩ := a.coverE (G := G) b.apart rooted (extra := extra view.items[j.1]) plain (fun f lo cnt T x => by rw [x]; exact few f lo cnt T (x ▸ List.getElem_mem _))
        (fun f lo cnt T x => by rw [x]; exact pad f lo cnt T (x ▸ List.getElem_mem _)) (hc j)
      obtain ⟨v, h5, h6⟩ := seed_words h1 h2 h0 y
      exact ⟨h1, v, fun t t' x s => h5 t t' x (h3 t t' s), fun t seeds x => h4 t _ (h6 t seeds j x)⟩
    obtain ⟨shape, h1, h2, y, h3, h4⟩ := a.cover b showing (extra := extra view.items[j.1]) plain (fun f lo cnt T x => by rw [x]; exact few f lo cnt T (x ▸ List.getElem_mem _))
      (fun f lo cnt T x => by rw [x]; exact pad f lo cnt T (x ▸ List.getElem_mem _)) (hc j)
    obtain ⟨v, h5, h6⟩ := seed_vector h1 h2 y
    exact ⟨h1, v, fun t t' x s => h5 t t' x (h3 t t' s), fun t seeds x => h4 t _ (h6 t seeds j x)⟩
  choose lt v inj fits using each
  have one : Injective fun j => (⟨_, lt j⟩ : Fin slots) := fun i j e => Fin.ext ((List.Nodup.getElem_inj_iff apart (hi := by simp) (hj := by simp)).1 (by
    simpa [hc] using congrArg Fin.val e))
  have same (t t') (e : ∀ j, v j t = v j t' ∨ t ⟨_, lt j⟩ = t' ⟨_, lt j⟩) (rest : ∀ s, (∀ j, ⟨_, lt j⟩ ≠ s) → t s = t' s) : t = t' := funext fun s => by
    refine (fun r => Nat.strong_induction_on (p := Same t t') r fun r ih => ?_) s.1 s.2
    by_cases x : ∃ j, (c j).1 = r
    · obtain ⟨j, rfl⟩ := x
      have := below _ (List.mem_map_of_mem (List.getElem_mem j.2))
      rw [hc] at this
      exact (e j).elim (inj j t t' · fun s hs => ih s (hs.trans_le this)) fun x _ => x
    · exact fun _ => rest _ fun j e => x ⟨j, congrArg Fin.val e⟩
  refine ⟨fun t j => v j t, fun j => ⟨_, lt j⟩, ⟨⟨one, same⟩, fun j => ⟨_, hc j⟩⟩, fun t j item e => ?_⟩
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
  exact fits ⟨j, lt⟩ t _ rfl
end
variable (S : System p) (H : Plans) (W : Witness S)
theorem System.plan_both (yes : S.accepts) (plans : H.accepts S.toPrograms) (batch : Bool) (first' : batch = false) {d} (hd : d < S.batch.rules.length) (tosses : Tosses) (ω : Leaves (ZMod p))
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
    ∃ (seeds : S.Drawn H → Tape p (H.viewOf batch).items.length H.size) (slot : Fin _ → Fin H.slots), (SeedsBoth S.rows S.tail seeds slot ∧
      ∀ j : Fin _, ∀ q ∈ [(given, tail₀), (copy, tail₁)], (H.viewOf batch).items[j] = .rows q.1 0 S.rows S.tail → ∀ t, σ₀ t q.2 = tapeLeaf t (slot j) [S.tail - 1, S.rows - 1]) ∧ ∀ t, ∃ σ,
      (∀ u ∈ showings S.toGround (S.pub batch tosses seen) (H.viewOf batch) (S.firstMoves batch) (S.skipAt batch), u.f = copy → σ u.id = encoded u.count S.code.len S.rows u.x (KL.beyond u.skip (σ₀ t copyVal))) ∧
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
  obtain ⟨seeds, slot, uniform, ⟨fits, solved⟩, copied⟩ : ∃ (seeds : S.Drawn H → Tape p (H.viewOf batch).items.length H.size) (slot : Fin _ → Fin H.slots), (SeedsBoth S.rows S.tail seeds slot ∧
      ∀ j : Fin _, ∀ q ∈ [(given, tail₀), (copy, tail₁)], (H.viewOf batch).items[j] = .rows q.1 0 S.rows S.tail → ∀ t, σ₀ t q.2 = tapeLeaf t (slot j) [S.tail - 1, S.rows - 1]) ∧
      ((∀ t (j : ℕ) (item : Item), (H.viewOf batch).items[j]? = some item → item.Fits h.z (showings S.toGround (S.pub batch tosses seen) (H.viewOf batch) (S.firstMoves batch) (S.skipAt batch)) (σ t) (tapeLeaf (seeds t) j) ∧
        item.Spare S.toGround h.z (extra item) (σ t) (tapeLeaf (seeds t) j)) ∧ (∀ t id how, .made id how ∈ (H.viewOf batch).solve → how.bare → σ t id = how.val 0 0 (σ t) (S.toss batch tosses).coins)) ∧ ∀ t, ∀ u ∈ showings S.toGround (S.pub batch tosses seen) (H.viewOf batch) (S.firstMoves batch) (S.skipAt batch), u.f = copy →
        σ t u.id = encoded u.count S.code.len S.rows u.x (KL.beyond u.skip (σ₀ t copyVal)) := by
    rcases hides with hides | veils
    · skip
      have showing u hu q e t := priv.showing (u := u) (q := q) b pub hides (fun t i hi => knows t i (by simp only [List.mem_append, List.mem_cons] at hi ⊢; clear * - hi; tauto)) points hu e t
      obtain ⟨seeds, slot, uniform, fits⟩ := priv.seedsOn b (extra := extra) showing
        (priv.rooted (L := [givenZ]) pub hides (fun t i hi => knows t i (by simp only [List.mem_append, List.mem_cons] at hi ⊢; clear * - hi; tauto)) points) hides (fun f lo cnt T hi => by
          rw [points_length]
          exact (few f lo cnt T hi).trans (View.reach_le ..)) fun f lo cnt T hi => padded_showings (few f lo cnt T hi) (pad f lo cnt T hi)
      refine ⟨seeds, slot, ⟨fun i j x y => uniform.1.both fun e => (by subst e; cases x.symm.trans y), fun j q m e t => ?_⟩, ⟨fits, timed₁.made rfl (timed.2 nofun) hides⟩, fun t u hu e => ?_⟩
      · obtain ⟨d, c⟩ := uniform.2 j
        subst first'
        rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
        all_goals
          simp only [e, Look.cover, if_neg (show ¬width given ≠ 16 by decide), if_neg (show ¬width copy ≠ 16 by decide), Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at c
          obtain ⟨q, e5, u, e7, -, slot, e1, _, -, e4⟩ := c
          cases e5; cases e7
          exact ((priv.first _ (by simp [Mind.ids, Plans.start])).2 t).symm.trans ((Prod.mk.inj e4).1 ▸ (priv.slotOf e1).2.2 t)
      · subst first'
        have := showing u hu (copyVal, S.code.len, [⟨S.rows, S.tail, tail₁, wts⟩]) (by rw [e]; rfl) t
        rwa [(priv.first copyVal (by simp [Mind.ids, Plans.start])).2 t] at this
    obtain ⟨seeds, slot, k⟩ := veils p _ _ _ σ tosses _ extra S.prime nofun priv ⟨b.1, b.2, b.3, b.4, b.5⟩ pub timed₁ (timed.2 nofun) (fun t i m x => knows t i (by
      clear * - m x
      cases batch <;> simp only [Plans.start, Programs.start, List.mem_append, List.mem_cons, List.not_mem_nil, if_true, Bool.false_eq_true, if_false] at m x ⊢ <;> tauto)) few pad
    exact ⟨seeds, slot, ⟨k.both, k.tails⟩, ⟨k.fits, k.made⟩, k.copied (by simp [first'])⟩
  refine ⟨seeds, slot, uniform, fun t => ⟨σ t, copied t, fun id M s i r hm => ?_, fun pass => ⟨knows t, fun hb id M s i r hm => ?_, fun j item e => hz ▸ (fits t j item e).1, hz ▸ (pub t).clipped,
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
theorem System.once_both (yes : S.accepts) (plans : H.accepts S.toPrograms) (w : S.Weights) (branch : W.branch w < S.batch.rules.length)
    (tosses : Tosses) (point : Bytes) :
    ∃ (seeds : S.Drawn H → Tape p H.viewOnce.items.length H.size) (slot : Fin _ → Fin H.slots), (SeedsBoth S.rows S.tail seeds slot ∧
      ∀ j : Fin _, ∀ q ∈ [(given, 0), (copy, 1)], H.viewOnce.items[j] = .rows q.1 0 S.rows S.tail → (slot j).1 = q.2) ∧ ∀ t,
      let play := (S.attemptOnce H W false w t false point).play tosses [(given, ⟨(S.codeAt false).n, 16 * S.rows⟩, column S.rows (S.wordOf (S.tailOf H t 0) w.1 false))] [] []
      play.kept → ∃ σ, (S.Columns false tosses (fun place => if place < (S.codeAt false).n then column S.rows (S.wordOf (S.tailOf H t 0) w.1 false) place else []) σ ∧
        givenAns ∈ (S.lastState false).shown) ∧ S.Consistent false H.viewOnce tosses (S.seenOnce point) (fun _ => []) (seeds t) σ ∧
        play.moves = movesOf (visible (S.lastState false) σ) (S.firstMoves false) ∧
        play.result = (S.index (S.offline false) (visible (S.lastState false) σ), fun _ => []) ∧
        visible (S.lastState false) σ givenAns = answersF S.code S.rows (samplePoints p point) (S.rowsOf (S.tailOf H t 0) w.1) ∧
        ∀ u ∈ showings S.toGround (S.pub false tosses (S.seenOnce point)) H.viewOnce (S.firstMoves false) S.code.skip, u.f = copy → σ u.id = encoded u.count S.code.len S.rows u.x (KL.beyond u.skip (S.rowsOf (S.tailOf H t 1) w.1)) := by
  have budget := @Plans.budget H _ plans false; have padded := @Plans.pad H _ plans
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
  refine (S.plan_both H yes plans false rfl branch tosses (W.once w) (S.startOnce H w · point) (S.seenOnce point) (fun _ => []) (fun _ _ => ∅) (fun f _ _ _ hi => (Nat.le_add_right ..).trans (budget hi))
    (fun f _ _ _ hi kept => (padded hi kept).imp_right (.imp_right (le_trans (Nat.le_add_right ..)))) (fun t => by
      simp only [Programs.start, List.forall_mem_append, List.forall_mem_cons]
      exact ⟨⟨⟨⟨.inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr (clip_clip _ _), .inr w.2.1, .inr (clip_clip _ _),
        S.seen_clip (z := 0) (ans := 0) (by decide) _, nofun⟩, fun q hq => .inr (by rw [high t (.inl (List.mem_map_of_mem hq))]; exact (System.holding yes).2 q hq)⟩, fun q hq => .inl (List.mem_map_of_mem hq)⟩, fun q hq => nomatch (none ▸ hq : q ∈ [])⟩)
    (List.forall_mem_cons.2 ⟨⟨nofun, 0, 0, nofun, decide_eq_true ⟨by omega, vol⟩, fun _ => rfl⟩, List.forall_mem_cons.2 ⟨⟨nofun, 0, 0, nofun, decide_eq_true ⟨by omega, vol⟩, fun _ => rfl⟩,
      List.forall_mem_singleton.2 ⟨by simp [How.reads, Mind.ids, Plans.start, Programs.start, State.ids], 0, 0, nofun, by simp [How.ok, ht, h0],
        fun t => (stacked_one (len := S.code.len) (T := S.tail) (τ := tail₁) (load := wts) h0 (S.startOnce H w t point)).symm⟩⟩⟩)
    (fun q hq => ⟨?ids, ?dep⟩) (fun h σ apart fixed first => ?based) (fun t i hi => ?known) nofun).imp fun seeds => .imp fun slot ⟨uniform, all⟩ => ?main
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
  refine ⟨⟨uniform.1, fun j q m e => ?_⟩, fun t => ?_⟩
  · have inside : In [0, 0] [S.tail - 1, S.rows - 1] := In.pair (Nat.zero_le _) (Nat.zero_le _)
    have one (n) (lt : n < H.slots) (a : ∀ t : S.Drawn H, tapeLeaf t n [S.tail - 1, S.rows - 1] = tapeLeaf t (slot j) [S.tail - 1, S.rows - 1]) : (slot j).1 = n := by
      have := congrFun (a fun u _ => if u = slot j then 1 else 0) [0, 0]
      rw [tapeLeaf, tapeLeaf, clip_in _ inside, clip_in _ inside, dif_pos ⟨lt, (flat_lt inside).trans_le vol⟩, dif_pos ⟨(slot j).2, (flat_lt inside).trans_le vol⟩] at this
      by_cases x : ⟨n, lt⟩ = slot j
      exacts [x ▸ rfl, by simp [x] at this]
    rcases m with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
    exacts [one 0 (by omega) (uniform.2 j _ (.head _) e), one 1 (by omega) (uniform.2 j _ (.tail _ (.head _)) e)]
  intro play kept
  obtain ⟨σ, values, columns, fits, -, first, pub, run⟩ := all t
  have shown : givenAns ∈ (S.lastState false).shown := pub.first.1 (by simp [Programs.start])
  obtain ⟨sent, -, e⟩ := run (fun σ _ => (S.index (S.offline false) σ, fun _ : ℕ => ([] : Bytes)))
    fun z σ ρ => if false then S.hoped (H.plan false false (W.branch w)) σ else allPass (S.cfg false) z σ ρ
  replace e : play = _ := e
  rw [e] at kept ⊢
  exact ⟨σ, ⟨columns, shown⟩, fits (of_decide_eq_true kept), rfl, rfl, (if_pos shown).trans (first _ (by simp [Programs.start, State.ids])), values⟩
end KL
