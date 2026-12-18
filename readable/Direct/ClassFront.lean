-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commit proof of a class in three parts, and its trees of products. -/
import Direct.ClassSteps
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset Products Once Model Menu
attribute [local irreducible] prime
variable [Setting] [M : Outline] {trees : List (ℕ × Readable.Tree)} {sets : List (String × Readable.Values)} {within : List (String × String)}
  {ids : Array Tensor.V} {x : Format.V} {points : List SetPoints.V} {tops : List Products.V} {s : State}
local notation "c" => cardCount
local notation "tiled" => tiledOf trees sets x
local notation "leaves" => fun θ => gapLeaves points (tiledEntries x tiled θ)
omit M in
theorem probes_first [Judge] {l : List Readable.Tree} (h : ∀ T ∈ l, T.Fine) : Probes (firstTests.V l)
    ((∀ T ∈ l, ∀ a ∈ T.areas, a.tile > 0 → a.Counted T) ∧ ∀ y ∈ Setting.parameters.forms, y.Counted) (∀ {a b}, WordBits a b → ∀ y ∈ Setting.parameters.forms, y.Hot) :=
  fun s W f => wp_bind (wp_pure (wp_bind (wp_newWork (wp_then (Probes.forM (fun T m => .forM fun a k => tests_tiles ((h T m).on a (List.mem_of_mem_filter k))) _ W f)
    fun _ _ ⟨_, δ, g, a, b⟩ => wp_mono (tests_pages _ (W + δ) g.fine) fun _ _ ⟨n, ε, g', a', b'⟩ => ⟨fun k y m => k.hot (n y m).1 (n y m).2.choose_spec, δ + ε, g.at.trans g',
      fun p => by rw [a (by simpa using p.1), a' p.2, add_zero], fun u z => have := b' u (add_assoc W δ ε ▸ z); ⟨(b u this.1).1, by simpa using (b u this.1).2, this.2⟩⟩))))
omit M in
theorem probes_last [Judge] : Probes (lastTests.V (trees.map (·.2)) within) (WordBits (labelled trees) within) := fun s W f =>
  wp_bind (wp_pure (wp_bind (wp_require fun _ => wp_bind (wp_newWork (wp_mono (tests_words _ W f) fun _ _ => .imp_right (.imp fun _ => .imp_left (·.at)))))))
variable (trees sets x points tops) in
def growTrees : V TreesV := ((countedOf trees sets x).zip tops).mapM fun q => do pure (q.1.oracle, ← q.1.trees (points[(Format.sets.V x).idxOf ·]!) q.2)
/-- Claims on rows of tiles are taken. -/
def TakesCells [Walk] (I : Order) (rows : ℕ) : Prop := ∀ (y : Chunk) z (t : Products.V), y.Fine → t.rows = y.member.rows ∧ t.leaves = y.member.columns → t.Ended →
  (∀ row, t.counts row * t.counts row = t.counts row) → Adds I (StateT.lift (fromO (Chunk.claimLeaves.V y z t))) fun θ =>
    t.worth c fun card j row i => z j row - y.area.inTile y.tree (θ rows) card (y.tile row) i
variable (trees sets x points) in
def Sprouted (l : List (Products.V × (Products.V → FV Unit))) : Prop := ∀ p ∈ l, (p.1.Fine ∧ 2 ≤ p.1.name) ∧ ∀ t, p.1.Like t → t.Ended →
  ∀ [Walk] I lucky, Floor I lucky → TakesCells I (x.advice + 1) → Adds I (p.2 t) fun θ => t.worth c (t.own (leaves θ))
theorem Primed.plain (h : Primed trees sets within ids x) (p : Pointed (Format.sets.V x) points) {own} (m : own ∈ Format.sets.V x) :
    points[(Format.sets.V x).idxOf own]!.onLimb = none := by
  have s := h.set m; have := (List.forall₂_iff_get.1 p).2 _ s.1 (p.length_eq ▸ s.1)
  rw [getElem!_pos points _ (p.length_eq ▸ s.1), ← Option.not_isSome_iff_eq_none]
  simpa [(getElem!_pos (Format.sets.V x) _ s.1).symm.trans s.2] using this
theorem Primed.grow [Judge] (h : Primed trees sets within ids x) (p : Pointed (Format.sets.V x) points)
    (top : OnTops ((countedOf trees sets x).map (·.toMember)) tops) (fine : s.Fine) :
    wp (growTrees trees sets x points tops) s fun out s' => ∃ δ : F, Gains s s' (fun _ => δ) ∧
      (∀ q ∈ out, q.1 ∈ x.advice :: trees.map (·.1) ∧ Sprouted trees sets x points q.2) ∧
      ∀ θ, allWorth c tops (leaves θ) = δ + (out.map fun q => allWorth c (q.2.map (·.1)) (leaves θ)).sum := by
  have one n (m : Counted.V) (e : (countedOf trees sets x)[n]? = some m) factors k s (f : State.Fine s) : let t := Member.trees.V m.toMember (2 + n) factors k
      wp (m.trees (points[(Format.sets.V x).idxOf ·]!) t) s fun l s' => ∃ δ : F, Gains s s' (fun _ => δ) ∧ Sprouted trees sets x points l ∧
        ∀ θ, t.worth c (t.own (leaves θ)) = δ + allWorth c (l.map (·.1)) (leaves θ) := by
    intro t; rw [countedOf, List.getElem?_append, List.length_map] at e
    split at e <;> rw [List.getElem?_map, Option.map_eq_some_iff] at e <;> obtain ⟨y, e, rfl⟩ := e
    · obtain ⟨ok, one, sub⟩ := h.chunk (List.mem_of_getElem? e)
      refine wp_then (ok.marked one f) fun q _ ⟨δ, g, good, l, marked, worth⟩ => wp_pure ⟨δ, g, List.forall_mem_singleton.2
        ⟨⟨good, l.2.2.2.2.1 ▸ Nat.le_add_right ..⟩, fun u l' ended _ I _ _ takes => (takes y q.2 u ok ⟨l'.2.1.trans l.2.1, l'.2.2.1.trans l.2.2.1⟩ ended
          (l'.2.2.2.1 ▸ good.2.1)).congr fun θ => ?_⟩, fun θ => ?_⟩
      · simp only [ended.worth, l'.own, l.own, l'.1, l'.2.1, l'.2.2.2.1, l.1, l.2.1]
        refine sum_congr rfl fun card _ => sum_congr rfl fun j hj => sum_congr rfl fun row m => sum_congr rfl fun i _ => congrArg _ ?_
        obtain ⟨a, b⟩ := marked row (mem_range.1 m)
        cases k : y.setAt (y.tile row); · simp [a, k]
        simp [V.own, Member.trees.V, gapLeaves, tiledEntries, e, k, gapAt, SetPoints.V.gap, h.plain p (sub row (mem_range.1 m) _ k), b j (mem_range.1 hj) _ k,
          -List.getElem!_eq_getElem?_getD]
      · simp only [allWorth, List.map_singleton, List.sum_singleton, l.own]
        exact worth _ fun card j row i k => by simp [V.own, t, Member.trees.V, gapLeaves, tiledEntries, e, k]
    obtain ⟨m, r⟩ := mem_reading.1 (List.mem_of_getElem? e); obtain ⟨_, _, kind, -⟩ := (h.members y m).2 r
    refine wp_pure ⟨0, .refl f, List.forall_mem_map.2 fun u hu => ?_, fun θ => by
      simp only [List.map_map, Function.comp_def, List.map_id', zero_add]; exact (worth_apart ..).1.symm⟩
    obtain ⟨a, rows, columns, all, name, parted⟩ := (worth_apart c 0 ..).2 u hu
    refine ⟨⟨a, name ▸ Nat.le_add_right ..⟩, fun v l ended _ I _ Φ _ =>
      (adds_claimLeaves Φ kind r ended (l.2.2.2.1.trans all) (l.2.2.2.2.2.2 parted)).congr fun θ => congrArg _ ?_⟩
    funext card j row i
    simp [V.own, gapLeaves, gapAt, tiledEntries, SetPoints.V.gap, Atom.V.inRow, l.2.1, l.2.2.1, l.2.2.2.2.1, rows, columns, name, Atom.counted.V,
      List.getElem?_eq_none (not_lt.1 ‹_›), getElem!_def (Format.reading.V ..), e, -List.getElem!_eq_getElem?_getD, h.plain p (mem_sets m)]
  have n : (countedOf trees sets x).length = tops.length := by simpa using top.length_eq
  refine wp_mono (wp_mapM (fun done out s' => ∃ δ : F, Gains s s' (fun _ => δ) ∧ (∀ q ∈ out, q.1 ∈ x.advice :: trees.map (·.1) ∧ Sprouted trees sets x points q.2) ∧
    ∀ θ, allWorth c (done.map (·.2)) (leaves θ) = δ + (out.map fun q => allWorth c (q.2.map (·.1)) (leaves θ)).sum) ⟨0, .refl fine, nofun, by simp [allWorth]⟩ ?_)
    fun _ _ => by rw [List.map_snd_zip n.ge]; exact id
  rintro done q rest out s' e ⟨δ, g, all, so⟩
  obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem (show q ∈ (countedOf trees sets x).zip tops by simp [e])
  replace lt : k < tops.length := by simpa [n] using lt
  obtain ⟨_, _, is⟩ := (List.forall₂_iff_get.1 top).2 k (top.length_eq ▸ lt) lt
  simp only [List.get_eq_getElem, List.getElem_zipIdx, List.getElem_map, List.getElem_zip] at is ⊢
  refine wp_then (is ▸ one k _ (List.getElem?_eq_getElem (n ▸ lt)) _ _ _ g.fine) fun l _ ⟨ε, g', a, b⟩ => wp_pure ⟨δ + ε, g.trans g',
    List.forall_mem_append.2 ⟨all, List.forall_mem_singleton.2 ⟨h.asked.2.2 _ (List.getElem_mem _), a⟩⟩, fun θ => ?_⟩
  simp only [allWorth, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at *; linear_combination so θ + b θ

abbrev Opener := (Array Tensor.V × Format.V) × List Words × (List SetPoints.V × List Products.V) × TreesV × Tie.V
variable (trees sets within) (stated : V (Array Tensor.V × Format.V))
/-- The steps up to the tie. -/
def opener : OV Opener := do
  let y ← .lift stated; let x := y.2
  .lift (V.require ((∀ q ∈ sets, q.2 ∈ Format.sets.V x) ∧ ∀ q ∈ trees, q.1 ∈ Format.oracles.V x ∧ q.1 < x.advice ∧ q.2.tensors.length < 2 ^ 20))
  .lift (V.ghost (·.tiled (y.1, x, trees, tiledOf trees sets x)))
  .lift (V.require ((x.advice :: trees.map (·.1)).Nodup ∧ ∀ m ∈ countedOf trees sets x, m.oracle ∈ x.advice :: trees.map (·.1)))
  let advice ← commitWords.V "advice" ((Format.reading.V x x.advice).map (Atom.rowsOnCard.V ·.1))
  let q ← batchInSets.V ((countedOf trees sets x).map (·.toMember)) (Format.sets.V x)
  let out ← .lift (growTrees trees sets x q.1 q.2)
  return (y, advice, q, out, ← tie.V (← StateT.get).stack[0]!.oracle)
def planted (d : Descent.V) : Descent.V := trees.foldl (fun d q => { d with commitments := d.commitments.insert q.1 (.inr (.inr q.2)) }) d
def Opener.state (y : Opener) (d : Descent.V) : Descent.V := let d := planted trees d
  { d with commitments := d.commitments.insert y.1.2.advice (.inr (.inl y.2.1)) }
def Opener.middle (y : Opener) : FV Tie.V := let x := y.1.2; let out := y.2.2.2.1
  do bringToRows.V out (fun _ => pure ()) x.advice (← (trees.map fun q => (q.1, Tree.kept.V q.2)).foldlM (openKept.V out fun _ => pure ()) x.rules.toList)
     y.2.1.forM fun w => StateT.lift (fromO (Words.close.V w))
     pure y.2.2.2.2
def batchAlone (a : Tensor.V) : FV PUnit := do
  StateT.modifyGet fun d => ((), { d with vectors := #[] }); batchIn.V a (a.wide.map 0) [← StateT.lift (fromP V.fresh)]
def Opener.rest (y : Opener) : FV Tie.V := do
  let copy ← y.middle trees
  StateT.lift (fromP (firstTests.V (trees.map (·.2)))); y.1.1.toList.forM batchAlone
  StateT.lift (fromP (lastTests.V (trees.map (·.2)) within)); pure copy
theorem proveTiled_eq (d) : proveTiled.V trees sets within stated d = fromO (opener trees sets stated) >>= fun y => y.rest trees within (y.state trees d) := by
  have a (l : List (ℕ × Readable.Tree)) : (l.forM fun q => Tree.register.V q.2 q.1) = StateT.modifyGet fun d => ((), planted l d) := by
    induction l with
    | nil => rfl
    | cons q l ih => rw [List.forM, ih]; rfl
  have b (α β γ : Type) (l : List α) (f : α → V β) (g : α → β → γ) : (l.mapM fun q => StateT.lift (fromP (f q)) >>= fun z => (pure (g q z) : FV γ)) =
      StateT.lift (fromP (l.mapM fun q => f q >>= fun z => pure (g q z))) := by
    induction l with
    | nil => rfl
    | cons q l ih => rw [List.mapM_cons, List.mapM_cons, ih]; rfl
  unfold proveTiled.V prove.V opener Opener.rest Opener.middle growTrees
  simp only [a, List.map_map, Function.comp_def, decide_eq_true_eq, List.all_eq_true, bind_assoc]
  have step {α} {m : OV α} {k : α → FV Tie.V} {g : α → OV Opener} {h d} (e : ∀ y, k y d = fromO (g y) >>= h) :
      (StateT.lift (fromO m) >>= k) d = fromO (m >>= g) >>= h := congrArg (fromO m >>= ·) (funext e)
  have set {u : Descent.V → Descent.V} {k : Unit → FV Tie.V} {d z} (e : k () (u d) = z) : (StateT.modifyGet (fun d => ((), u d)) >>= k) d = z := e
  refine set (step fun _ => step fun _ => step fun _ => step fun _ => step fun _ => set (step fun _ => ?_))
  erw [b]; exact step fun _ => step fun _ => step fun _ => rfl
variable {trees} in
theorem Opener.stands [Walk] {I w r} {y : Opener} (kept : ∀ q ∈ trees, TakesTiled I q.1 (Tree.claim.V q.2))
    (words : Takes I y.1.2.advice (takeRows.V (.inr (.inl y.2.1)))) : let d := y.state trees (Descent.start.V 0)
    Taking I d ∧ (I [] w r → StandsOn I d w r) := by
  have a (l : List (ℕ × Readable.Tree)) (h : ∀ q ∈ l, TakesTiled I q.1 (Tree.claim.V q.2)) (d) (t : Taking I d) :
      Taking I (planted l d) ∧ ∃ e, planted l d = { d with commitments := e } := by
    induction l generalizing d with
    | nil => exact ⟨t, _, rfl⟩
    | cons q l ih => exact ih (fun q m => h q (.tail _ m)) _ (t.insert (fun _ _ _ _ _ _ _ _ _ _ _ _ => Walk.fail) (by rintro _ ⟨⟩; exact h q (.head _)))
  obtain ⟨t, e, k⟩ := a _ kept (Descent.start.V 0) ⟨nofun, nofun⟩
  have t : Taking I (y.state trees (Descent.start.V 0)) := t.insert words nofun
  exact ⟨t, fun h => by
    rw [state, k] at t ⊢
    exact ⟨⟨nofun, nofun, nofun, nofun, rfl⟩, t, same_rider h fun _ => by simp [Descent.V.owed, Descent.start.V]⟩⟩
end Readable.Direct
