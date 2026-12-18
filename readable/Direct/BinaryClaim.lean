-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Closing binary roots is sound. -/
import Direct.BinaryState
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL hiding State
open Finset Binary.V
variable [Setting] {μ : Meanings} {Ω : Hashes} {b : Binary.V} {q : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State} {sheet : Sheet}
local notation "c" => Setting.parameters.cards
theorem Gains.then {s' s''} (h : Gains s s' 0) (g : Gains s' s'' 0) : Gains s s'' 0 := (h.trans g).congr fun _ => by simp
theorem Gains.holds {s' r} (h : Gains s s' 0) (a : o.Holds μ s' r) : o.Holds μ s r :=
  ⟨by simpa [h.worth] using a.1, { a.2 with bounded z m f := a.2.bounded z m (h.keeps _ f) }⟩
section
variable [Judge]
theorem wp_absorbE {e Q} (h : ∀ x : LeafV, x.shape = [2] → Bin.ext x.entry [] = e + b.known.sum →
    Q x ({ b with known := [e + b.known.sum] }, q, i, o, s)) : wp (absorbE.V e) (b, q, i, o, s) Q := by
  delta absorbE.V; wp_step
  have := ext_stored ⟨[], onNone (e :: b.known).sum⟩ []
  rw [this]; exact h _ rfl this
theorem wp_weighSpelled {k w Q} (fine : s.Fine) (h : ∀ F s', b.spelled[k]? = some F → Gains s s' 0 → s'.Fixed F.bits.key → Q () (b.weigh k w, q, i, o, s')) :
    wp (weighSpelled.V k w) (b, q, i, o, s) Q := by
  delta weighSpelled.V; wp_step
  refine wp_elim (fun _ => by wp_step) fun F e => ?_
  wp_use wp_fixed fine; rintro - s' ⟨g, f⟩; wp_step; exact h F s' e g f
end
theorem wp_masked {ι : Type} (J : Finset ι) {K bits further masks Q} (Good : List E → List E → Prop)
    (luck : ∀ k < K, ∀ r : List E, r.length = 3 * k → Pr [1, 1, 1] (fun raw => ¬ Good r (triple raw)) ≤ up (further k)) (pos : 0 < K)
    (w x : ι → ℕ → E) (μ Ω W) (fine : s.Fine) (ok : b.Shaped s) (h : ∀ y s', Gains s s' 0 → (b.masked masks K y).Shaped s' → y.point.length = 3 * K →
      (∀ k < K, Good (y.point.take (3 * k)) ((y.point.drop (3 * k)).take 3)) →
      ((b.masked masks K y).worth μ Ω W + y.factor * ∑ j ∈ J, Lines.fold y.point (w j) 0 * Lines.fold y.point (x j) 0 = 0 →
        b.worth μ Ω W + ∑ j ∈ J, ∑ i ∈ range (2 ^ (3 * K)), w j i * x j i = 0) → Q y (b.masked masks K y, q, i, o, s')) :
    wp (maskedSumcheckE.V masks K bits further) (b, q, i, o, s) Q := by
  delta maskedSumcheckE.V; wp_steps
  refine wp_mono (wp_sumcheckE J (b.mask μ masks) Good luck pos w x (b.worth μ Ω W)) ?_
  rintro y _ ⟨rfl, len, good, back⟩; wp_steps
  refine wp_weighSpelled fine fun F s' e g f => ?_
  wp_step
  exact h y s' g.at { (ok.mono fun _ _ => g.keeps _).weigh e f with } len good fun z => back (worth_masked e _ ▸ z)

structure _root_.Readable.FoldedRoot.V.Ok (x : FoldedRoot.V) : Prop where
  (good : ∃ l, x.root.Good l) (weighedRow : Weighed x.root x.terms) (six : x.fold.point.length = 6)
  (first : x.root.word.Unfolds [] (x.fold.point.take 3)) (second : x.root.word.Unfolds (x.fold.point.take 3) (x.fold.point.drop 3))
def owedBy (W : Roots) (folded : List FoldedRoot.V) : E := (folded.map (·.owed W)).sum
theorem sum_columnsIn (l : List BinaryRoot.V) (f : BinaryRoot.V → ℕ → ℕ → E) : ∑ j ∈ columnsIn l, f l[j.1.1] j.2.1 j.2.2 =
    (l.map fun x => ∑ card ∈ range c, ∑ i ∈ range x.length, f x card i).sum := by
  simp only [columnsIn, sum_sigma, sum_product, ← Fin.sum_univ_fun_getElem]
/-- Steps on roots: with the rider R' the claim gives that with R. -/
structure Closes (μ Ω b s) (R : E) (Ω' : Hashes) (b' : Binary.V) (s' : State) (R' : E) : Prop where
  (gains : Gains s s' 0) (fine : b'.Fine Ω' s') (later : Later Ω b b' Ω') (bits : b'.Bits μ → b.Bits μ)
  back : b'.worth μ Ω' (·.value) + R' = 0 → b.worth μ Ω (·.value) + R = 0
theorem Closes.trans {R Ω' b' s' R' Ω'' b'' s'' R''} (h : Closes μ Ω b s R Ω' b' s' R') (g : Closes μ Ω' b' s' R' Ω'' b'' s'' R'') :
    Closes μ Ω b s R Ω'' b'' s'' R'' := ⟨h.gains.then g.gains, g.fine, h.later.trans g.later, h.bits ∘ g.bits, h.back ∘ g.back⟩
variable (μ) (fine : s.Fine) (ok : b.Fine Ω s)
include fine ok
theorem Closes.refl (R) : Closes μ Ω b s R Ω b s R := ⟨.refl fine, ok, .refl, id, id⟩
theorem wp_foldRoots {Q} (h : ∀ out b' s', Closes μ Ω b s 0 Ω b' s' (owedBy (·.value) out) → (∀ x ∈ out, x.Ok) → Q out (b', q, i, o, s')) :
    wp foldRoots.V (b, q, i, o, s) Q := by
  delta foldRoots.V; wp_steps
  refine wp_ite (fun _ => wp_pure (h _ _ _ (.refl μ fine ok _) nofun)) fun _ => wp_listCases (fun _ => by wp_step) fun mask masks e => ?_
  simp only [List.partition_eq_filter_filter]
  obtain rfl : masks = b.masks.tail := by rw [e]; rfl
  wp_steps
  refine wp_bind (wp_choice fun _ => ?_); wp_steps
  have good x (m : x ∈ b.ready) := ok.good x (List.mem_of_mem_filter m)
  refine wp_masked (b := b.left) (columnsIn b.ready) (fun r js => ∀ x ∈ b.ready, x.word.Unfolds r js) (fun k _ r len => ?_) two_pos
    (fun j => b.ready[j.1.1].weight b.taken j.2.1 j.2.2) (fun j => b.ready[j.1.1].value j.2.1 j.2.2) μ Ω (·.value) fine ok.left
    fun y s' g shaped six luck back => wp_pure (h _ _ _ ⟨g, ⟨shaped, fun x m => ok.laid x (List.mem_of_mem_filter m),
      fun x m => ok.good x (List.mem_of_mem_filter m)⟩, fun _ m => ⟨m, rfl⟩, Bits.weigh (b := b.left), fun z => ?_⟩ (List.forall_mem_map.2 fun x m =>
      ⟨good x m, ok.weighed x m, six, luck 0 two_pos x m, by simpa [six, List.take_of_length_le] using luck 1 one_lt_two x m⟩))
  · simp only [not_forall, exists_prop]
    exact Pr_list _ _ _ fun x m => let ⟨_, g⟩ := good x m; x.word.unfolds_luck _ g.fits len
  · rw [sum_columnsIn _ fun x a e => Lines.fold _ (x.weight b.taken a e) 0 * Lines.fold _ (x.value a e) 0,
      sum_columnsIn _ fun x a e => ∑ r ∈ range _, x.weight b.taken a e r * x.value a e r, ← List.sum_map_mul_left] at back
    rw [add_zero, worth_left ok.toShaped ok.laid]
    exact back (by rwa [owedBy, List.map_map] at z)
omit ok in
/-- gs are the committed rows. -/
theorem wp_openEachRoot {Q} : ∀ (folded : List FoldedRoot.V) (gs : List (ℕ → ℕ → E)) (R : E), gs.length = folded.length → (∀ x ∈ folded, x.Ok) →
    (∀ out known s', Gains s s' 0 → out.map (·.1) = folded.map (·.root.length) → (∀ y ∈ out, RowLinear y.1 y.2) →
      (R + known.sum + (out.zipWith rowValue gs).sum = 0 → R + b.known.sum + owedBy (·.value) folded = 0) → Q out ({ b with known }, q, i, o, s')) →
    wp (openRoots.V folded) (b, q, i, o, s) Q := by
  intro folded; induction folded generalizing b s Q with
  | nil => exact fun _ _ _ _ h => wp_pure (h [] _ _ (.refl fine) rfl nofun id)
  | cons x l ih =>
    rintro (_ | ⟨g, gs⟩) R len all h; · cases len
    obtain ⟨⟨_, good⟩, a, six, u, v⟩ := all x (.head _)
    delta openRoots.V; rw [List.mapM_cons]; wp_steps
    refine wp_mono (wp_openRoot good a six u v g (R + b.known.sum + owedBy (·.value) l)) ?_
    rintro y _ ⟨rfl, linear, back⟩; wp_steps
    refine wp_absorbE fun _ _ _ => ?_
    wp_steps
    refine ih (fine.at none false) gs (R + rowValue (x.root.length, y.2) g) (Nat.succ.inj len) (fun z m => all z (.tail _ m)) fun out known s' gains lens rows more => ?_
    refine wp_pure (h ((_, y.2) :: out) known s' gains.at (congrArg _ lens) (List.forall_mem_cons.2 ⟨linear, rows⟩) fun z => ?_)
    simp only [List.zipWith_cons_cons, List.sum_cons, List.sum_nil, owedBy, List.map_cons, FoldedRoot.V.owed] at *
    linear_combination back (by linear_combination more (by linear_combination z))
theorem wp_openRoots {Q folded} (gs : List (ℕ → ℕ → E)) (len : gs.length = folded.length) (all : ∀ x ∈ folded, x.Ok) (h : ∀ out known s',
    Closes μ Ω b s (owedBy (·.value) folded) Ω { b with known } s' (out.zipWith rowValue gs).sum → out.map (·.1) = folded.map (·.root.length) →
      (∀ y ∈ out, RowLinear y.1 y.2) → Q out ({ b with known }, q, i, o, s')) : wp (openRoots.V folded) (b, q, i, o, s) Q :=
  wp_openEachRoot fine folded gs (worth μ Ω (·.value) { b with known := [] }) len all fun out known s' g lens rows back =>
    h _ _ _ ⟨g, { ok.gains g with }, fun _ m => ⟨m, rfl⟩, id, fun z => by
      simp only [worth, List.sum_nil, zero_add, onBits] at *; linear_combination back (by linear_combination z)⟩ lens rows
theorem wp_commitWithFolded {tables folded Q} (all : ∀ x ∈ folded, x.Ok) (h : ∀ Ω' b' s', Closes μ Ω b s (owedBy (·.value) folded) Ω' b' s' 0 →
    tables ⊆ b'.hashed → Q () (b', q, i, o, s')) : wp (commitWithFolded.V tables folded) (b, q, i, o, s) Q := by
  delta commitWithFolded.V; wp_steps
  have new := List.all_eq_true.1 ‹_›
  refine wp_mono (wp_commitRoot _ _) ?_
  rintro x _ ⟨rfl, rfl, -, good⟩; wp_steps
  obtain ⟨tails, fits⟩ := good.layout
  refine wp_openRoots μ (fine.at none false) { ok with } (x.toRootLayout.islands.map (rowIn x.value)) (by simpa using fits.count) all
    fun out known s' g lens rows => ?_
  wp_steps
  replace new : ∀ t ∈ ({ x with folded := out } : BinaryRoot.V).tables, _ := fun t m => of_decide_eq_true (new t m)
  refine h _ (joined { b with known } { x with folded := out }) _ ⟨g.gains.at, ⟨g.fine.joined new ⟨⟨tails, lens ▸ fits⟩, nodup_of_new new, nofun, rows⟩,
    .joined new g.fine.toShaped ok.laid, List.forall_mem_append.2 ⟨ok.good, List.forall_mem_singleton.2 ⟨_, { good with }⟩⟩⟩, later_joined new, id,
    fun z => g.back ?_⟩ (List.subset_append_left ..)
  rw [worth_joined (b := { b with known }) new g.fine.toShaped, BinaryRoot.V.islandsWorth, List.map_zip_eq_zipWith, add_zero] at z
  rwa [List.zipWith_map_right, List.zipWith_comm]
omit fine ok
variable {μ}
/-- Steps on both claims. -/
structure ClaimMoves (μ Ω b o s r) (R : E) (μ' Ω') (b' : Binary.V) (o' : Oracles.V) (s' : State) (R' : E) : Prop where
  (later : Oracles.V.Later μ o s μ' o' s') (words : Later Ω b b' Ω') (fine : o'.Fine μ' s') (ok : b'.Fine Ω' s')
  back : o'.Holds μ' s' r ∧ b'.worth μ' Ω' (·.value) + R' = 0 ∧ b'.Bits μ' → o.Holds μ s r ∧ b.worth μ Ω (·.value) + R = 0 ∧ b.Bits μ
namespace ClaimMoves
variable {r : F} {R : E} {μ' μ'' Ω' Ω'' b' b'' o' o'' s' s'' R' R''} (h : ClaimMoves μ Ω b o s r R μ' Ω' b' o' s' R')
theorem refl (fine : o.Fine μ s) (ok : b.Fine Ω s) : ClaimMoves μ Ω b o s r R μ Ω b o s R := ⟨later_refl, .refl, fine, ok, id⟩
theorem done {P : Prop} (h : ClaimMoves μ Ω b o s r 0 μ' Ω' b' o' s' 0) (p : P) : o.Later μ s μ' o' s' ∧ b.Later Ω b' Ω' ∧ o'.Fine μ' s' ∧ b'.Fine Ω' s' ∧ P ∧
    (o'.Holds μ' s' r ∧ b'.Debts μ' Ω' → o.Holds μ s r ∧ b.Debts μ Ω ∧ True) := ⟨h.later, h.words, h.fine, h.ok, p, by simpa [Debts] using h.back⟩
include h
theorem trans (g : ClaimMoves μ' Ω' b' o' s' r R' μ'' Ω'' b'' o'' s'' R'') : ClaimMoves μ Ω b o s r R μ'' Ω'' b'' o'' s'' R'' :=
  ⟨later_trans h.later g.later, h.words.trans g.words, g.fine, g.ok, h.back ∘ g.back⟩
theorem closes (g : Closes μ' Ω' b' s' R' Ω'' b'' s'' R'') : ClaimMoves μ Ω b o s r R μ' Ω'' b'' o' s'' R'' := have := fine_gains h.fine g.gains
  h.trans ⟨this.2, g.later, this.1, g.fine, fun ⟨a, e, bits⟩ => ⟨g.gains.holds a, g.back e, g.bits bits⟩⟩
/-- A step of O. -/
theorem spec {β} {m : StateT Oracles.V V β} {facts Q} (g : Spec m μ' o' s' 0 0 facts)
    (go : ∀ x μ'' o'' s'', ClaimMoves μ Ω b o s r R μ'' Ω' b' o'' s'' R' → facts x μ'' o'' s'' → Q x (o'', s'')) : wp m (o', s') Q :=
  wp_mono (g r h.fine) fun x p ⟨ν, later, fine, f, back⟩ => have e := h.ok.congr (Ω := Ω') (W := (·.value)) fun k _ a => (later.keeps k a).2
    go x ν _ _ (h.trans ⟨later, .refl, fine, (Binary.V.stable h.ok fun k _ => later.keeps k).1,
      fun z => ⟨by simpa using (back (by simpa using z.1)).1, e.1 ▸ z.2.1, e.2.1 z.2.2⟩⟩) f
theorem wp_holdToEnd {Q} (go : ∀ o'', ClaimMoves μ Ω b o s r R μ' Ω' { b' with held := sheet :: b'.held } o'' s' R' → Quiet o' o'' →
    Q () ({ b' with held := sheet :: b'.held }, q, i, o'', s')) : wp (Sheet.holdToEnd.V sheet) (b', q, i, o', s') Q := by
  delta Sheet.holdToEnd.V; wp_steps
  refine h.spec spec_hold ?_
  rintro - _ o'' _ g ⟨rfl, rfl, quiet⟩; wp_steps
  exact go _ { g with ok := { g.ok with } } quiet
theorem wp_spell {n masks Q} (go : ∀ x o'' s'', 
    ClaimMoves μ Ω b o s r R μ' Ω' (b'.spelt sheet x) o'' s'' R' → o''.bounded = o'.bounded → x.shape = [c, n, 128] → Q b'.spelled.size (b'.spelt sheet x, q, i, o'', s'')) :
    wp (Sheet.spell.V sheet n masks) (b', q, i, o', s') Q := by
  delta Sheet.spell.V; wp_steps
  refine h.spec spec_add_stops ?_
  rintro x _ o'' s'' g ⟨stops, rfl, quiet, picks, even, -, -, shape⟩; wp_steps
  refine g.wp_holdToEnd fun _ g quiet' => ?_
  wp_steps
  refine go x _ _ { g with ok := { g.ok with spelled F m := ?_ }, back z := g.back ?_ } (quiet'.2.2.2.1.trans quiet.2.2.2.1) shape
  · rcases List.mem_append.1 (Array.toList_push ▸ m) with m | m
    exacts [g.ok.spelled F m, List.mem_singleton.1 m ▸ ⟨⟨picks, shape ▸ stops⟩, even, (absurd rfl ·)⟩]
  · simpa [spelt, worth, onBits, Spelled.V.worth, Spelled.V.under, Bits, or_imp, forall_and] using z
theorem wp_addMasksE {n K Q} (go : ∀ masks x o'' s'', 
    ClaimMoves μ Ω b o s r R μ' Ω' (b'.spelt sheet x) o'' s'' R' → o''.bounded = o'.bounded → Q masks (b'.spelt sheet x, q, i, o'', s'')) :
    wp (Sheet.addMasksE.V sheet n K) (b', q, i, o', s') Q := by
  delta Sheet.addMasksE.V; wp_steps
  refine h.wp_spell fun x _ _ g e _ => ?_
  wp_steps; exact go _ x _ _ g e
end ClaimMoves

theorem spec_hashTables {tables rootA} : SpecB (hashTables.V tables rootA) μ Ω b q o s fun _ μ' _ b' o' s' =>
    μ' = μ ∧ o' = o ∧ Gains s s' 0 ∧ ∀ t ∈ tables, Table.asHashed.V t ∈ b'.hashed := fun i r fine ok => by
  have go {b' s' folded} (g : Closes μ Ω b s 0 Ω b' s' (owedBy (·.value) folded)) (all : ∀ x ∈ folded, x.Ok) := wp_commitWithFolded (q := q) (i := i) (o := o) μ
    (tables := tables.map Table.asHashed.V) (Q := fun _ p => ∃ Ω' b' s', p = (b', q, i, o, s') ∧ Closes μ Ω b s 0 Ω' b' s' 0 ∧ tables.map Table.asHashed.V ⊆ b'.hashed)
    g.gains.fine g.fine all
    fun _ _ _ u m => ⟨_, _, _, rfl, g.trans u, m⟩
  refine wp_mono (wp_ite (fun _ => wp_bind (wp_foldRoots μ fine.state.1 ok fun _ _ _ => go)) fun _ => wp_bind (wp_pure (go (.refl μ fine.state.1 ok _) nofun))) ?_
  rintro - _ ⟨Ω', b', s', rfl, g, m⟩
  exact ⟨μ, Ω', b', o, s', rfl, ((ClaimMoves.refl fine ok).closes g).done ⟨rfl, rfl, g.gains, fun t u => m (List.mem_map_of_mem u)⟩⟩
end Readable.Direct
