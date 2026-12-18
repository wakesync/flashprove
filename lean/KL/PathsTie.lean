-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsTie.lean: on a sealed file the programs answer as the verifier that takes a seal. -/
import KL.PathsKlv
import KL.PathsHeads
import KL.PathsDesk
import KL.PathsSystem
import KL.CardsPackedHide
namespace KL.Klv
open KL.File KL.Hash KL.Act KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Function
open Quick.Run (L)
open scoped NNRat
theorem mapped_ops {α β : Type} (f : α → β) (G) (out : Leaves Z → Coins Z → α) (works tree) (o : Ops) : ∀ σ ρ i j k,
    mapped f ((o.verifier G out σ ρ).dress (layout works tree) i j k) = (o.verifier G (fun σ ρ => f (out σ ρ)) σ ρ).dress (layout works tree) i j k := by
  induction o <;> intro σ ρ i j k <;> simp only [Ops.verifier, Iop.Verifier.dress, apply_ite (mapped f), mapped, show ∀ j, (layout works tree).cells j = some .place from fun _ => rfl, Option.elim_some, *]
  split <;> rfl
theorem points_seen (tag : Bytes) {D : Data} {part : KL.Part} (shape : part.data.lookup indexZ = some [1]) (e : D.lookup indexZ = some (pointsIn tag)) : D.leaves part indexZ = readLeaf [1] (tag.drop 32) := by
  simp only [Data.leaves, Data.rep, shape, e, pointsIn, Option.getD_some]
  refine tab_seen fun l m => ?_
  obtain _ | ⟨ha, ⟨⟩⟩ := m; rename_i a
  have e (n : ℕ) : Word.toZ ((n : ℤ) : Word.W) = (n : Z) := (Word.toZ_int _).trans (Int.cast_natCast _)
  interval_cases a <;> simp only [flat, volume, List.map_toArray, List.map_cons, List.map_nil, List.prod_nil, List.drop_drop] <;> exact e _
variable {T : Papers} {M : Meaning} {round total : ℚ≥0} {R : Ready} {k : Kept} {sealed : Bytes} {tag : Tag} (d : Bytes) (more : Data) (spans : ℕ) (room : Array ℕ)
/-- The texts at a layout. -/
abbrev Papers.laidAs (T : Papers) : Papers := { T with describe := d, data := more ++ T.data, spans, room }
theorem sealed_some (s : (keptOf T R).sealed sealed = some k) : let mine (A : Ahead) := A.checks.filter (!·.shared ((T.programs T.model).cfg true))
    ∃ q a b, Public.sizes (Public.front R.batch.1.ops) = some q ∧ Public.fit R.batch.1.ops R.batch.2.ops (mine R.batch.1) (mine R.batch.2) T.part.book.base (T.lists.map (·.1)) ∧
    (indexZ ∉ T.lists.map (·.1) ∧ indexZ ∉ T.index.made.map (·.1) ∧ T.part.data.lookup indexZ = some [1] ∧ T.part.data.lookup indexWord = none ∧ dom ∉ T.part.book.base) ∧
    (∀ second, keyedAhead q.1 q.2.2 sealed { pick R.batch second with checks := mine (pick R.batch second) } = some (pick (a, b) second)) ∧
    k = { keptOf T R with papers := T.slim.sealed (sealId T.indexFrame sealed ++ (sealed.drop 32).take 32) (sealed.take 32) q.1 q.2.2, batch := (a, b) } := by
  intro mine
  simp only [Kept.sealed, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at s
  obtain ⟨q, x, y, a, u, b, v, rfl⟩ := s
  have e : (keptOf T R).batch = (fun f : Ahead → Ahead => (f R.batch.1, f R.batch.2)) fun A => { A with checks := A.checks.filter (!·.shared ((T.programs T.model).cfg true)) } := by
    simp only [keptOf, show T.part.data.lookup 16777216 = some [1] from y.2.2.2.1, Option.isSome_some, if_true, cut]
  rw [e] at x y u v
  refine ⟨q, a, b, x, y.1, y.2, fun second => ?_, rfl⟩
  cases second; exact u
  split at v; swap; exact v
  rename_i z; cases v; exact (congrArg _ z).trans u
variable {inp} (hin : inp = T.terms.packedInputs (F := Z) spans room T.own) (log : Bool) (h : prepared T true round total = some R) (s : (keptOf T R).sealed sealed = some k)
  (named : tag.1 = sealId T.indexFrame sealed ++ (sealed.drop 32).take 32) (few : ∀ i ∉ T.lists.map (·.1), more.lookup i = none)
include hin h s named few
theorem online_sealed (d' front o x y) : let S := (T.laidAs d more spans room).reading M inp
    (online (k.papers.laidAs d' more spans room) true log k.batch o x y).rounds = mapped (meant S () fun b => (S.final b).checks)
      (S.roundsFrom sealed (Iop.isSecond o) (((S.tagged front).at ((drawString T.index.pieces).evaluate (hashBy true))).seenBoth ((), tag) x y)) := by
  intro S
  obtain ⟨q, a, b, sizes, -, ⟨z₁, z₂, z₃, z₄, -⟩, keyed, rfl⟩ := sealed_some s
  have A second := (Pair.ahead_ok ((prepared_safe (M := M) h).2.2.2 second)).1
  obtain ⟨ops, e, u⟩ := Option.map_eq_some_iff.1 (keyed (Iop.isSecond o))
  have size : S.indexSizes = q := by rw [Pair.indexSizes, Pair.defined, show S.steps false = _ from (A false).ops.symm]; exact congrArg (Option.getD · _) sizes
  rw [Guarded.roundsFrom, size, show S.steps _ = _ from (A _).ops.symm, show Public.keyed _ _ _ _ = _ from e, Option.elim_some]
  let V : Papers := (T.sealed tag.1 (sealed.take 32) q.1 q.2.2).laidAs d' more spans room
  have start need := both_fed (T := V) (M := M) (inp := inp) (congrFun (fed_eq (V.reading M inp) true) _) x y need
  simp only [online, ← u, cut, ← named]
  erw [List.filter_eq_self.2 fun _ h => (List.mem_filter.1 h).2, trim_left]
  simp only [(A _).works, (A _).checks, Guarded.batchLayout, ← getD_list (List.map _ _)]
  refine Eq.trans ?_ (mapped_ops ..).symm
  refine (rounds_ops (G := S.toGround) (makes T.kinds rfl) _ _ _ (fun _ _ _ => tests_eq (T := V) (M := M) hin (cs := fun b => (S.final b).checks) log) (Public.keyed_sane e ((A _).ops ▸ opsOf_sane ..)) _ _ 0 (start _)).trans ?_
  refine congrArg (Iop.Verifier.dress _ <| ops.verifier _ _ · 0) (funext fun i => ?_) |> (congrFun₃ · 0 0 0)
  refine if_congr .rfl rfl (if_congr .rfl rfl (if_congr .rfl rfl (if_congr .rfl rfl (if_congr .rfl rfl (ite_congr rfl (fun m => congrArg (Option.elim _ · _) ?_) fun _ => rfl)))))
  by_cases z : i = indexZ
  · subst z; exact (points_seen _ z₃ (by simp only [V, List.lookup_append, few _ z₁]; rfl)).trans (update_self indexZ _ (S.batchData ())).symm
  have w : i ≠ indexWord := fun w => by subst w; obtain ⟨p, m, e⟩ := List.mem_map.1 m; simpa [e] using List.lookup_eq_none_iff.1 z₄ p m
  refine .trans ?_ (update_of_ne z _ (S.batchData ())).symm
  simp only [V, S, Papers.reading, Papers.sealed, Data.leaves, Data.rep, List.lookup_append, List.lookup_cons, beq_false_of_ne z, beq_false_of_ne w]
end KL.Klv
