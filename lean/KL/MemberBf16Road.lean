-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberBf16Road.lean: each member of a text in bf16 has tensors in its key's format, which open to a member that runs alike. -/
import KL.MemberBf16Read
import KL.MemberBf16Placed
import KL.MemberBf16Key
import KL.ReadBf16Opens
namespace KL.Eval.Bf16
open KL.Bf16.Mix (Sizes)
open KL.Ends KL.Bridge KL.Klv Says
open Spec (Tensors prime)
open KL.Bf16 (numbers)
variable {G : Dsl.Floats} {X : KL.Bf16.Whole} {model : Dsl.Model} {E : Ends} {w : Tensors} {l K s sets} (fit : Dsl.Model.Fitting model G) (p : Placed G E l K s) (z : X.Z = G.Z) (v : X.ends.vocabulary = G.vocab)
include p
include fit z v
theorem Placed.shown {on} (F : X.Format w) (r : X.Ready) (formed : Words.formed X.Z) (h : ∀ i < X.Z.layers, ∀ q ∈ KL.Bf16.words X.Z i, on i q.1 → ¬X.given q.1 → ∀ l, List.Forall₂ (· ≤ ·) l (q.2.map Spec.Ix.top) → numbers w i q.1 l = lay G.Z E K s i q.1 l)
    (last : ∀ q ∈ KL.Bf16.lastShapes X.Z ++ X.endShapes, ¬X.given q.1 → ∀ l, List.Forall₂ (· ≤ ·) l (q.2.map Spec.Ix.top) → numbers w 0 q.1 l = lay G.Z E K s 0 q.1 l)
    (laid : ∀ i < X.Z.layers, on i "q" → X.fixed i → X.Z.Laid (numbers w i) (s i).row) : Shown X (sizesOf G) E K s on w := by
  refine ⟨z ▸ p.fits, F, r, ⟨formed, z ▸ plain_rows fit⟩, z ▸ h, fun _ _ m f => z ▸ last _ m (Shown.free f), laid, ⟨p.ends.1.1.trans v.symm, fun f => ?_⟩, fun i hi => z ▸ p.ends.1.2 ▸ (p.layers i (z ▸ hi)).1⟩
  have near : ¬G.Z.bound := z ▸ (r.bound · f); have short : ¬G.long := fun y => near ((facts fit).2.2.2.1.1 y)
  simp [p.ends.1.2, Dsl.Floats.context, near, short, z]
section
variable (F : X.Format w) (r : X.Ready) (formed : Words.formed X.Z) (h : X.Shows (lay G.Z E K s) (s · |>.row) sets w) (sub : X.sets ⊆ sets)
include F r formed h sub
theorem Placed.all : Shown X (sizesOf G) E K s (fun _ _ => True) w := p.shown fit z v F r formed (fun _ hi _ m _ f _ => h.layer sub hi m f) (fun _ m f _ => h.last sub m f) fun i hi _ => h.laid i hi
theorem Placed.runs (x : G.mix = none) {L} : ((read X G.long w).run L).Equivalent (Network.run (S := scheme) ⟨E, l⟩ L) := by
  have := (p.all fit z v F r formed h sub).read (L := L) p.seated (z ▸ p.deep) (fun _ _ => trivial) (fun y => z ▸ (facts fit).2.2.2.1.1 y) fun i hi => (p.layers i (z ▸ hi)).2.2.2.1 (x ▸ rfl)
  rw [show contextOf X.Z G.long = E.context by rw [p.ends.1.2, z]; rfl, ← p.ends.2] at this; exact this.symm
end
omit fit p z v
section
open KL.Bf16.Mix
variable {S : Sizes} {w' : Tensors} {N : ℕ → KL.Bf16.Layer} {row : ℕ → ℕ} {i : ℕ}
/-- The names that a layer has. -/
def Named (S : Sizes) (Z : KL.Bf16.Frame) (i : ℕ) (key : String) : Prop := (S.tight Z).gone ⟨.weight, i, key⟩ = false
theorem named {Z key} : Named S Z i key ↔ ¬Sizes.missed (.of Z i) key ∧ key ≠ "all/tenants" := by simp only [Named, Tight.gone, Tight.lacks_eq, Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq]; rfl
theorem Named.kept {Z key} (a : Named S Z i key) : S.filled Z w' i key = w' i key := by unfold Sizes.filled; split; exacts [rfl, Tight.filled_has a]
theorem laid_sets {Z} : (S.tight Z).core.sets ⊆ (S.laid Z).sets := fun q m => by
  by_cases e : Z.mix = []; swap; · unfold Sizes.laid Sizes.sparse; rw [if_neg e]; split; exacts [m, .tail _ m]
  rw [Sizes.laid, if_pos e]; obtain ⟨i, hi, m⟩ := List.mem_flatMap.1 m; refine .tail _ (List.mem_flatMap.2 ⟨i, hi, ?_⟩)
  simpa [Tight.kind, Kind.of, Tight.plan, Sizes.tight, Sizes.plan, KL.Bf16.Frame.hasScan, KL.Bf16.Frame.hasHeads, KL.Bf16.Frame.hasMany, KL.Bf16.Frame.kind, e, show Nat.testBit 15 0 ∧ Nat.testBit 15 1 ∧ Nat.testBit 15 3 by decide] using m
variable (same : ∀ q ∈ (S.laid X.Z).present X ++ (S.laid X.Z).sets, ∀ l, List.Forall₂ (· ≤ ·) l ((q.ixs ++ [Spec.Ix.num 3]).map Spec.Ix.top) → w' q.layer q.key l = w q.layer q.key l)
include same
theorem copied (q) (m : q ∈ (S.laid X.Z).present X ++ (S.laid X.Z).sets) (y) (le : List.Forall₂ (· ≤ ·) y (q.ixs.map Spec.Ix.top)) : numbers w' q.layer q.key y = numbers w q.layer q.key y := by
  rw [numbers, numbers, Finset.sum_congr rfl fun j k => by rw [same q m _ (List.map_append ▸ List.rel_append le (.cons (Nat.le_of_lt_succ (Finset.mem_range.1 k)) .nil))]]
theorem framed_same (q) (m : X.among i q ∈ X.sets) (a : Named S X.Z i q.1) (y) (le : List.Forall₂ (· ≤ ·) y (q.2.map Spec.Ix.top)) : numbers (S.filled X.Z w') i q.1 y = numbers w i q.1 y := by
  have : (S.laid X.Z).lacks ⟨.weight, i, q.1⟩ = false := by unfold Sizes.laid Sizes.sparse; split_ifs; exacts [rfl, (Bool.or_eq_false_iff.1 a).1, (Bool.or_eq_false_iff.1 a).1]
  rw [show numbers _ i q.1 y = numbers w' i q.1 y by rw [numbers, a.kept]; rfl]; simpa only [KL.Bf16.Whole.among_is] using copied same (X.among i q) (List.mem_append_left _ (Core.present_iff.2 ⟨m, by simpa only [KL.Bf16.Whole.among_is]⟩)) y (by simpa only [KL.Bf16.Whole.among_is])
variable (h : X.Shows N row (X.sets ++ (S.core X.Z).sets) w) (hi : i < X.Z.layers)
include h hi
theorem both_same {k} (lt : k < 2) (c : ((S.tight X.Z).kind i).both k) : numbers (S.filled X.Z w') 0 "all/tenants" [2 * i + k] = N 0 "all/tenants" [2 * i + k] := by
  have b : (2 * i + k) / 2 = i ∧ (2 * i + k) % 2 = k := by omega
  have m : bitsOf (Sizes.bits X.Z) ∈ (S.laid X.Z).sets := by
    unfold Sizes.laid Sizes.sparse; split_ifs with u y
    on_goal 1 => exact .head _
    swap; · exact .head _
    have := List.filter_eq_nil_iff.1 y; interval_cases k
    exacts [absurd c (by simpa using this _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, .head _⟩)), absurd c (by simpa using this _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, .tail _ (.tail _ (.head _))⟩))]
  have le : List.Forall₂ (· ≤ ·) [2 * i + k] ((bitsOf (Sizes.bits X.Z)).ixs.map Spec.Ix.top) := by simp [bitsOf, Nemotron.each, Spec.Ix.top, tops, volume, Sizes.bits]; omega
  refine .trans ?_ ((copied same _ (List.mem_append_right _ m) _ le).trans (h.same _ (List.mem_append_right _ (.head _)) (Shown.free (k := "all/tenants") (by decide)) _ le))
  rw [numbers, numbers, Finset.sum_congr rfl fun j u => ?_]; unfold Sizes.filled; split; · rfl
  simp [Tight.filled, bitsOf, b, c, show i < (S.tight X.Z).Z.layers from hi]
variable (F : (S.core X.Z).Format X (S.filled X.Z w'))
include F
theorem part_same (q) (m : q ∈ (if ((S.tight X.Z).kind i).attends then [((S.tight X.Z).at i).bits i] else []) ++ ((S.tight X.Z).at i).parts.flatMap (·.sets i)) (o : Named S X.Z q.layer q.key) (g : ¬X.given q.key) (y) (le : List.Forall₂ (· ≤ ·) y (q.ixs.map Spec.Ix.top)) :
    numbers (S.filled X.Z w') q.layer q.key y = N q.layer q.key y := by
  have m := List.mem_append_right ((S.laid X.Z).present X) (laid_sets (Tight.mem_layers hi m)); rw [numbers, o.kept]; exact (copied same q m y le).trans (h.same q ((Sizes.thin F).2 m) g y le)
theorem part_has (P) (m : P ∈ ((S.tight X.Z).at i).parts) (o : ∀ q ∈ P.shapes, Named S X.Z i q.1) : Has (numbers (S.filled X.Z w') i) (N i) P.shapes := fun _ _ y f =>
  part_same same h hi F _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨P, m, List.mem_map_of_mem y⟩)) (o _ y) (Shown.free f)
omit same h hi F in
theorem alone {u : Prop} [Decidable u] {a x y : Bool} (read : (if u then x else y) = true) (own : (if a then x else y) = true) (c : ¬(x && y)) : u ↔ a := by revert read own c; cases a <;> cases x <;> cases y <;> by_cases u <;> simp [*]
omit h hi
include fit p z v
theorem Placed.mixed (r : X.Ready) (formed : Words.formed X.Z) (x : G.mix = some S) (ok : S.ok X.Z X.B) (h : X.Shows (lay G.Z E K s) (s · |>.row) (X.sets ++ (S.core X.Z).sets) w) {L} :
    ((readMixed X S (S.filled X.Z w')).run L).Equivalent (Network.run (S := scheme) ⟨E, l⟩ L) := by
  obtain ⟨⟨strict, -, near, short⟩, fine⟩ := mixed_facts fit x
  have kinds (i k) : G.has i k = (X.Z.kind i).testBit k := by rw [Dsl.Floats.has, x, z]; rfl
  have a := p.shown fit z v (on := Named S X.Z) F.frame r formed (fun i hi q m o g y le => (framed_same same q (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem m⟩)) o y le).trans (h.layer (List.subset_append_left ..) hi m g le))
    (fun q m g y le => (framed_same same q (List.mem_append_right _ (List.mem_map_of_mem m)) (named.2 (by clear * - m; revert q; simp [KL.Bf16.lastShapes, KL.Bf16.Whole.endShapes, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys])) y le).trans (h.last (List.subset_append_left ..) m g le))
    fun i hi o g t a q b k c j two => by
      have u (y) (le : y ≤ 1) := framed_same same _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem (List.mem_append_left _ (KL.Bf16.Whole.turn_mem j))⟩))
        (named.2 (by have := named.1 o; revert this; unfold KL.Bf16.turnKey; split <;> simp [secondKeys, headKeys, gatedKeys, scanKeys, manyKeys])) [t, q, k, y] (by simp [Nemotron.each, Spec.Ix.top, tops, volume]; omega)
      rw [u 0 zero_le_one, u 1 le_rfl]; exact h.laid i hi g t a q b k c j two
  rw [sizesOf, x, Option.getD_some] at a
  have := a.mixed (L := L) (depth := fun i => if X.Z.hasGated i ∨ X.Z.hasMany i then 2 else 1) p.seated (z ▸ p.deep) fine (z ▸ ⟨congrArg (·.1) strict, congrArg (·.2.2) strict, near⟩) (fun i hi => ?_) fun i hi => ?_
  · rw [show variant ⟨E, l⟩ X.Z.turns .exact_scores = ⟨E, l⟩ by rw [show X.Z.turns = E.context by simp [p.ends.1.2, Dsl.Floats.context, near, short, z], show Softmax.exact_scores = E.softmax by rw [p.ends.2, short]; rfl]; rfl] at this
    rw [readMixed, Blend.program, List.map_congr_left (g := fun i => (List.range (if X.Z.hasGated i ∨ X.Z.hasMany i then 2 else 1)).map fun k => Floats.block (Blend.parts X S (S.filled X.Z w') i k)) fun i _ => by split <;> rfl]; exact this.symm
  all_goals obtain ⟨-, one, two, -⟩ := p.layers i (z ▸ hi); simp only [kinds] at one two
  · have := p.deep.2.2 i
    split <;> rename_i c <;> refine ⟨⟨by omega, ?_, by omega⟩, fun k lt => ?_⟩
    · exact this
    · interval_cases k <;> simpa [named, side, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys, Kind.halves, Kind.of, or_iff_not_imp_left] using c
    · split at two; exacts [(two.resolve_left (c <| .inl ·)).2, absurd (.inr two) c]
    · interval_cases k; simp [named, side, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys]
  rw [← z] at h; have name := Sizes.named (fun _ => ok) w' hi; have t := Fits.tenant (Z := X.Z) (E := E) (K := K) (s := s) i; clear a kinds
  have gated (d : X.Z.hasGated i ∨ X.Z.hasMany i) : (if (s i).gated then X.Z.hasGated i else X.Z.hasMany i) = true := by split_ifs at two ⊢; exacts [two.elim id fun y => d.resolve_right y.1, two]
  refine ⟨⟨?_, ?_⟩, fun d => ?_⟩
  · by_cases c : ((S.tight X.Z).kind i).both 0; exacts [by rw [Blend.usual, both_same same h hi two_pos c, add_zero, t.1]; simp [bit], alone name.1 one c]
  · split <;> rename_i c <;> simp only [c, if_true, if_false, Bool.false_eq_true] at one
    · refine ⟨by simp [named, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys, Kind.of, one], fun _ _ m f => ?_⟩
      cases List.mem_singleton.1 m; exact part_same same h hi F _ (List.mem_append_left _ (by rw [if_pos (by exact one)]; exact .head _)) (named.2 (by simp [Plan.bits, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys, Kind.of, one])) (Shown.free f)
    exact part_has same h hi F (S.scan.part X.Z) (by simp [Tight.plan, Plan.parts, Tight.kind, Kind.of, Sizes.tight, one]) (by simp [named, Scan.part, Scan.shapes, Scan.matrices, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys, Kind.of, one])
  replace d : X.Z.hasGated i ∨ X.Z.hasMany i := by_contra fun n => by simp [n] at d
  replace gated := gated d; refine ⟨?_, ?_⟩
  · by_cases c : ((S.tight X.Z).kind i).both 1; exacts [by rw [Blend.usual, both_same same h hi one_lt_two c, t.2]; simp [bit], alone (by have := name.2; rwa [if_pos d] at this) gated c]
  split <;> rename_i c <;> simp only [c, if_true, if_false, Bool.false_eq_true] at gated
  exacts [by simp [named, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys, Kind.of, gated], part_has same h hi F (S.experts.part X.Z) (by simp [Tight.plan, Plan.parts, Tight.kind, Kind.of, Sizes.tight, gated]) (by simp [named, Experts.part, Experts.shapes, secondKeys, headKeys, gatedKeys, scanKeys, manyKeys, Kind.of, gated])]
end
/-- **Each member is laid.** -/
theorem lays_floats {spec : Dsl.Spec} {T : Papers} {L : Setup} {V three base Y} (one : spec.families = [model]) (walked : model.floats = .ok V) (key : L.lineup.bare.core = V.core) (blank : pairBlank T L = [])
    (fits : Says.fits L.lineup three (unshared T L) T.terms.toManner base Y) {P} (m : P ∈ pair T L) {M} (member : IsMember spec M) : ∃ w, ((∀ i k l, 2 * |w i k l| < prime) ∧ P.branch.Format w) ∧
      ∀ w', P.branch.Format w' → (Shapes.of P.branch.once (setsOf T L)).Same w' w → ∃ N ∈ V.openedFloats w', (N.run spec.depth).Equivalent (eval spec M) := by
  obtain ⟨G, fit, rfl⟩ := Dsl.Model.floats_ok walked; have whole := (facts fit).2.2.1.2.1
  obtain ⟨⟨E, l⟩, rfl, inst, bounds⟩ : ∃ N, M = .bf16 N ∧ N.Instantiates model ∧ InBounds N G.Z.width G.latent := by
    cases M <;> obtain ⟨_, u, a, -, b⟩ := member <;> cases List.mem_singleton.1 (one ▸ u)
    iterate 3 cases fit.plain.1.symm.trans a.1.1
    exact ⟨_, rfl, a, by rw [← fit.sized.2.2.1, ← fit.sized.2.2.2]; exact b⟩
  obtain ⟨K, s, p⟩ := placed fit inst rfl bounds
  have voc {b e} (h : b * e = G.vocab / 256) : 8 * b * e * 32 = G.vocab := by rw [mul_assoc 8, h]; omega
  have bound (b : G.Z.bound) := (lone ((plain_rows fit).2 b)).1
  have plain {X} (j : X ∈ framing T L) (z : X.Z = G.Z) (v : X.ends.vocabulary = G.vocab) (formed : Words.formed X.Z) (x : G.mix = none) : ∃ w, ((∀ i k l, 2 * |w i k l| < prime) ∧ P.branch.Format w) ∧
      ∀ w', P.branch.Format w' → (Shapes.of P.branch.once (setsOf T L)).Same w' w → ((read X G.long w').run spec.depth).Equivalent (eval spec (.bf16 ⟨E, l⟩)) := by
    obtain ⟨r, e, h⟩ := Bridge.framed blank (z ▸ bound) j; obtain ⟨w, a, b⟩ := (h P m).2 (p.fits.lawful z)
    exact ⟨w, a, fun w' F u => p.runs fit z v ((h P m).1 ▸ F) r formed (b w' u) (e ▸ .refl _) x⟩
  have mixed {X S a b u C} (U : L.lineup = .hybrid G.Z S a b u) (j : ⟨X, C⟩ ∈ L.lineup.blend (unshared T L) T.terms.toManner) (z : X.Z = G.Z) (v : X.ends.vocabulary = G.vocab) (formed : Words.formed X.Z) (x : G.mix = some S) (whole : S.ok G.Z X.B → ∀ w, (S.laid G.Z).Format X w → (S.core G.Z).Format X (S.filled G.Z w)) : ∃ w, ((∀ i k l, 2 * |w i k l| < prime) ∧ P.branch.Format w) ∧
      ∀ w', P.branch.Format w' → (Shapes.of P.branch.once (setsOf T L)).Same w' w → ((readMixed X S (S.filled G.Z w')).run spec.depth).Equivalent (eval spec (.bf16 ⟨E, l⟩)) := by
    obtain ⟨⟨r, -, ok⟩, e, h⟩ := Bridge.blended blank (z ▸ bound) U j; have f := p.fits; rw [sizesOf, x, Option.getD_some] at f
    obtain ⟨w, a, b⟩ := (h P m).2 (f.lawful z) (f.mixed (mixed_facts fit x).2.1 fun i hi => (p.layers i hi).2.2.2.2 (x ▸ rfl))
    rw [← z] at e whole ⊢; exact ⟨w, a, fun w' F u => p.mixed fit z v (fun q y => u _ (List.mem_append_right _ (List.mem_map_of_mem (e ▸ y)))) (whole (z ▸ ok) _ (z ▸ (h P m).1 ▸ F)) r formed x (z ▸ ok) (by rwa [z])⟩
  unfold Dsl.Floats.lineup at key ⊢; have cards (y : L.lineup.spread = false) : (unshared T L).cards = 8 := if_neg (by simp [y])
  rcases y : G.long with _ | _ <;> rcases x : G.mix with _ | S <;> simp only [y, x, Option.elim, if_true, if_false, Bool.false_eq_true] at key ⊢ <;> rcases U : L.lineup <;> rw [U] at key fits <;>
    simp only [Lineup.bare, Lineup.stripped, Lineup.core, Lineup.computing, reduceCtorEq, Lineup.exact.injEq, Lineup.far.injEq, Lineup.hybrid.injEq] at key
  · obtain ⟨rfl, v, -⟩ := key; obtain ⟨-, -, -, -, ⟨-, formed⟩, -⟩ := of_decide_eq_true fits; replace v := voc v; rw [← cards (U ▸ rfl)] at v
    obtain ⟨w, a, b⟩ := plain (X := ⟨G.Z, unshared T L, _, _, _, T.terms.toManner, false⟩) (by rw [framing, U]; rfl) rfl (by exact v) formed x
    exact ⟨w, a, fun w' F u => ⟨_, (opened (K := ⟨0, 0, 0, 0, 0, 0, 0⟩) (P := { g := 0 }) (by rfl) (by exact v.trans (voc (mul_one _)).symm)).1, y ▸ b w' F u⟩⟩
  · obtain ⟨rfl, rfl, v, -⟩ := key; obtain ⟨-, -, -, -, ⟨-, formed⟩, -⟩ := of_decide_eq_true fits; replace v := voc v; rw [← cards (U ▸ rfl)] at v
    obtain ⟨w, a, b⟩ := mixed (X := ⟨G.Z, unshared T L, _, _, _, T.terms.toManner, true⟩) U (by rw [U]; rfl) rfl (by exact v) formed x fun ok _ => Sizes.whole fun _ => ok
    exact ⟨w, a, fun w' F u => ⟨_, (opened (P := { g := 0 }) (by rfl) (by exact v.trans (voc (mul_one _)).symm)).2.1, b w' F u⟩⟩
  swap; · have := (mixed_facts fit x).1.2.2.2; rw [y] at this; cases this
  obtain ⟨rfl, v, -⟩ := key; obtain ⟨-, -, -, -, ⟨-, -, formed⟩, -⟩ := of_decide_eq_true fits
  obtain ⟨w, a, b⟩ := plain (X := Far.Whole.near ⟨G.Z, _, _, _, _, 8, (unshared T L).slots, (unshared T L).spans, T.terms.toManner, (unshared T L).packed⟩) (by rw [framing, U]; rfl) rfl (by exact voc v) formed x
  exact ⟨w, a, fun w' F u => ⟨_, (opened (K := ⟨0, 0, 0, 0, 0, 0, 0⟩) (by rfl) (by exact (voc v).trans (voc (mul_one _)).symm)).2.2, y ▸ b w' F u⟩⟩
end KL.Eval.Bf16
