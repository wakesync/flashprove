-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Attention of the hybrid family. -/
import Direct.MenuSuperProject
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Super
open KL KL.Spec Model Readable.Menu
open KL.Menu (Depth)
open Readable.Menu.Hybrid
open Nemotron (laid prescribed cell tok each)
open KL.Super (afterNarrow)
open KL.Super.Hybrid (Source d keyHead attended ending switch middle more AttentionRules.gap AttentionRules.top AttentionRules.weight AttentionRules.words AttentionRules.scores
  AttentionRules.heads AttentionRules.pairs)
open KL.Super.Attention (steps)
open KL.Super.AttentionRules (atTop)
open Nemotron.Axis (c keyspan)
open scoped Classical
variable [Setting] [Booked] [Depth] [O : Orderly] [Fact Sane] [M : Outline] {B : Batch} [S : Classy B] [Menu.Reach] {layer : String} {i : ℕ} [Y : LayerNo layer i] {st : List String}
  {x : Both} {H : Known} {w : String → Tensor.V} {r : Source} {tabs : List Tab}
attribute [local instance] superBounds SuperCut.cut SuperCut.bytes
local notation "ι" => (256 + (i + 1) : ℕ)
local notation "κ" => under i "attention" st
local notation "ζ" => zone layer "attention"
local notation "μ" => kindOf layer "attention"
omit Y in
/-- A table with an index for each variable. -/
theorem Berth.all {K : Masks} {Z : Zone} {t A n} (D : Dict) (G : t.Fair) (e : Grid.sized.V t = A) [Z.Marks A] (u : Z.Switched A) (V : D.Valid) (p : (Readable.bare A).Perm D.axes)
    (o : ¬K.stored n) (fresh : (∀ v ∈ D.vars, v.name ≠ 94) ∧ K.switch.free = []) : Berth K Z D t ⟨n, Nemotron.each D.vars⟩ (D.map (·.2)) := by
  have a : (D.map (·.2)).flatten.Perm (Grid.axes.V t) := by
    rw [← List.flatMap_def, ← show Readable.bare (Grid.sized.V t) = _ from bare_masked.trans G.axes.2.1.unmasked.bare, e]; exact p.symm
  exact ⟨V, G, e ▸ Zone.spans_perm u p, spells_each D rfl fun _ => id, ⟨a.nodup_iff.2 G.axes.1, a.subset, fun _ m _ => a.symm.subset m⟩,
    by rw [Free.each]; exact fun _ _ => .rfl, o, by rw [Free.each, fresh.2, List.append_nil]; exact fresh.1⟩
abbrev kD : Var × Axes := (Nemotron.Axis.key, [Model.key])
abbrev spanD (B : Batch) : Var × Axes := (keyspan B, [keySpan])
abbrev tD (B : Batch) : Var × Axes := (tileVar B, [row, fold])
local notation "D" => ([(Batch.card B, [card]), (Batch.slot B, [slot]), tD B, hD, (Spec.pos, [Model.pos]), qD, kD] : Dict)
local notation "F" => ([qD, hD] ++ Seats.dict B : Dict)
local notation "E" => ([tD B, spanD B, kD] : Dict)
omit Y in
theorem seats_are : Seats.dict B = [(B.slot, [slot]), (B.card, [card]), (B.span, [span]), (Spec.pos, [Model.pos])] := rfl
macro "amid" : tactic => `(tactic| (intro q m; simp only [seats_are, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m ⊢
                                    clear * - m; (try casesm* _ ∨ _) <;> simp only [*, true_or, or_true]))
omit Y in
theorem newName_apart {A C G : Axes} (h : ∀ a ∈ G, a ∉ A) : G.map (newName A C) = G := (List.map_congr_left fun a m =>
  (newName_cases A C a).resolve_right fun k => h a m (List.of_mem_zip k).1).trans (List.map_id _)
include Y in
theorem zoned_earlier {n y} (h : NamedOn x n (keyGroups' B) ((μ).tokens ++ Bounds.keyHead :: entries) y) :
    Zoned ζ x [(B.card, [card]), (B.slot, [slot]), spanD B, kD, hD, cD] (earlier.V y) ((Spec.Ex.leaf n (Nemotron.earlier B [keyHead, c])).val x.W) := by
  have s : Spells [(B.card, [card]), (B.slot, [slot]), (keyspan B, [span]), (Nemotron.Axis.key, [Model.pos]), hD, cD] (Nemotron.earlier B [keyHead, c])
      ([card] :: [slot] :: ([span] ++ [Model.pos]) :: [hD.2, entries]) := .one (by simp) (.one (by simp) (.two (by simp) (by simp) (.one (by simp) (.one (by simp) .nil))))
  have e : Readable.bare (text (B := superBounds)) = [span, Model.pos] := (bare_eq (A := position) Names.bare).trans S.position
  have k {C : Axes} (s : C ⊆ card :: slot :: (hD.2 ++ entries)) : C.map (newName [span, Model.pos] [keySpan, Model.key]) = C :=
    newName_apart fun a m => Names.disjoint _ [span, Model.pos] (by decide +kernel) a (s m)
  refine (h.on («D» := [(B.card, [card]), (B.slot, [slot]), (keyspan B, [span]), (Nemotron.Axis.key, [Model.pos]), hD, cD])
    (by simp only [keyGroups', Seats.groups, S.position]; exact s) (lights_tokens fun u m => .inl (List.mem_append_right [card, slot, span, Model.pos] (show u ∈ hD.2 ++ (entries ++ []) from (List.append_nil entries).symm ▸ m)))).rename
    (e ▸ Names.bare) (show Bare [keySpan, Model.key] from Names.bare) ?_ ?_ ?_
  · rw [show text (B := superBounds) = [span, Model.pos] from S.position]; exact List.forall_mem_cons.2 ⟨rfl, List.forall_mem_singleton.2 rfl⟩
  · rw [e, show Readable.bare (keys (B := superBounds)) = [keySpan, Model.key] from rfl]; simp only [List.forall_mem_cons]
    rw [k (C := [card]) (by simp), k (C := [slot]) (by simp), k (C := hD.2) (by within), k (C := entries) (by within)]
    simp [newName, List.lookup_cons, show (Model.pos == span) = false by simp [Model.pos, span, axis]]
  · exact fun p m i _ => KindZone.all [span, Model.pos] (by decide +kernel) _ (e ▸ (List.of_mem_zip m).1) i
omit Y in
theorem bits_eq (seats : KL.Menu.seats B) : positionBits (B := superBounds) = 10 + more B ∧ (more B = 0 ∨ more B = 2 ∨ more B = 3) := by
  have : positions = B.spans * 32 := by rw [positions, S.position, S.spans.1]; rfl
  rw [positionBits, this, more, show Bounds.chunks = 1 from rfl]; obtain e | ⟨-, e | e⟩ := seats <;> rw [e] <;> decide
omit Y in
theorem later_facts {K : Masks} (l : K.Lacks [2, 4, 35]) : let z := @Spec.later _ (KL.Menu.fold B) B
    K.sums z = z ∧ z.free ⊆ [B.card, B.slot, tileVar B, Spec.pos, Nemotron.Axis.key] := by
  have a {z} : K.masked B.span z = z := Masks.masked_none (l.find (.head _))
  have b {z} : K.masked (keyspan B) z = z := Masks.masked_none l.find
  have c {z} : K.masked B.listed z = z := Masks.masked_none (l.find (by simp [Batch.listed]))
  refine ⟨by unfold Spec.later; split <;> simp [Spec.ahead, show (KL.Menu.fold B).on = true from rfl, Spec.foreign, Spec.triangle, Spec.datum, Batch.reads, a, b, c], ?_⟩
  simp only [Spec.later, Spec.foreign, Spec.triangle, Spec.ahead, show (KL.Menu.fold B).on = true from rfl, if_true]
  split <;> (try split) <;> frees [Spec.datum, Batch.reads]
omit Y in
theorem rulings : let _ := KL.Menu.fold B; let cs := AttentionRules.scores B ι; let cw := AttentionRules.words B ι; let seen := [tileVar B, keyspan B, Nemotron.Axis.key]
    let tw := Spec.triangle B * AttentionRules.weight B ι; let total := cw.number (41 + more B + 20) (32 + more B) + cw.number (41 + more B + 20 + (32 + more B)) (32 + more B) + 1
    Ruly κ cs (AttentionRules.gap B ι - steps.value cs 0) ∧ Ruly κ cw (cw.number 31 (10 + more B) - (.sums [tileVar B, Nemotron.Axis.key] (Spec.inRow B * atTop cs) - 1)) ∧
    Ruly κ cw (total - .sums seen tw) ∧ Ruly κ cw (cw.number (41 + more B) 20 * total + cw.number (41 + more B + 20) (32 + more B) - .num (2 ^ 41)) ∧
    (cw.number (41 + more B) 20 * KL.Super.stored B ι "attention/attend/sums" AttentionRules.heads).free ⊆ varsOf (tok B AttentionRules.heads) ∧
    (Ex.sums seen (tw * .leaf (cell ι "attention/project/v") (Nemotron.earlier B [keyHead, c]))).free ⊆ varsOf (tok B AttentionRules.heads) := by
  intro _ cs cw seen tw total
  have lf := (later_facts (B := B) (K := κ) lacks).2
  have tf : (Spec.triangle B).free ⊆ [tileVar B, B.span, keyspan B] := by unfold Spec.triangle; split <;> frees []
  simp only [List.subset_def, List.mem_cons, List.not_mem_nil, or_false] at lf tf
  refine ⟨⟨by unfold AttentionRules.gap; loose, fun a => ?_⟩, ⟨by loose, fun a => ?_⟩, ⟨.add rfl, fun a => ?_⟩, ⟨by loose, fun a => ?_⟩, fun a => ?_, fun a => ?_⟩ <;>
    have := @lf a <;> have := @tf a <;>
    free_simp [cs, cw, seen, tw, total, AttentionRules.gap, AttentionRules.top, AttentionRules.words, AttentionRules.scores, AttentionRules.weight, AttentionRules.pairs, KL.Super.entry,
      KL.Super.stored, AttentionRules.heads, Nemotron.earlier, Spec.inRow, Spec.datum, KL.Super.AttentionRules.atTop, Nemotron.Pieces.value, Nemotron.Pieces.pick, Free.token,
      show 0 < steps.widest by decide, show 0 < 10 + more B by omega, show 0 < 32 + more B by omega] <;> grind
omit Y in
theorem _root_.Readable.Direct.Zoned.overAll {Z G a A z} [KindZone Z] (U : Dict) (h : Zoned Z x (U ++ G) a (Spec.Ex.val x.W z)) (V : Dict.Valid (U ++ G)) (p : Readable.bare A = U.axes) (C) {l} [Names C l]
    (e : U.axes = C := by rfl) (o : ∀ s ∈ limited, stem s ∉ l.map stem := by decide +kernel) : Zoned Z x G (Tensor.summed.V a A) ((z.sums U.vars).val x.W) :=
  (h.sums' U V (.of_eq p) (e ▸ KindZone.all C o)).congr fun _ _ _ _ => val_sums.symm
omit Y in
theorem unmasked : let _ := KL.Menu.fold B; let cs := AttentionRules.scores B ι; let seen := [tileVar B, keyspan B, Nemotron.Axis.key]
    let tw := Spec.triangle B * AttentionRules.weight B ι
    ∀ z ∈ [AttentionRules.gap B ι - steps.value cs 0, .sums [tileVar B, Nemotron.Axis.key] (Spec.inRow B * atTop cs), .sums seen tw,
      .sums seen (tw * .leaf (cell ι "attention/project/v") (Nemotron.earlier B [keyHead, c]))], (κ).sums z = z := by
  have un {v : Var} {z} (m : v.name ∈ [2, 4, 5, 18, 19]) : (κ).masked v z = z := Masks.masked_none ((lacks (names := [2, 4, 5, 18, 19])).find m)
  have a z := @un B.span z (.head _); have b z := @un (keyspan B) z (by simp); have c z := @un Nemotron.Axis.key z (by simp); have d z := @un Nemotron.Axis.c z (by simp)
  have e z := @un (tileVar B) z (by simp)
  simp [AttentionRules.gap, AttentionRules.top, AttentionRules.weight, a, b, c, d, e, (later_facts (B := B) (K := κ) lacks).1, Spec.triangle, Spec.inRow, Spec.datum, Nemotron.Pieces.value,
    Nemotron.Pieces.pick, KL.Super.stored, KL.Super.AttentionRules.atTop]
include Y in
theorem zoned_heads {n y} (h : NamedOn x n (queryGroups B) ((μ).tokens ++ (queries ++ entries)) y) :
    Zoned ζ x ([qD, hD, cD] ++ Seats.dict B) y ((Spec.Ex.leaf n (tok B AttentionRules.heads)).val x.W) :=
  h.on (spells_with [qD, hD, cD] rfl fun _ => id) (lights_tokens fun _ m => .inl (axes_append ▸ List.mem_append_left _ m))
include Y in
theorem zoned_gap {L C t q k gap} (p : Commons B L C) (h : HasTiles B L x) (s : SitsOn ζ x F t (AttentionRules.words B ι)) (w : 31 ≤ t.table.width)
    (a : NamedOn x (cell ι "attention/project/q") (queryGroups B) ((μ).tokens ++ (queries ++ entries)) q)
    (b : NamedOn x (cell ι "attention/project/k") (keyGroups' B) ((μ).tokens ++ Bounds.keyHead :: entries) k) {z} (g : Zoned ζ x D gap (Spec.Ex.val x.W z)) :
    let _ := KL.Menu.fold B; let ceiling : Tensor.V := 2 ^ 31 + 15 * 2 ^ 17; let top := Tensor.summed.V (C.rows * (t.run 0 31 - ceiling)) [span]
    Zoned ζ x D (ceiling + 1 - 2 ^ 30 + top - C.later * top - Tensor.summed.V (C.tiles * Tensor.summed.V (q * Hybrid.earlier.V k) entries) [span, keySpan] - gap)
      ((AttentionRules.gap B ι - z).val x.W) := by
  intro _ ceiling top
  have r : Zoned ζ x F (t.run 0 31 - ceiling) (((AttentionRules.words B ι).number 0 31 - .num (2 ^ 31 + 15 * 2 ^ 17) : Spec.Ex).val x.W) := .congr (by unfold ceiling; lit) fun _ _ _ _ => by simp
  have : Zoned ζ x D top ((AttentionRules.top B ι).val x.W) := .overAll (z := _ * _) [(B.span, [span])] (((p.rows.2 x h).on.mono (by amid)).mul (r.mono (by amid))) (Dict.valid _) rfl [span]
  have later := ((p.later.2 x h).on (Z := ζ)).mono («E» := D) (by amid)
  have qk := Zoned.overAll (A := entries) (G := [(B.span, [span]), spanD B] ++ D) (z := _ * _) [cD] (((zoned_heads a).mono (by amid)).mul ((zoned_earlier b).mono (by amid))) (Dict.valid _) rfl entries
  have := Zoned.overAll (A := [span, keySpan]) (G := D) (z := _ * _) [(B.span, [span]), spanD B] (((p.tiles.2 x h).on.mono (by amid)).mul qk) (Dict.valid _) rfl [span, keySpan]
  unfold ceiling; refine .congr (by lit) fun _ e _ _ => ?_
  have u e i : (Spec.triangle B).val x.W (Function.update e c i) = (Spec.triangle B).val x.W e := Ex.val_free _ fun v m => Function.update_of_ne (by
    rintro rfl; revert m; unfold Spec.triangle; split <;> free_simp [] <;> rintro (h | h | h) <;> exact absurd (congrArg Var.name h) (by simp [Batch.span])) ..
  simp only [AttentionRules.gap, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_num, Dict.vars, List.map, Ex.sums, List.foldr, Ex.val, Finset.mul_sum, u, mul_assoc, KL.Super.stored]
  norm_num
variable (B i) in
def attentionPart : Kind := let _ := KL.Menu.fold B; let m := middle B i
  ⟨"attention", (attended (i + 1)).rest B :: KL.Super.Hybrid.AttentionRules.tabs B ι m, .all [KL.Super.Hybrid.AttentionRules.others B ι,
    ending B (i + 1) (attended (i + 1)) afterNarrow "o" m (KL.Super.Hybrid.AttentionRules.update B ι)], {}⟩
def attentionKeys : List String := ["project/queries", "project/q", "project/keys", "project/k", "project/v", "scores/table", "scores/weights", "attend/words", "attend/sums",
  "average/table", "average/o", "add/rest", "add/sums", "add/root", "add/factor"].map ("attention/" ++ ·)
set_option maxHeartbeats 800000 in
/-- **Attention.** -/
theorem attends {L C} {K : String → Masks} (k : Commons B L C) (seats : KL.Menu.seats B) (e : K "attention" = κ) (o : ∀ key ∈ attentionKeys, key ∈ st ↔ key ∈ KL.Super.Hybrid.storedKeys)
    (h : ∀ x, H x → PlainWording x ∧ HasTiles B L x) :
    Closes B "attention" (attended (i + 1)) (Hybrid.attention.V C) H layer i (attentionKeys.map (cell ι)) K (attentionPart B i) := fun w old into cd => by
  let _ := KL.Menu.fold B
  simp only [attentionKeys, List.map, String.reduceAppend, List.forall_mem_cons] at o
  simp (config := { decide := true }) only [iff_true, iff_false] at o
  obtain ⟨pb, few⟩ := bits_eq seats
  let H₀ x := H x ∧ Weights layer i w x ∧ Entered B ζ μ old (middle B i) x ∧ Target B into (cell (i + 1) "stream") (cell (i + 1) "stream/x") x
  let tabs := tabsOf K [attentionPart B i]
  have tb (n : ℕ) (lt := by exact of_decide_eq_true rfl) : (κ).tab (attentionPart B i).tabs[n] ∈ tabs := e ▸ List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem lt))
  have fit x (k : H₀ x) {G} (s : G ⊆ qD :: hD :: cD :: bD :: dD :: tileSeats B := by amid) : Fit' κ ζ x G := (fit_attention (h x k.1).1).mono s
  unfold Ends Hybrid.attention.V Hybrid.scoreTable.V
  rw [pb]
  refine (Does.projected (st := st) (H := H₀) (by simp [o]) ⟨tb 1, tb 2⟩ fun x k => ⟨(h x k.1).1, k.2.1, k.2.2.1⟩).bind fun ⟨q, k', v⟩ l0 ⟨⟨i0, bq⟩, T0⟩ =>
    .one (Does.tableOn (cell ι "attention/scores/table") ((D).map (·.2)) (Zone.Marks.sized ζ (A := [(μ).slot, row, Model.pos, fold, boundedOf "key_head" 32, boundedOf "query0" 4, axis "query1" 4])).1.1 (by simp [Unmasked, Model.key, axis])) fun t ⟨N, sz, _⟩ => ?_
  have S1 := Berth.all (K := κ) (Z := ζ) (n := cell ι "attention/scores/table") (A := [card, (μ).slot, row, Model.pos, fold, boundedOf "key_head" 32, boundedOf "query0" 4, axis "query1" 4, Model.key])
    D N.fair sz ((Kinded.switched (m := μ)).mono (by simp)) (Dict.valid _) (.cons _ (.cons _ (.cons _ (List.perm_middle (l₁ := [fold, axis "key_head" 32])).symm))) (by simp [SuperCut.underBy, cell, o]) ⟨by simp [Dict.vars, Batch.card, Batch.slot, Spec.pos], rfl⟩
  refine (Does.falling (p := ⟨t, "", none⟩) (S := S1) (H := fun _ => True) (cell ι "attention/scores/weights") rfl (.of N) (by simp [SuperCut.underBy, cell, o])).bind fun ⟨gap, top, y⟩ _ ⟨l1, l2, e1, T1, T2⟩ =>
    (Does.words ζ (cell ι "attention/attend/words") (Seats.groups B ++ [qD, hD].map (·.2)) ((3 + more B) % 4) (by rcases few with e | e | e <;> rw [e] <;> computes) (by simp)).bind fun u l3 ⟨L3, N3⟩ => ?_
  have S2 := Berth.each (K := κ) (Z := ζ) (n := cell ι "attention/attend/words") [qD, hD] N3.on.fair (N3.sized ▸ wordAxes_perm) (Dict.valid _) (.of_eq rfl) plainly (by simp [SuperCut.underBy, cell, o]) (by simp [Dict.vars])
  have wd : u.grid.table.width = 125 + 3 * more B + (3 + more B) % 4 := by rw [N3.width]; simp [widthOf]; omega
  have fld key f n (a : key ∈ ["top", "ties", "factor", "rest", "room"]) (b : offset [("top", 31), ("ties", 10 + more B), ("factor", 20), ("rest", 22 + (10 + more B)), ("room", 22 + (10 + more B))] key = (f, n)) : Grid.field.V u.grid (u.start ++ key) = u.grid.run f n := by
    rw [N3.fielded.field key a, b, zero_add]
  dsimp only
  rw [fld "top" 0 31 (by decide) rfl, fld "ties" 31 (10 + more B) (by decide) rfl, fld "factor" (41 + more B) 20 (by decide) (by simp [offset]; omega),
    fld "rest" (41 + more B + 20) (32 + more B) (by decide) (by simp [offset]; omega), fld "room" (41 + more B + 20 + (32 + more B)) (32 + more B) (by decide) (by simp [offset]; omega)]
  let cs := AttentionRules.scores B ι; let cw := AttentionRules.words B ι; let seen := [tileVar B, keyspan B, Nemotron.Axis.key]
  let tw := Spec.triangle B * AttentionRules.weight B ι
  let H₁ x := (H₀ x ∧ S2.Has x) ∧ NamedOn x (cell ι "attention/project/q") (queryGroups B) ((μ).tokens ++ (queries ++ entries)) q ∧
    NamedOn x (cell ι "attention/project/k") (keyGroups' B) ((μ).tokens ++ Bounds.keyHead :: entries) k'
  let H₂ x := H₀ x ∧ S1.Has x ∧ S1.Named x (cell ι "attention/scores/weights") y ∧ NamedOn x (cell ι "attention/project/v") (keyGroups' B) ((μ).tokens ++ Bounds.keyHead :: entries) v
  have run {x f n} (s : S2.Has x) (le : f + n ≤ 125 + 3 * more B) : Zoned ζ x F (u.grid.run f n) ((cw.number f n).val x.W) := .run s.2 (by omega)
  have tiles x (a : H₀ x) := (k.tiles.2 x (h x a.1).2).on (Z := ζ); have rows x (a : H₀ x) := (k.rows.2 x (h x a.1).2).on (Z := ζ)
  have both x (a : H₂ x) : Zoned ζ x (E ++ F) (C.tiles * y) (tw.val x.W) := ((tiles x a.1).mono (by amid)).mul (a.2.2.1.on.mono (by amid))
  let zv := Ex.sums seen (tw * .leaf (cell ι "attention/project/v") (Nemotron.earlier B [keyHead, c]))
  refine Does.bind (Tending.own (S := S1) (H := H₁) (AttentionRules.gap B ι - steps.value cs 0) rulings.1 fun x s a => ?_) fun _ l4 T4 =>
    Does.bind (Tending.flipped (S := S2) (H := H₂) (cw.number 31 (10 + more B)) (.sums [tileVar B, Nemotron.Axis.key] (Spec.inRow B * atTop cs) - 1) rulings.2.1 N3.on.hashed fun x s a => ?_) fun _ l5 T5 =>
    Does.bind (Tending.flipped (S := S2) (H := H₂) (cw.number (41 + more B + 20) (32 + more B) + cw.number (41 + more B + 20 + (32 + more B)) (32 + more B) + 1) (.sums seen tw)
      rulings.2.2.1 N3.on.hashed fun x s a => ?_) fun _ l6 T6 =>
    Does.bind (Tending.rule (S := S2) (H := H₂) rfl (cw.number (41 + more B) 20 * (cw.number (41 + more B + 20) (32 + more B) + cw.number (41 + more B + 20 + (32 + more B)) (32 + more B) + 1) +
      cw.number (41 + more B + 20) (32 + more B) - .num (2 ^ 41)) rulings.2.2.2.1 fun x s a => ?_) fun _ l7 T7 =>
    .one (.storedOn (cell ι "attention/attend/sums") (queryGroups B) (bq.2.1 ▸ (Zone.Marks.sized ζ).1.1)) fun y' st' =>
    (averaged (st := st) (tabs := tabs) (r := middle B i) (spare := 0) (H := fun x => (H₀ x ∧ S2.Has x) ∧ NamedOn x (cell ι "attention/attend/sums") (queryGroups B) ((μ).tokens ++ (queries ++ entries)) y')
      (z := cw.number (41 + more B) 20 * KL.Super.stored B ι "attention/attend/sums" AttentionRules.heads) (by computes) cd (by simp [o]) ⟨tb 3, tb 0⟩ ⟨(rulings (st := st)).2.2.2.2.1, (middle_facts (K := κ)).2⟩ middle_facts.1
      fun x a => ⟨⟨(h x a.1.1.1).1, a.1.1.2.1, a.1.1.2.2.1⟩, a.1.1.2.2.2, ?_⟩).mono fun s l8 ⟨⟨i8, b⟩, T8⟩ => ⟨⟨?_, b⟩, ?_⟩
  · rw [unmasked _ (.head _)]; exact (zoned_gap k (h x a.1.1.1).2 a.1.2.2 (by omega) a.2.1 a.2.2 (T1.known s trivial).1.1).1
  · have r := run s (f := 31) (n := 10 + more B) (by omega)
    have := Zoned.overAll (A := [row, fold, Model.key]) (G := F) (z := _ * _) [tD B, kD] (((rows x a.1).mono (by amid)).mul ((T1.known a.2.1 trivial).2.1.mono (by amid))) (Dict.valid _) rfl [row, fold, Model.key]
    rw [Masks.sums_sub, Masks.sums_sub, unmasked _ (.tail _ (.head _)), Masks.sums_number]
    exact ⟨((this.sub (.ofNat (k := 1))).sub r).congr fun _ _ _ _ => by rw [Ex.val_sub, Ex.val_sub]; rfl, .sub_right (FormOn.run.wears r.fair) (this.sub (.ofNat (k := 1))).fair⟩
  · have r := ((run s (f := 41 + more B + 20) (n := 32 + more B) (by omega)).add (run s (f := 41 + more B + 20 + (32 + more B)) (n := 32 + more B) (by omega))).add (.ofNat (k := 1))
    have := Zoned.overAll (A := row :: fold :: keys) (G := F) (z := tw) E (((both x a).mul (.ofNat (k := 1))).congr fun _ _ _ _ => mul_one _) (Dict.valid _) rfl [row, fold, keySpan, Model.key]
    rw [Masks.sums_sub, unmasked _ (.tail _ (.tail _ (.head _))), Masks.sums_add, Masks.sums_add, Masks.sums_number, Masks.sums_number]
    exact ⟨(this.sub r).congr fun _ _ _ _ => by rw [Ex.val_sub]; rfl, .sub_right (FormOn.wears (by form_on) r.fair) this.fair⟩
  · have p := run s (f := 41 + more B + 20) (n := 32 + more B) (by omega); have := run s (f := 41 + more B + 20 + (32 + more B)) (n := 32 + more B) (by omega)
    have := run s (f := 41 + more B) (n := 20) (by omega)
    exact ⟨.congr (by lit) fun _ _ _ _ => by simp, .sub_left (.add_right (FormOn.run.wears p.fair) (by fair)) (by fair)⟩
  · rw [Masks.sums_mul, Masks.sums_number]; exact ((run a.1.2 (f := 41 + more B) (n := 20) (by omega)).mono (by amid)).mul (zoned_heads a.2)
  · subst e1; simp only [List.forall_mem_append, List.forall_mem_cons]
    exact ⟨i0, trivial, ⟨T1.calm, T2.calm⟩, L3.inside S2, T4.calm, T5.calm, T6.calm, T7.calm, trivial, i8⟩
  have mem : Event.table u.grid (cell ι "attention/attend/words") (Seats.groups B ++ [qD, hD].map (·.2)) ∈ l3 := by obtain ⟨_, rfl, -⟩ := L3; exact .head _
  have bs : Atom.sized.V q = (μ).tokens ++ (queries ++ entries) := bq.2.1
  rw [bs] at st'; subst e1; rw [← List.append_nil l8, List.append_assoc l1]
  refine Tells.recast (T0.append (fun _ => id) (fun _ => id) (S1.table (w := 64) ⟨N.width, by decide⟩ (fun x a => fit x a.1) (T1.ahead (fun x a => ⟨a.2.2, trivial⟩)
    (T2.ahead (fun x a => ⟨a.1.2.2, trivial⟩) (L3.first N3 S2 (by simp [widthOf]) (fun x a => fit x a.1.1.1.1)
    (.know (fun x => H₁ x ∧ H₂ x) (fun x a => ⟨⟨⟨a.1.1.1.1.1, a.2.2⟩, a.1.1.1.1.2.1, a.1.1.1.1.2.2.1⟩, a.1.1.1.1.1, a.1.1.1.2.2, a.1.2, a.1.1.1.1.2.2.2⟩)
    (T4.ahead (fun x a => ⟨a.2.2.2.1, a.2.1⟩) (T5.ahead (fun x a => ⟨a.1.2.1.1.2, a.1.2.2⟩) (T6.ahead (fun x a => ⟨a.1.1.2.1.1.2, a.1.1.2.2⟩) (T7.ahead (fun x a => ⟨a.1.1.1.2.1.1.2, a.1.1.1.2.2⟩)
    (.keptK (K := κ) (Z := ζ) (Dict.valid ([qD, hD, cD] ++ Seats.dict B)) zv (spells_with [qD, hD, cD] rfl fun _ => id) st'
      (covers_tok st'.1.1.2.1 (by rw [bare_append, Inner.tokens (Z := ζ)]; exact .of_eq rfl)) (spans_kind [qD, hD, cD] (.of_eq rfl) .rfl)
      ⟨by simp [SuperCut.underBy, cell, o], .tok lacks [qD, hD, cD] fun _ => .rfl, (rulings (st := st)).2.2.2.2.2⟩ (fun x a => ⟨fit x a.1.1.1.1.2.2.1, ?_⟩)
    (T8.append (fun x a => ⟨a.1.1.1.1.1.2.1.1, a.2⟩) (fun _ => id) (.nil fun _ => And.right))))))))))) fun e =>
    S1.pins (tb 4) ⟨rfl, N.width.symm⟩ _ (by same_rules [attentionPart, KL.Super.Hybrid.AttentionRules.tabs, prescribed, Nemotron.laid, List.getElem_cons_succ, List.getElem_cons_zero, if_true, List.cons_append])
      (List.forall_mem_append.2 ⟨T1.free, T4.free⟩) (fun x a => fit x a.1) fun x a g s y η e' p j z =>
      at_both (T1.pin e (by within) (List.nil_subset _) s trivial y p j z).2 (T4.pin e (by within) (List.nil_subset _) s
        ⟨⟨a.1, fit x a.1, Spread.on (g (.table ..) (by simp only [List.mem_cons, List.mem_append, mem, true_or, or_true])) S2.fair S2.spells S2.spans.1⟩, a.2.1, a.2.2.1⟩ y p j z).2)) (.of_eq rfl) fun x _ => ?_
  · have a := a.1.1.1.1.2.2; rw [unmasked _ (.tail _ (.tail _ (.tail _ (.head _))))]
    exact (Zoned.overAll (A := row :: fold :: keys) (z := _ * _) E (((both x a).mono (by amid)).mul ((zoned_earlier a.2.2.2).mono (by amid))) (Dict.valid _) rfl [row, fold, keySpan, Model.key]).1
  have wf : widthOf [("top", 31), ("ties", 10 + more B), ("factor", 20), ("rest", 22 + (10 + more B)), ("room", 22 + (10 + more B))] = 125 + 3 * more B := by simp [widthOf]; omega
  simp only [known, attentionPart, KL.Super.Hybrid.Part.rules, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, e, masked_all, List.map,
    KL.Super.Hybrid.AttentionRules.tabs, KL.Super.Hybrid.AttentionRules.others, masked_append, KL.Super.Hybrid.Site.rules, ending, known_zero, wf, prescribed, dimmed_laid (zs := _ :: _),
    dimmed_laid (zs := []), dimmed_laid (w := 64), masked_iff (R := { zero := _ }), projections, averageTab, List.forall_mem_append, Nemotron.divide, List.cons_append, List.nil_append]
  exact ⟨fun ⟨⟨a, b, c, d, e⟩, f, g, h, j, k, l, m, n, o, p, q, r, s⟩ => ⟨⟨r, a, b, p, ⟨f, known_zero.2 nofun⟩, k, g⟩, ⟨j, c, d, e, l, o, q, h, m, n⟩, s⟩,
    fun ⟨⟨r, a, b, p, ⟨f, _⟩, k, g⟩, ⟨j, c, d, e, l, o, q, h, m, n⟩, s⟩ => ⟨⟨a, b, c, d, e⟩, f, g, h, j, k, l, m, n, o, p, q, r, s⟩⟩
end Readable.Direct.Super
