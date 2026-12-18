-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The walk along a text (KL.Bf16.Mix.Scan.walkRules, windows). -/
import Mixed.Lags
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec Finset Function Readable.Model Model Readable.Bfloat Bfloat Readable.Mixed Mixed
open Bf16.Mix (Scan Spliced)
open Nemotron (Axis.keyspan Axis.key)
variable [Setting] {x : Both} {D : Dict} {t : Grid.V} {fields : List (String × ℕ)} {key : String} {first n up down : ℕ} {A : Axes} {v : Var} {y : Atom.V}
theorem Fields.at (F : Fields t fields true) (key first n) (h : offset fields key = (first, n) := by rfl) : Grid.field.V t key = t.run first n := by
  rw [F.field, h]
theorem Onto.field {T} (h : Onto x D t T up down) (F : Fields t fields true) (key a n) (u : a + down = (offset fields key).1 + up := by rfl)
    (w : n = (offset fields key).2 ∧ (offset fields key).1 + n ≤ (fields.map (·.2)).sum := by decide +kernel) :
    Forms x D T (Grid.field.V t key) (.number a n) := F.field key ▸ w.1 ▸ h.run u (F.width ▸ w.1 ▸ w.2)
theorem Forms.on {T a f} (h : Forms x D T a f) : Is x D a ((f.on T).val x.W) := h.congr fun _ _ _ => (Bf16.Mix.ex_val ..).symm
theorem Shows.is {k} (h : Shows y A fun η => if decide (index A η = k) then 1 else 0) (m : (v, A) ∈ D) : Is x D y ((Scan.is v k).val x.W) :=
  .shows h fun η e q => by simp [Scan.is, q.get m]
theorem Shows.byEdge {l : List ℤ} (f : ℕ → ℤ) (h : Shows y [edge] fun η => l.getD (index [edge] η) 0) (s : ∀ k < 3, l.getD k 0 = f k)
    (m : (Scan.edge, [edge]) ∈ D) : Is x D y ((Scan.byEdge f).val x.W) := .shows h fun η e q => by
  have : e Scan.edge < 3 := Nat.lt_succ_of_le (q.ok _)
  rw [← q.get m, s _ this]; simp [Scan.byEdge, Scan.is, Ex.val_upTo, this]
variable [M : Mixed] [S : Short] [T : Spanned] [K : Scans]
theorem Shows.known {φ f} (h : Shows y A φ) (k : ℕ) (p : (scan.data batch)[k]? = some (⟨.data, 0, key⟩, [v.top], f)) (m : (v, A) ∈ D)
    (s : ∀ η, index A η < Readable.volume A → φ η = f [index A η]) (d : Based (scan.data batch) x.W) : Is x D y ((Scan.known key [[v]]).val x.W) :=
  .shows h fun η e q => by rw [d.known k p q.ok, s η (index_lt q.range h.proper.volume_pos)]; simp [q.get m]
def stateFields (N : ℕ) : List (String × ℕ) := [("low", 28), ("depth_r", 16), ("depth_piece", 15), ("depth", 7)] ++ Mixed.curveFields Scan.asking "query" ++
  [("u", 20), ("jump", 4)] ++ (List.range 3).map fun x => (toString "age" ++ toString x, N)
omit [Setting] in
theorem ageBits_eq : positions.size = Scan.ageBits batch ∧ Scan.ageBits batch ≤ 14 :=
  ⟨by simp [positions, position_eq, Scan.ageBits, span, axis, Model.pos, Outline.spans, mul_comm],
    Nat.size_le.2 (by have := T.broad.2.2.2.2; simp only at this ⊢; omega)⟩
abbrev edgeDict : Dict := (Scan.edge, [edge]) :: headDict
abbrev markDict : Dict := (Scan.mark batch, mark) :: edgeDict
def Walked (i : ℕ) (R : Both → Prop) (x : Both) : Prop := let T := scan.state batch i; let r := scan.walkRules batch i
  x.Zero ((Bf16.hot 200 7).on T) ∧ x.Zero ((Bf16.hot 185 15).on T) ∧ x.Zero ((Bf16.hot 257 4).on T) ∧ (∀ z ∈ Scan.ask.rules, x.Zero (z.on T)) ∧
  x.Zero ((Scan.stateRules.getD 6 []).on T) ∧ x.Zero (r.getD 0 0) ∧ (∀ z ∈ r.drop 5, x.Zero z) ∧ x.Zero (r.getD 1 0) ∧ x.Zero (r.getD 2 0) ∧ x.Zero (r.getD 3 0) ∧ R x
variable [Booked] {β : Type} {H R : Known} {C : β → Prop} {names : List Nm} {post : β → Known}
theorem Yields.madeR {α γ} {m : V γ} {P} {k : γ → RV α} {j : α → XV β} (h : Makes m P) (g : ∀ y, P y → Yields H (StateT.lift (k y) >>= j) C names R post) :
    Yields H (StateT.lift (StateT.lift m >>= k) >>= j) C names R post := lifted (made h g)
theorem Yields.walk {i decay d marks} {j : _ → XV β} (F : Fields d (stateFields positions.size) true) (G : Fields marks [("high", 1), ("low", 1)] true)
    (s : ∀ x, H x → Based (scan.data batch) x.W ∧ Onto x headDict d (scan.state batch i) 141 0 ∧ Sits x markDict marks (scan.marks batch i) ∧
      Is x headDict decay ((Scan.decay.on (scan.state batch i)).val x.W))
    (g : ∀ y : Tensor.V × Tensor.V, (∀ x, H x → Forms x headDict (scan.state batch i) y.1 Scan.deep ∧
      Equals x (keyDict ++ headDict) y.2 ((scan.windows batch i).val x.W)) → Yields H (j y) C names R post) :
    Yields H (StateT.lift (walk.V decay d marks) >>= j) C names (Walked i R) post := by
  obtain ⟨N, small⟩ := ageBits_eq; unfold walk.V; rw [N] at F ⊢
  have w : d.table.width = 120 + 3 * Scan.ageBits batch := by rw [F.width]; simp [stateFields, Mixed.curveFields, Scan.asking, List.range_succ]; omega
  have V : headDict.Valid := Dict.valid _
  have onto x (h : H x) := (s x h).2.1
  have field x (h : H x) key a n (u : offset (stateFields (Scan.ageBits batch)) key = (a, n)) (le : a + n ≤ 120 + 3 * Scan.ageBits batch) :
      Forms x headDict (scan.state batch i) (Grid.field.V d key) (.number (141 + a) n) := F.at _ _ _ u ▸ (onto x h).run (by omega) (w ▸ le)
  refine .lifted (.statesOf V (F.at _ 59 7) F.good (by omega) rfl onto fun octave _ ho => ?_)
  refine .lifted (.statesOf V (F.at _ 44 15) F.good (by omega) rfl onto fun piece _ hp => ?_)
  refine .lifted (.statesOf V (F.at _ 116 4) F.good (by omega) rfl onto fun jump _ hj => ?_)
  extract_lets depth digits before kept high low n fine drops
  have deep x h : Forms x headDict _ depth Scan.deep := Forms.spelled (c := Scan.ask) (hp x h) (ho x h).state (field x h _ 28 16 rfl (by omega))
  refine .lifted (.curve V Scan.ask (f := 66) F (F.at _ 28 16) ⟨decide_eq_true ⟨rfl, by rw [w]; exact le_add_right (by decide), by decide, rfl⟩, by rw [w]; exact le_add_right (by decide)⟩
    ⟨rfl, rfl⟩ (fun x h => ⟨onto x h, hp x h⟩) fun q hq => ?_)
  refine .lifted (.rule V _ (fun x h => ((field x h _ 96 20 rfl (by omega)).sub ((hq x h).mul ((ho x h).pick fun j => 2 ^ (7 - j)))).congr
    fun _ _ _ => by simp [Bf16.Mix.never_val, Never.val, Scan.stateRules]; ring) ?_)
  have few : M.spans ≤ 256 := by have := T.broad.2.2.2.2; simp only at this; omega
  refine .madeR (makes_numbers Names.bare (by simp [span, axis, Outline.spans]) (by simp; intros; omega)) fun spans h₁ =>
    .madeR (makes_counting Names.bare (by decide)) fun places h₂ => .madeR (makes_numbers Names.bare (by simp [digits]) ?_) fun onEdge h₃ =>
    .madeR (makes_counting Names.bare (by rw [K.marks]; omega)) fun counted h₄ => ?_
  · refine List.forall_mem_map.2 fun k m => (abs_of_pos (by positivity)).trans_le ?_
    rw [show (4 : ℤ) = 2 ^ 2 from rfl, ← pow_mul]; exact pow_le_pow_right₀ one_le_two (by have := List.mem_range.1 m; nlinarith)
  extract_lets ages
  refine .madeR makes_last fun last h₅ => ?_
  extract_lets previous jp
  have U : markDict.Valid := Dict.valid _
  have plane x (h : H x) : Is x markDict high (((scan.marks batch i).plane 0).val x.W) ∧ Is x markDict low (((scan.marks batch i).plane 1).val x.W) := by
    unfold high low; rw [G.at "high" 0 1, G.at "low" 1 1]
    constructor <;> exact (Is.run (s x h).2.2.1 (G.width ▸ by decide)).congr fun _ _ _ => by simp [spell, Cell.bits, Cell.plane]
  have held x (h : H x) l : Forms x headDict _ (kept l) (.pick 257 4 fun j => (l.drop j).sum) := (hj x h).pick _ fun _ => rfl
  let E : Dict := [(Scan.edge, [edge]), (Scan.mark batch, mark)]
  have aged x (h : H x) : Is x headDict ages ((scan.ages batch i).val x.W) := by
    have d := (s x h).1
    have a := h₁.known (D := headDict) (v := batch.span) 12 rfl (by simp) (fun η lt => by
      simp [span, axis, Outline.spans] at lt ⊢; simp [← List.map_eq_flatMap, lt]) d
    have b := h₃.byEdge (x := x) (D := E ++ headDict) (fun k => 4 ^ (Scan.ageBits batch * k)) (fun k lt => by simp [digits, lt, mul_comm]) (.head _)
    have c := h₄.known (D := E ++ headDict) (v := Scan.mark batch) 11 rfl (by simp [E]) (fun _ _ => by simp) d
    refine (((a.add (h₂.known (v := Spec.pos) 13 rfl (by simp) (fun _ _ => by simp) d)).mul (held x h digits)).sub (.sums E ((b.mul c).mul
      (((Is.ofNat.mul (plane x h).1).add (plane x h).2).mono (by unfold E; amid))) (Dict.valid _) (by simp [E, Dict.axes]))).congr fun _ _ _ => ?_
    rw [Scan.ages, Ex.val_sub, Spec.val_sums, Ex.val_mul, Bf16.Mix.ex_val]
    refine congrArg₂ _ (congrArg₂ _ rfl ?_) rfl
    simp [digits, Scan.digits, Scan.old, Bf16.among, Bf16.total, Spec.Lin.pick, Spec.Lin.val_weighed, List.range_succ, sum_range_succ, mul_comm]; ring
  have prev x (h : H x) {a z} (u : Is x headDict a (Spec.Ex.val x.W z)) : Is x headDict (previous a) ((Scan.previous batch z).val x.W) :=
    have V : Dict.Valid (keyDict ++ headDict) := Dict.valid _
    (Is.sums keyDict (((h₅ x (s x h).1).mono (E := keyDict ++ headDict) (by amid)).mul (Is.atKey (E := [_, _]) u V)) V .rfl).congr
      fun _ _ _ => by rw [Scan.previous, Spec.val_sums]; rfl
  have age x (h : H x) : List.Forall₂ (Is x headDict) before
      ((List.range 3).map fun k e => (Scan.before (Scan.ageBits batch) k).val ((scan.state batch i).bits x.W e)) := by
    have u (k : ℕ) (a) (o : offset (stateFields (Scan.ageBits batch)) (toString "age" ++ toString k) = (a, Scan.ageBits batch)) (e : a = 120 + Scan.ageBits batch * k)
        (lt : k < 3) : Forms x headDict (scan.state batch i) (Grid.field.V d (toString "age" ++ toString k)) (Scan.before (Scan.ageBits batch) k) := by
      have := field x h _ _ _ o (by nlinarith); rwa [e, ← add_assoc] at this
    exact .cons (u 0 120 rfl rfl (by decide)) (.cons (u 1 (28 + (16 + (15 + (7 + (30 + (20 + (4 + (_ + 0)))))))) rfl (by omega) (by decide))
      (.cons (u 2 (28 + (16 + (15 + (7 + (30 + (20 + (4 + (_ + (_ + 0))))))))) rfl (by omega) (by decide)) .nil))
  have size : n = max M.spans 32 := K.marks
  refine .lifted (.rule U.tail _ (fun x h => (((Is.sum _ ((plane x h).1.add ((Is.ofNat.mul .natCast).mul (plane x h).2)) U).sub .ofNat).sub (Is.ofNat.mul .natCast)).congr
    fun _ _ _ => by simp [Scan.walkRules, size]; ring) ?_)
  suffices ∀ u, Yields H (StateT.lift (jp u) >>= j) C names (fun x => x.Zero _ ∧ x.Zero _ ∧ x.Zero _ ∧ R x) post by
    split <;> rename_i c
    · refine .madeR (makes_marking Names.bare) fun far h₆ => .mono (.lifted (.rule V (.sums [Scan.edge, Scan.mark batch]
        (Scan.known "scan/beyond" [[Scan.mark batch]] * (scan.marks batch i).plane 1)) (fun x h => ?_) (this ()))) .rfl fun _ _ => and_congr_left' ?_
      · exact (Is.sums E ((h₆.known (v := Scan.mark batch) 14 rfl (by simp [E]) (fun _ _ => by simp [Scan.truth]) (s x h).1).mul
          ((plane x h).2.mono (by unfold E; amid))) (Dict.valid _) (by simp [E, Dict.axes])).congr fun _ _ _ => by rw [Spec.val_sums]; rfl
      · simp [Scan.walkRules, show 32 < M.spans by omega]
    · exact (this ()).mono .rfl fun _ _ => (and_iff_right (by simp [Scan.walkRules, show ¬32 < M.spans by omega])).symm
  intro _
  refine .lifted (.rule V _ (fun x h => ?_) (.lifted (.rule V _ (fun x h => ?_) ?_)))
  · have up := List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 ((age x h).imp (S := fun a f => Is x headDict (a + 1) fun e => f e + (1 : ℕ))
      fun _ _ u => u.add .ofNat))
    refine ((aged x h).sub (.added fun k _ => ((hj x h).among _).mul (.weighed up))).congr fun _ _ _ => ?_
    simp [Scan.walkRules, Scan.moved, Scan.digits, digits, Bf16.Mix.never_val, Never.val, Bf16.total, List.range_succ, mul_comm]
  · exact ((Is.weighed (age x h)).sub (prev x h (aged x h))).congr fun _ _ _ => by
      simp [Scan.walkRules, Scan.digits, digits, Bf16.total, List.range_succ, mul_comm]
  have fined x (h : H x) : Forms x headDict (scan.state batch i) fine Scan.fine := (((deep x h).mul (Is.two (k := 28))).add (field x h _ 0 28 rfl (by omega))).congr
    fun _ _ _ => by simp [Scan.fine, mul_comm]
  refine .madeR (makes_marking Names.bare) fun a ha => .madeR (makes_marking Names.bare) fun b hb => .lifted (.rule V _ (fun x h => ?_) ?_)
  · have o : Is x headDict _ _ := (ha.is (v := batch.span) (by simp)).mul (hb.is (v := Spec.pos) (by simp))
    exact ((((((fined x h).add ((hj x h).state.mul (Is.two (k := 51)))).sub (prev x h (fined x h).on)).sub ((Is.ofNat.sub o).mul (s x h).2.2.2)).sub
      (o.mul (Is.ofNat.mul (Is.two (k := 48)))))).congr fun _ _ _ => by simp [Scan.walkRules, Scan.opening, K.flat]; ring
  let E := (Scan.mark batch, mark) :: (Scan.edge, [edge]) :: (keyDict ++ headDict); have W : Dict.Valid E := Dict.valid _
  refine .madeR (makes_pairs 8 (D := E) (u := Axis.keyspan batch) (v := Scan.mark batch) rfl (by simp [E])) fun p₁ k₁ =>
    .madeR (makes_pairs 9 (D := E) (u := Axis.keyspan batch) (v := Scan.mark batch) rfl (by simp [E])) fun p₂ k₂ =>
    .madeR (makes_pairs 10 (D := E) (u := Axis.key) (v := Scan.mark batch) rfl (by simp [E])) fun p₃ k₃ =>
    .madeR (makes_pairs 5 (D := keyDict ++ headDict) (u := Axis.keyspan batch) (v := batch.span) rfl (by simp)) fun p₄ k₄ =>
    .madeR (makes_pairs 4 (D := keyDict ++ headDict) (u := Axis.keyspan batch) (v := batch.span) rfl (by simp)) fun p₅ k₅ =>
    .madeR (makes_pairs 6 (D := keyDict ++ headDict) (u := Axis.key) (v := Spec.pos) rfl (by simp)) fun p₆ k₆ =>
    .madeR (makes_pairs 7 (D := keyDict ++ headDict) (u := Axis.key) (v := Spec.pos) rfl (by simp)) fun p₇ k₇ =>
    .madeR (makes_numbers Names.bare (by simp [drops]) (by decide)) fun p₈ k₈ => .lifted_pure (g _ fun x h => ⟨deep x h, ?_⟩)
  have d := (s x h).1; have hi := (plane x h).1.mono (E := E) (by unfold E; amid); have lo := (plane x h).2.mono (E := E) (by unfold E; amid)
  refine (((k₄ x d).mul (k₇ x d)).equals.add (((((held x h drops).mono (by amid)).mul ((k₅ x d).add ((k₄ x d).mul (k₆ x d)))).sub
    (.sum _ ((k₈.byEdge Scan.drop (by decide) (.head _)).mul ((Is.sum _ (hi.mul (k₁ x d)) W).add ((Is.sum _ (hi.mul (k₂ x d)) W).mul
      (.sum _ (lo.mul (k₃ x d)) W)))) W.tail)).equals.mul .two)).congr fun _ e _ => ?_
  have : (Spec.Lin.pick 257 4 fun j => (drops.drop j).sum).val ((scan.state batch i).bits x.W e) =
      (Bf16.total ((List.range 3).map fun k => Scan.drop k * Scan.old k)).val ((scan.state batch i).bits x.W e) := by
    simp [drops, Scan.drop, Scan.old, Bf16.among, Bf16.total, Spec.Lin.pick, Spec.Lin.val_weighed, List.range_succ, sum_range_succ]; ring
  rw [this]; simp [Scan.windows, Scan.ahead]
end Readable.Direct.Dy
