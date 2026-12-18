-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Attention over long requests (KL.Far.earlyRules, lateRules). -/
import Chain.Turned
import Chain.Sums
import Dyadic.Block
import Dyadic.Attention
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Far Model Bfloat Readable.Model Readable.Bfloat Readable.Chain Chain Function
open Bf16 (Frame exactly warmth portion weights picks)
open Nemotron (tok each)
twinD Readable.Chain.attention
attribute [local irreducible] Tensor.add.V Tensor.mul.V Tensor.summed.V Tensor.V.val
variable [M : Readable.Far] (i : ℕ) (z : Spec.Dy)
local notation "K" => Readable.Far.setting
local notation "Z" => Bfloat.frame
def farNames : List Nm := ["q", "k", "v", "o"].map (⟨.cell, i, ·⟩) ++ ["q_sums/distance", "k_sums/distance"].map (⟨.long,
    i, ·⟩) ++
  (farSites i 0).flatMap (siteNames ·.2.1) ++ wordNames (queryWords K Z slotted i) ++ heldNames i
variable [Setting] [Booked] [S : Lengthy]
def Attended (x : Both) : Prop := ((∀ q ∈ (heldRules K Z slotted i).bits, x.Bits q) ∧ ∀ R ∈ farParts i z, R.Hold x.W) ∧
  (x.honest → Firms (farSites i z) x.W)
variable {i z} {C : Common.V} {n : Normed.V} {number : ℕ}
instance : Name heat "heat" := ⟨rfl, rfl, rfl⟩
instance : Name heatPiece "heat_piece" := ⟨rfl, rfl, rfl⟩
instance : Stands warmth [heat] 82 := ⟨rfl, rfl⟩
instance : Stands portion [heatPiece] 92 := ⟨rfl, rfl⟩
omit [Setting] [Booked] in
theorem turning_short {W e} (s : ∀ e, Ok e → (Bf16.long i "turn_q/short" (each [Frame.turn Z, Bf16.pair, Bf16.trig,
    Bf16.half]) 117).val W e =
    (weights i "turn_q" (each [Frame.turn Z, Bf16.pair, Bf16.trig, Bf16.half])).val W e) (o : Ok e) :
    (turning slotted i "turn_q" 133).val W e = (turning slotted i "turn_q/short" 117).val W e := by
  have t : Frame.turns Z = 32 * M.spans := Chain.Seated.ok.2.2.1
  have : e batch.span ≤ M.spans - 1 := o _; have : e Spec.pos ≤ 31 := o _; have := S.spans
  have k a (p : a ≤ 1) b (q : b ≤ 1) := s _ (((o.update (v := Frame.turn Z) (i := 32 * e batch.span + e Spec.pos)
      (by simp; omega)).update
    (v := Bf16.trig) p).update (v := Bf16.half) q)
  simp [Bf16.long, weights, Spec.Dy.val_leaf] at k
  simp [turning, Spec.Dy.val, Finset.sum_range_succ, add_div, mul_div_right_comm, Batch.span, Spec.pos] at k ⊢; simp [k]
theorem paired {y r a} (h : OnSources false (values Z slotted i) y) (laid : Chain.Region.V.Laid r)
    (k : a.axes.Perm (card :: [] ++ tokens.tail ++ Bfloat.source :: coordinates) ∧ ∀ θ, Has a θ ((y.value : Tensor.V).val θ)) :
        r.Paired a := by
  refine ⟨laid.1, laid.2.2.1, ⟨(k.2 0).1, k.1.subset⟩, fun θ t η u => ⟨laid.2.2.2 θ t η u, ?_⟩⟩
  have v := h.laid.value.2.2.2 θ η u (whole_of_bits fun _ _ => t _ _ rfl)
  have b : Spec.Bits (y.bits θ η) 44 := fun j _ => (show Bit (y.table.at θ η (y.first + j)) from t _ _ rfl).imp
      (by simp [Site.V.bits, ·]) (by simp [Site.V.bits, ·])
  rw [h.same.1] at v; generalize y.bits θ η = c at b v
  obtain ⟨n, e⟩ := Bf16.valueEntry.part_grid (by decide +kernel) ⟨0, (zero_div _).symm⟩ c "value"
  replace e : Bf16.valueEntry.value c = n / 2 ^ 133 := e
  refine ⟨n, ?_, Dya.rat_inj (by rw [map_mul, (k.2 θ).2 η u, show Dya.rat _ = _ from v.trans e]; simp [map_ofNat])⟩
  have p (f : Spec.Lin) (w : ∀ q ∈ f.ks, q.1 < 44 := by decide +kernel) := f.abs_val b w
  have := abs_mul_le (abs_mul_le (p Bf16.Store.reading.E1) (p Bf16.Store.reading.E2)) (p Bf16.Store.reading.size)
  replace this := this.trans (show _ ≤ 2 * 2 ^ 266 by decide +kernel)
  rw [show _ * _ * _ = 2 * n from Int.cast_injective (α := ℚ) ?_, abs_mul] at this; · simpa using this
  change (↑(_ : ℤ) / 2 ^ 134 * ↑(_ : ℤ) * (↑(_ : ℤ) * ↑(1 + 0 : ℤ)) : ℚ) = _ at e; push_cast at e ⊢; field_simp at e; exact e
theorem Yields.dropped {α β H C names R post} {m : XV α} {j : PUnit → XV β} (h : Yields H (m >>= fun _ => j ⟨⟩) C names R post) :
    Yields H (discard m >>= j) C names R post := h
theorem Yields.summing {β H C names R post} {j : Tensor.V → XV β} (k) (h : ∀ a, (∀ x : Both,
      (∀ e, Ok e → wholeAt (x.θ number) k (entryAt k e) = (sumEx i k).ex.val x.W e) → (sumEx i k).point = unitOf k → Equals x
      (if k = 2 then channelDict (Frame.head Z) Bfloat.heads else onHeads :: tokDict) a ((sumEx i k).val x.W)) →
          Yields H (j a) C names R post) :
    Yields H ((StateT.lift (StateT.lift (implicitSum.V k number)) >>= fun a => Pure.pure ↑a) >>= j) C names R post :=
  .assoc (.made (makes_sum k) fun _ => h _)
theorem Yields.attend (point : z.point = 133) (b : Weighed i) :
    Yields (fun x => (Based (Far.longData K Z slotted) x.W ∧ Shorts i x.W ∧ Spelt i (wholeAt (x.θ number)) x.W) ∧ C.Is x ∧
        n.Is i "norm1" "gain1" z x)
      (Chain.attention.V s!"layer{i}" C n number) (fun y => y.2.2.1.number = number ∧ y.2.2.1.Laid ∧ y.2.2.1.Paired y.2.1)
      (farNames i) (Attended i z) fun y x =>
      Equals x (channelDict (Frame.head Z) Bfloat.heads) y.1 ((mixes Z slotted i).value.val x.W) ∧
      Titled x ((values Z slotted i).name "value") sourceGroups 133 y.2.1 ∧ y.2.2.1.Is i x := by
  have bound : Frame.bound Z := Chain.Seated.ok.2.2.2.2.2.2.2.2.2.2.2
  have b' (q) (m : q ∈ wordGroups.drop 4) := b.at q (List.mem_append_left _ (List.mem_append_right _ (List.mem_of_mem_drop m)))
  simp only [wordGroups, bound, Bool.not_true, Bool.false_eq_true, if_false, List.cons_append, List.drop, List.nil_append,
      List.forall_mem_cons] at b'
  have sp {v A} : Spells (channelDict v A) (tok batch [] ++ Bf16.channel v) (tokGroups ++ [A, coordinates]) :=
    spells_tok (by amid) (spells_channel (.head _) (by simp) (by simp) .nil)
  have V := Dict.valid (onHeads :: tokDict)
  have sw : Spells (onHeads :: tokDict) (queryWords K Z slotted i).ixs (tokGroups ++ [Bfloat.heads]) := by
    unfold queryWords; split <;> exact spells_on
  have short (x : Both) (h : Shorts i x.W) := exactly_iff.1 h
  simp only [Far.common, List.take, List.forall_mem_cons, Both.Nil, Spec.Dy.val_sub, sub_eq_zero] at short
  unfold Chain.attention.V
  let c k : List Nm := [⟨.cell, i, k⟩]; let r (s : Bf16.Site) := s.roles.map s.name
  let L (s : Bf16.Site) (x : Both) := ∀ t ∈ [s], t.laid.Hold x.W
  let U k u v s T (x : Both) := x.Nil (Bf16.plainSums batch i u v - Bf16.times Z i (Bf16.first Z batch i z) k (Bf16.channel v))
      ∧ Summed false s T x
  let m := means K Z slotted i
  refine .mono (names := c "q" ++ (c "k" ++ (c "v" ++ (r (values Z slotted i) ++ (⟨.long, i, "q_sums/distance"⟩ :: r (queries Z
      slotted i) ++
      (⟨.long, i, "k_sums/distance"⟩ :: r (Far.keys Z slotted i) ++ (wordNames (queryWords K Z slotted i) ++ (c "o" ++
          (heldNames i ++
      ([] ++ (r (mixes Z slotted i) ++ [])))))))))))
    (R := fun x => L (queries Z slotted i) x ∧ L (Far.keys Z slotted i) x ∧ L (values Z slotted i) x ∧
      Summed false (values Z slotted i) (Bf16.times Z i (Bf16.first Z batch i z) "v" (Bf16.channel (Frame.source Z))) x ∧
      U "q" "q_sums/distance" (Frame.head Z) (queries Z slotted i) (querySum Z slotted i) x ∧
      U "k" "k_sums/distance" (Frame.source Z) (Far.keys Z slotted i) (keySum Z slotted i) x ∧
          (queryWords K Z slotted i).rules.Hold x.W ∧
      L (mixes Z slotted i) x ∧ Reaches i x ∧ x.Nil (m.getD 0 0) ∧ x.Nil (m.getD 1 0) ∧ x.Nil (m.getD 2 0) ∧ (∀ a ∈ m.drop 3,
          x.Nil a) ∧
      Summed true (mixes Z slotted i) (mixed i) x ∧ True) ?_ ?_ ?_
  · refine .bind (.siteTable [queries Z slotted i] ⟨⟨.cell, i, "q"⟩, _⟩ (Dict.valid (channelDict (Frame.head Z) Bfloat.heads)) sp
      (covers_of (.of_eq (by simp; rfl))) Names.bare nofun (one_site i (by listed))) (fun _ _ => trivial) ?_
    rintro _ (_ | ⟨q, ⟨⟩⟩)
    refine .bind (.siteTable [Far.keys Z slotted i] ⟨⟨.cell, i, "k"⟩, _⟩ (Dict.valid (channelDict (Frame.source Z)
        [Bfloat.source])) sp
      (covers_of (.of_eq (by simp; rfl))) Names.bare nofun (one_site i (by listed))) (fun _ _ => trivial) ?_
    rintro _ (_ | ⟨k, ⟨⟩⟩)
    refine .bind (.siteTable [values Z slotted i] ⟨⟨.cell, i, "v"⟩, _⟩ (Dict.valid (channelDict (Frame.source Z)
        [Bfloat.source])) sp
      (covers_of (.of_eq (by simp; rfl))) Names.bare nofun (one_site i (by listed))) (fun _ _ => trivial) ?_
    rintro _ (_ | ⟨v, ⟨⟩⟩)
    refine .reading (b.at ("v", _)) fun u _ _ => .bind (.nearest' v rfl _ (le_of_eq ?_) fun x h => ⟨h.1.2 _ (.head _),
        h.1.1.1.1.2.2.tensor.times h.2 (Dict.valid _)⟩) (fun _ => id) fun values val => .reading b'.1 fun heat _ _ => .dropped <|
      .bind (.turnedBy (heating slotted i) (querySum Z slotted i) q rfl ⟨point, le_of_eq rfl⟩ (Dict.valid _) (b.at ("turn_q",
          _)) (b.at ("q", _))
        "q_sums/distance" fun x h => ?_) (fun _ => id) fun _ _ => .dropped <|
      .bind (.turnedBy 1 (keySum Z slotted i) k rfl ⟨point, le_of_eq rfl⟩ (Dict.valid _) (b.at ("turn_k", _)) (b.at ("k",
          _)) "k_sums/distance" fun x h =>
        ⟨h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.2 _ (.head _), Equals.ofNat.congr fun _ _ _ => by simp, fun _ _ => by simp [keySum]⟩)
            (fun _ => id) fun _ _ =>
      .bind (.words (queryWords K Z slotted i) ?_ ?_ ?_ sw (covers_of (.of_eq (by simp; rfl))) Names.bare)
        (fun x h => h.1.1.1.1.1.1.1.1.1.1.mono ?_) ?_
    · show z.point + 0 + 133 + 148 + 133 = _; rw [point]; rfl
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, s, -⟩, c⟩, q⟩, -⟩, -⟩, -⟩, -⟩, h⟩ := h; obtain ⟨s, t, -⟩ := short x s
      refine ⟨c, q _ (.head _), .sums [(warmth, [Bfloat.heat]), (portion, [heatPiece])] (((c.1.warming.equals.mono
          (List.cons_subset_cons _ (List.subset_cons_self ..))).mul
        (h.equals (.one (.head _) (.one (.tail _ (.head _)) .nil)))).congr fun _ e m => by
          rw [Spec.Dy.val_mul, Spec.Dy.val_whole, t e m.ok]; rfl) (Dict.valid _) (.refl _), fun e o => ?_⟩
      simp only [querySum, Spec.Dy.val_sum, Spec.Dy.val_mul]
      exact Finset.sum_congr rfl fun j m => by rw [turning_short s (o.update (Nat.lt_succ_iff.1 (Finset.mem_range.1 m)))]
    · unfold queryWords; split <;> rfl
    · unfold queryWords; split <;> exact fun _ => List.mem_map_of_mem
    · unfold queryWords; split <;> exact Dict.valid _
    · exact List.cons_subset.2 ⟨by simp [longData, Bf16.longData], fun _ m => List.mem_append_left _ (List.mem_append_right _ (by
        unfold queryWords at m ⊢; split at m <;> simp only [*, if_true] <;> exact m))⟩
    rintro ⟨t, _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, ys⟩⟩⟩⟩⟩ - <;> try exact .fail
    let f (k : String) (a) (x : Both) := Equals x (onHeads :: tokDict) a (((queryWords K Z slotted i).field k).val x.W)
    refine .know (fun x => (f "factor" y0 x ∧ f "above" y1 x ∧ f "under" y2 x ∧ f "over" y3 x) ∧
      (ys ≠ [] ↔ isTotal) ∧ ∀ y ∈ ys, f "margin" y x) (fun x h => ?_) ?_
    · have := x.fields (w := queryWords K Z slotted i) sw (by convert h.2.2; unfold queryWords; split <;> rfl)
      rw [show List.map _ _ = ["factor", "above", "under", "over"] ++ if isTotal then ["margin"] else [] by
        unfold queryWords; split <;> rfl] at this
      obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, e⟩⟩⟩⟩ := this; refine ⟨⟨a, b, c, d⟩, ?_⟩
      cases u : isTotal <;> rw [u] at e; · cases e; simp
      obtain _ | ⟨e, ⟨⟩⟩ := e; simpa using e
    refine .bind (.siteTable [mixes Z slotted i] ⟨⟨.cell, i, "o"⟩, _⟩ (Dict.valid (channelDict (Frame.head Z) Bfloat.heads)) sp
      (covers_of (.of_eq (by simp; rfl))) Names.bare nofun (one_site i (by listed))) (fun _ _ => trivial) ?_
    rintro _ (_ | ⟨o, ⟨⟩⟩)
    refine .closeAfter <| .closeAfter <| .closeAfter <| .bind (.reach q k b'.2.2.2.1 b'.2.1) (fun x h =>
        have h := h.1.1.1.1.1.1.1.1.1
      ⟨⟨h.1.1.1.2.1, h.1.1.2.1⟩, h.1.2 _ (.head _), h.2 _ (.head _)⟩) ?_
    rintro ⟨r, tables⟩ ⟨rfl, laid⟩
    refine .summing (i := i) 0 fun total sm => .reading b'.2.2.2.1 fun w _ _ => .know (fun x =>
      Spelt i (wholeAt (x.θ r.number)) x.W ∧ Equals x (onHeads :: tokDict) total ((Far.total Z slotted i).val x.W) ∧
      Equals x (onHeads :: tokDict) (Tensor.summed.V w [Bfloat.source]) fun e => 1 - (idle K Z slotted i).val x.W e) (fun x h =>
          ?_) <|
      .exact V _ (fun x h => ?_) <| .exact V _ (fun x h => ?_) <| .exact V _ (fun x h => ?_) <|
      .bind (B := fun _ => True) (P := fun _ _ => True) ?_ (fun _ => id) fun _ _ => .summing (i := i) 2 fun _ sm =>
      .bind (.nearest o rfl (mixed i) le_rfl fun x h => ⟨h.1.1.1.1.2 _ (.head _), (((h.1.1.1.1.1.2.1.1.mono (E :=
          channelDict _ _) (by amid)).mul .two).mul
        (sm x h.1.2.1.2.2 rfl)).congr fun _ _ _ => by simp [mixed, sumEx]⟩) (fun _ => id) fun _ _ =>
      .pure ⟨rfl, laid, paired v laid val⟩ fun x h => ⟨h.2.equals sp, h.1.1.1.1.1.1.1.1.1.1.1.2.1, h.1.1.1.1.2⟩
    · obtain ⟨-, s, a⟩ := h.1.1.1.1.1.1.1.1.1.1.1.1.1.1
      exact ⟨a, sm x a.1 rfl, ((h.2.equals (.one (v := Frame.head Z) (by simp) (.one (.head _) .nil))).sum (Frame.source Z)
          (D := onHeads :: tokDict)
        (Dict.valid _)).congr fun _ e m => by
        simp only [Far.idle, ifLiving, S.flat, Spec.Dy.val_sub]; simp
        exact Finset.sum_congr rfl fun j k => ((short x s).2.2.1 _ (m.ok.update (Nat.lt_succ_iff.1 (Finset.mem_range.1 k)))).symm⟩
    iterate 3
      obtain ⟨_, _, _, _⟩ := h.1.1.1.1.2.1; obtain ⟨-, _, _⟩ := h.2
      dsimp only [f] at *; equals_at η e u; simp [m, means]
    refine .mono (R := fun x => ys ≠ [] → x.Nil (m.getD 3 0)) (Declares.mono (Q := fun _ l => (∀ v ∈ l, v.Inside) ∧
        Tells _ l [] _ [] _) (.forIn
      (fun done _ l => (∀ v ∈ l, v.Inside) ∧ Tells _ l [] (fun x => done ≠ [] → x.Nil (m.getD 3 0)) [] fun _ => True)
      ⟨nofun, (Tells.nil fun _ _ => trivial).mono (fun _ => id) .rfl (by simp) fun _ => id⟩ ?_) fun _ _ q => ⟨trivial,
          q⟩) .rfl fun x h => ?_
    · rintro done y rest _ l rfl ⟨a, t⟩
      refine Declares.mono (Yields.summing (i := i) 1 fun _ sm => .exact V (m.getD 3 0) (fun x h => ?_) (.pure (C :=
          (· = ForInStep.yield PUnit.unit))
        (post := fun _ _ => True) rfl fun _ _ => trivial)) fun _ _ q => ⟨_, q.1, List.forall_mem_append.2 ⟨a, q.2.1⟩,
            (t.append (fun _ => id) (fun _ => id) q.2.2).mono
          (fun _ => id) .rfl (fun _ _ => by simp +contextual) fun _ => id⟩
      obtain ⟨u, v⟩ := h.1.1.1.1.1.2.2; obtain ⟨s, _, _⟩ := h.1.2; replace u := u.1 (by simp)
      have : Equals x (onHeads :: tokDict) _ _ := sm x (s.2.1 u) rfl; have := v y (by simp)
      dsimp only [f] at *; equals_at η e c; simp [m, means, show (K).total = true from u, sumEx]; ring
    · rw [h.1.1.1.1.2.2.1]; cases u : isTotal <;> simp [m, means, show (K).total = _ from u]
  · simp only [c, r, farNames, farSites, siteNames, wordNames, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      ← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero,
          zero_add]
    ac_rfl
  · intro x _
    have : Spec.Both.Hold { plain := tieRules K Z slotted i } x.W ↔ (tieRules K Z slotted i).Hold x.W := by simp [x.exact_iff]
    simp only [L, U, m, Attended, Reaches, Firms, farParts, farSites, Far.given, means, List.take, List.drop, List.map,
        List.cons_append, List.nil_append,
      List.forall_mem_cons, rules_iff, exactly_iff, Summed, List.not_mem_nil, false_imp_iff, implies_true, and_true, imp_and,
          this,
      List.getD_cons_zero, List.getD_cons_succ]
    constructor <;> (intro h; casesm* _ ∧ _; (with_reducible and_intros) <;> with_reducible assumption)
end Readable.Direct.Dy
