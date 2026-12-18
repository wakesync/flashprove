-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PublicKeys.lean: one system under any keys of its index. A key gives first bytes, points, and what the tree's word has beside the code word. -/
import KL.IndexLift
import KL.IndexFill
import KL.PublicFacts
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat
/-- The promises read no leaf of a key. -/
def PairPlans.unkeyed (H : PairPlans) : Bool := ∀ P ∈ H.promised, P.avoids
def Index.strict (I : Index) : Index := { I with granted := I.granted.filter (!·.forPlans) }
variable {p : ℕ} [Big p]
namespace Guarded
variable (S : Guarded p) (K : Type) (describe : S.Mode × K → Bytes) (points errors : K → List ℕ → ZMod p)
/-- **Under honest keys**: any first bytes and points. -/
abbrev pointed : Guarded p :=
  { S with Mode := S.Mode × K, describe, batchData m := update (S.batchData m.1) indexZ (points m.2), inputs m := S.inputs m.1, claim m := S.claim m.1, unveil m := S.unveil m.1, IsRight m := S.IsRight m.1 }
/-- **Under any keys**: the tree's word may differ from the code word. -/
abbrev keyedBy : Guarded p :=
  { S.pointed K describe points with batchData m := update (update (S.batchData m.1) indexZ (points m.2)) indexErrors (errors m.2), index := S.index.strict }
/-- No file fills these two leaves. -/
def Unfilled : Prop := ∀ mode, S.batchData mode indexErrors = 0 ∧ S.batchData mode indexNought = 0
end Guarded

/-! ## Proofs -/

variable {G : Ground p} {σ σ' data data' : Leaves (ZMod p)}
theorem Props.avoids_iff {P : Props} (h : P.avoids) (same : ∀ i ∉ keyLeaves, σ i = σ' i) {ρ now} : P.Holds G σ ρ now ↔ P.Holds G σ' ρ now := P.congr fun i m => same i (of_decide_eq_true h i m)
theorem off_points {i} (h : i ∉ keyLeaves) : i ≠ indexZ := by rintro rfl; exact h (.head _)
theorem off_errors {i} (h : i ∉ keyLeaves) : i ≠ indexErrors := by rintro rfl; exact h (.tail _ (.head _))
/-- The leaves, with the key's from the data. -/
def rekeyed (data σ : Leaves (ZMod p)) : Leaves (ZMod p) := fun i => if i ∈ keyLeaves then data i else σ i
theorem rekeyed_off : ∀ i ∉ keyLeaves, rekeyed data σ i = σ i := fun _ h => if_neg h
theorem rekeyed_base {base : List ℕ} (same : ∀ i ∉ keyLeaves, data' i = data i) (h : ∀ i ∈ base, σ i = data' i) : ∀ i ∈ base, rekeyed data σ i = data i := fun i m => by
  unfold rekeyed; split; exacts [rfl, (h i m).trans (same i ‹_›)]
theorem Table.meets_congr {t : Table} (h : ∀ i ∈ ids t.terms, σ i = σ' i) {x i} : t.meets σ x i → t.meets σ' x i := fun ⟨τ, a, b, c⟩ => by
  have key (e) {ts} (hs : ts ⊆ t.terms) : sumT (fun j => if j ∈ t.T :: t.inner then τ j else σ' j) e ts 0 = sumT τ e ts 0 :=
    sumT_congr _ (fun i hi => by
      obtain ⟨u, hu, hi⟩ := mem_ids.1 hi
      split
      · rfl
      · rw [b i ‹_›, h i (mem_ids.2 ⟨u, hs hu, hi⟩)]) (fun _ _ => rfl) fun _ _ _ _ => rfl
  exact ⟨_, (if_pos (by simp)).trans a, fun j hj => if_neg hj, fun e he hp =>
    ⟨fun r hr => (key e (Table.rule_sub hr)).trans ((c e he hp).1 r hr), fun w hw => key e (Table.whole_sub hw) ▸ (c e he hp).2 w hw⟩⟩
theorem Index.strict_kept (I : Index) : (I.strict.sure ++ I.strict.far).filter (!·.forPlans) = (I.sure ++ I.far).filter (!·.forPlans) := by
  simp only [Index.sure, Index.strict, List.filter_append, List.filter_filter, Bool.and_self]
theorem Pair.strict_begin (S : Pair) : ({ S with index := S.index.strict } : Pair).begin = S.begin := by
  simp only [Pair.begin, Index.strict_kept]; rfl
theorem Pair.strict_passes {S : Pair} (yes : S.passes) : ({ S with index := S.index.strict } : Pair).passes := by
  have k := of_decide_eq_true yes; have j := of_decide_eq_true k.2.2.2.1.2
  refine decide_eq_true ⟨k.1, k.2.1, S.strict_begin ▸ k.2.2.1, ⟨k.2.2.2.1.1, decide_eq_true ⟨j.1, j.2.1, j.2.2.1, j.2.2.2.1, fun f m => j.2.2.2.2.1 f ?_, j.2.2.2.2.2⟩⟩, fun b => ?_⟩
  · exact List.mem_append.2 ((List.mem_append.1 m).imp_left fun m => List.mem_append.2 ((List.mem_append.1 m).imp_right List.mem_of_mem_filter))
  · have := k.2.2.2.2 b
    simp only [Pair.split, Pair.solo, Pair.final, Pair.draws, strict_begin] at this ⊢; exact this
theorem Pair.strict_dues (S : Pair) : ({ S with index := S.index.strict } : Pair).dues = S.dues := by
  funext b; simp only [Pair.dues, Pair.solo, Pair.draws, strict_begin]; rfl
theorem Pair.strict_bounded {S : Pair} {round all} (h : S.bounded round all) : ({ S with index := S.index.strict } : Pair).bounded round all := by
  simp only [Pair.bounded, Pair.strict_dues] at h ⊢; exact h
namespace Guarded
variable {S : Guarded p} {K : Type} {describe : S.Mode × K → Bytes} {points errors : K → List ℕ → ZMod p} {round all : ℚ≥0}
theorem feed_off {string} (same : ∀ i ∉ keyLeaves, data' i = data i) : ∀ i ∉ keyLeaves, S.feed string data' i = S.feed string data i := fun i h => congrArg (Option.elim _ · _) (same i h)
/-- The debts don't depend on the key's leaves. -/
theorem debts_keyed (c : S.Vouched round all) (free : S.toPair.unkeyed) (D : S.Mode × K → Leaves (ZMod p)) (same : ∀ m, ∀ i ∉ keyLeaves, D m i = S.batchData m.1 i) (string) :
    let A : Guarded p := ({ S.pointed K describe points with batchData := D } : Guarded p).at string; A.Settled ∧ A.Forces := by
  obtain ⟨own, tables, laws, rules, -⟩ := of_decide_eq_true free
  obtain ⟨⟨a, b⟩, d⟩ := c.settled string; obtain ⟨⟨e, f⟩, g, h⟩ := c.forces string
  have mine q (m : q ∈ S.batch.own) : q.1 ∉ keyLeaves := fun k => own _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem m))) (List.mem_cons_of_mem _ k)
  refine ⟨⟨⟨a, fun m σ k => ?_⟩, d⟩, ⟨e, fun m s x y z σ u v k o F R r H => ?_⟩, g, fun m s x y z v σ σ' l l' u k k' o F sh ⟨R, r, H⟩ ⟨R', r', H'⟩ => ?_⟩ <;>
    replace k := rekeyed_base (S.feed_off (string := string) (same m)) k
  · obtain ⟨x, y⟩ := b m.1 _ k
    refine ⟨fun t j r u u' i lt v v' => x t j ((Props.avoids_iff (tables t j).1 rekeyed_off).2 r) u u' i lt ?_ ?_,
      fun L j r => (Props.avoids_iff (laws L j).2 rekeyed_off).1 (y L j ((Props.avoids_iff (laws L j).1 rekeyed_off).2 r))⟩ <;>
      exact Table.meets_congr (fun i n => (rekeyed_off i ((tables t j).2 i n)).symm) ‹_›
  · exact f m.1 s x y z (rekeyed _ σ) u v k (fun q n => (rekeyed_off _ (mine q n)).trans (o q n)) F R r ((Props.avoids_iff (rules R r) rekeyed_off).2 H)
  · exact h m.1 s x y z v (rekeyed _ σ) (rekeyed _ σ') l l' u k (fun i n => by unfold rekeyed; rw [k' i n]) (fun q n => ⟨(rekeyed_off _ (mine q n)).trans (o q n).1, (rekeyed_off _ (mine q n)).trans (o q n).2⟩) F sh
      ⟨R, r, (Props.avoids_iff (rules R r) rekeyed_off).2 H⟩ ⟨R', r', (Props.avoids_iff (rules R' r') rekeyed_off).2 H'⟩
theorem granted_keyed (c : S.Vouched round all) (free : S.toPair.unkeyed) (none : S.Unfilled) {mode D} (same : ∀ i ∉ keyLeaves, D i = S.batchData mode i)
    (near : ∀ q ∈ S.index.words, Public.Near S.pt (D indexErrors) (D indexZ) q.1 q.2) :
    (∀ string, ∀ f ∈ S.index.granted, (f.forPlans → D indexErrors = 0) → f.Says S.toGround (S.feed string D) 0) ∧ ∀ i ∈ S.index.reads, D i = S.guardData i := by
  obtain ⟨own, -, -, -, facts⟩ := of_decide_eq_true free
  have old string i (m : i ∈ indexNought :: keyLeaves) : S.feed string D i = D i := make_old fun k => own i (List.mem_append_left _ (List.mem_append_left _ k)) m
  refine ⟨fun string f m plans => (facts f m).elim (fun g => ?_) fun g => (f.congr (fun i n => S.feed_off same i (g i n)) fun _ _ => rfl).2 ((c.granted mode).1 string f m),
    fun i m => (same i fun k => own i (List.mem_append_left _ (List.mem_append_right _ m)) (List.mem_cons_of_mem _ k)).trans ((c.granted mode).2 i m)⟩
  refine Public.holds g ((old _ _ (by decide)).trans ((same _ (by decide)).trans (none mode).2)) (fun q e => ?_) fun x => (old _ _ (by decide)).trans (plans x)
  rw [old _ _ (by decide), old _ _ (by decide)]; exact near q (List.mem_filterMap.2 ⟨f, List.mem_filter.2 ⟨m, g⟩, e⟩)
theorem words_exact {I : Index} : ∀ q ∈ I.words, q.2.exact := fun q m => by
  obtain ⟨f, m, e⟩ := List.mem_filterMap.1 m
  have h := (List.mem_filter.1 m).2
  unfold Public.grants at h; split at h <;> simp only [decide_eq_true_eq, reduceCtorEq] at h <;> cases e
  exacts [h.2.2, h.2]
theorem plain_grounded (c : S.Vouched round all) (D : S.Mode × K → Leaves (ZMod p)) : ({ S.pointed K describe points with batchData := D, index := {} } : Guarded p).Grounded :=
  ⟨c.distance.1, ⟨c.distance.2.1.1, fun _ => ⟨nofun, fun _ _ => nofun⟩⟩, fun m => c.distance.2.2.1 m.1, fun m => c.distance.2.2.2 m.1⟩
/-- **What soundness asks holds under honest keys.** -/
theorem Vouched.pointed (c : S.Vouched round all) (free : S.toPair.unkeyed) (none : S.Unfilled) : (S.pointed K describe points).Vouched round all :=
  have same (m : S.Mode × K) : ∀ i ∉ keyLeaves, update (S.batchData m.1) indexZ (points m.2) i = S.batchData m.1 i := fun i h => update_of_ne (off_points h) ..
  have zero (m : S.Mode × K) : update (S.batchData m.1) indexZ (points m.2) indexErrors = 0 := (update_of_ne (by decide) ..).trans (none m.1).1
  ⟨c.passes, c.count, fun s => (debts_keyed (describe := describe) (points := points) c free _ same s).1, fun s => (debts_keyed (describe := describe) (points := points) c free _ same s).2, plain_grounded (describe := describe) (points := points) c _,
    fun m => (granted_keyed c free none (same m) fun q k => zero m ▸ Public.near_zero S.distinct (words_exact q k) _ _).imp_left fun k s f n => k s f n fun _ => zero m,
    fun rows k => ⟨(c.blind rows k).1, fun m => (c.blind rows k).2 m.1⟩⟩
/-- **And under keys whose words are near.** -/
theorem Vouched.keyedBy (c : S.Vouched round all) (free : S.toPair.unkeyed) (none : S.Unfilled) (near : ∀ k, ∀ q ∈ S.index.words, Public.Near S.pt (errors k) (points k) q.1 q.2) :
    (S.keyedBy K describe points errors).Vouched round all := by
  have same (m : S.Mode × K) : ∀ i ∉ keyLeaves, update (update (S.batchData m.1) indexZ (points m.2)) indexErrors (errors m.2) i = S.batchData m.1 i := fun i h =>
    (update_of_ne (off_errors h) ..).trans (update_of_ne (off_points h) ..)
  have pair : (S.keyedBy K describe points errors).toPair = { S.toPair with index := S.index.strict } := rfl
  have debts := debts_keyed (describe := describe) (points := points) c free _ same
  refine ⟨pair ▸ Pair.strict_passes c.passes, ⟨pair ▸ Pair.strict_bounded c.count.1, ?_⟩, fun s => ?_, fun s => ?_, plain_grounded (describe := describe) (points := points) c _, fun m => ?_,
    fun rows k => ⟨(c.blind rows k).1, fun m => (c.blind rows k).2 m.1⟩⟩
  · exact (show _ = S.risk from rfl).trans_le c.count.2
  · exact ⟨⟨(debts s).1.1.1, (debts s).1.1.2⟩, (debts s).1.2.1, nofun⟩
  · exact ⟨⟨(debts s).2.1.1, (debts s).2.1.2⟩, ⟨(debts s).2.2.1.1, nofun⟩, (debts s).2.2.2⟩
  have := granted_keyed c free none (same m) fun q k => by rw [update_self, update_of_ne (by decide), update_self]; exact near _ q k
  exact ⟨fun s f n => this.1 s f (List.mem_of_mem_filter n) fun x => by have := (List.mem_filter.1 n).2; simp [x] at this, this.2⟩
/-- Where the tree holds the code word, both have one verifier. -/
theorem keyedBy_zero (none : S.Unfilled) (string m) : ((S.keyedBy K describe points 0).at string).proofBatch m = ((S.pointed K describe points).at string).proofBatch m := by
  have : update (update (S.batchData m.1) indexZ (points m.2)) indexErrors 0 = update (S.batchData m.1) indexZ (points m.2) :=
    update_eq_self_iff.2 ((update_of_ne (by decide) ..).trans (none m.1).1).symm
  funext b x y
  have a : ((S.keyedBy K describe points 0).at string).seenBoth m x y = ((S.pointed K describe points).at string).seenBoth m x y :=
    congrArg (fun D => (({ S.pointed K describe points with batchData _ := D } : Guarded p).at string).seenBoth m x y) this
  exact congrArg₂ (fun z σ => verifier S.config S.toGround (fun σ ρ => (b, σ, ρ)) (S.online b) z σ 0) S.toPair.strict_begin a
end Guarded
namespace Spun
variable {S : Spun p} {K : Type} {describe : S.Mode × K → Bytes} {points : K → List ℕ → ZMod p} {H : PairPlans}
def Witnesses.pointed (W : S.Witnesses) (describe : S.Mode × K → Bytes) (points : K → List ℕ → ZMod p) : Spun.Witnesses (S.pointed K describe points) :=
  { W with model := { W.model with }, safe s := { W.safe s with }, batch s m := W.batch s m.1, admits m := W.admits m.1, verdict m := W.verdict m.1 }
/-- **The honest side serves under all honest keys.** -/
theorem Meets.pointed {W : S.Witnesses} (h : S.Meets H W) (free : S.toPair.unkeyed) (free' : H.unkeyed) : Spun.Meets (S.pointed K describe points) H (W.pointed describe points) := by
  refine ⟨h.1, h.2.1, fun string x m requests a => ?_⟩
  obtain ⟨few, shared, own, told⟩ := h.2.2 string x m.1 requests a
  refine ⟨few, ?_⟩
  intro texts ω owed
  have avoids : ∀ i ∈ owed.ids, i ∉ keyLeaves := by
    have one {l : List Props} (k : ∀ P ∈ l, P.avoids) (d) : ∀ i ∈ (l.getD d {}).ids, i ∉ keyLeaves := by
      rw [List.getD_eq_getElem?_getD]; cases e : l[d]?; exacts [nofun, of_decide_eq_true (k _ (List.mem_of_getElem? e))]
    intro i n
    have : i ∈ (S.batch.rules.getD (W.model.branch x.1) {}).ids ∨ i ∈ (H.promised.getD (W.model.branch x.1) {}).ids := by
      simp only [owed, Plans.owed, Props.ids, Props.add, List.flatMap_append, List.mem_append] at n ⊢; tauto
    exact this.elim (one (of_decide_eq_true free).2.2.2.1 _ i) (one (of_decide_eq_true free') _ i)
  have same i (n : i ∉ keyLeaves) : ω i = (S.at string).beside true ((S.at string).batchData m.1) (W.load string x).1 ((S.at string).tables (W.at string x) m.1 (W.load string x) texts) i :=
    ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => S.feed_off (fun i h => update_of_ne (off_points h) ..) i n) fun _ => rfl
  have with' mine : ∀ i ∈ owed.ids, withOwn S.config ω mine i = withOwn S.config _ mine i := fun i n => ite_congr rfl (fun _ => rfl) fun _ => same i (avoids i n)
  exact ⟨fun P sub u => (P.congr fun i n => same i (avoids i (sub.ids n))).2 (shared P sub u), fun slot text n rel mine i => (owed.congr (with' mine)).2 (own slot text n rel mine i),
    fun slot lt => ⟨(told slot lt).1, (owed.congr (with' _)).2 (told slot lt).2⟩⟩
theorem Planned.pointed {W : S.Witnesses} {c t} (k : S.Planned H W c t) (free : S.toPair.unkeyed) (free' : H.unkeyed) : Spun.Planned (S := S.pointed K describe points) (H := H) (W := W.pointed describe points) c t :=
  ⟨k.1, k.2, k.3, k.4.pointed free free', k.5⟩
end Spun
end KL
