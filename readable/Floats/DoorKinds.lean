-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The kinds of batches of the function in bf16. -/
import Floats.DoorInside
noncomputable section
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bridge KL.Klv KL.Says KL.Says.Further
local notation "Z" => ZMod HashCore.F128.p128
variable (T : Papers) (L : Setup) (W : Bf16.Whole) (X : Further)
abbrev lateJob (M E lists lay b H places said) :=
  Job.mk M E lists lay b H places said (fun V => ∀ q ∈ W.sets, q.Holds V.weights) (W.exact.Met W.late.longData)
    (Beyond W.late W.more)
def flatLate : Job := lateJob W ⟨Unit, fun _ => T.describe, fun _ => T.data.leaves T.part, fun _ => (·.own T.terms)⟩ (fun _ =>
    []) [] (fun _ _ => #[])
  W.late.toBranch W.honest (fun _ t => ∀ y ∈ t, (request y.1 y.2).Valid T.terms) fun _ w g t i =>
    W.honest.verdict w g (t.getD i ([], []))
def packedLate : Job := let B := packedBatch T
  lateJob W (layouts T) (fun m => B.layout (starts T m.1)) (T.lists.map (·.1, [T.slots - 1, T.spans - 1]))
    (fun m back => let e := Papers.entries m.1; if back then e.mapIdx fun j x => j % T.spans - x else e) W.late.toBranch W.honest
    (fun m => B.places (starts T m.1) T.terms) fun m => W.said (starts T m.1)
def behindLate (n : ℕ) : Job := let h := (Behind.slackly W).honest; let K := Behind.floats W n
  lateJob W (layouts T) (fun _ => []) [] (fun _ _ => #[]) (Behind.onto W.ends K W.late.toBranch) (Behind.honestly W.ends K h)
    (Further.placed T)
    fun _ => Behind.answered W.ends K h (filler T.terms)
/-- The function at the sizes B. -/
structure Lone (B : Batch) : Prop where
  (whole : L.lineup.whole B T.terms.toManner = some W) (word : L.word = [])
/-- Tests on a classifier's settings, and those for the way back. -/
structure Judges (n : ℕ) : Prop where
  (flat : flatSizes (full T) L = []) (empty : T.spans = 0) (prompted : T.terms.prompted = some n)
  ok : Behind.ok W.ends (Behind.floats W n) W.late.toBranch ∧ untabled W.exact
def Relaxed (n : ℕ) : Prop := let B := unshared T L
  ((request (filler T.terms).1 (filler T.terms).2).Valid T.terms ∧ L.laid ≠ [] ∧ B.spans ≤ B.longest) ∧
    Behind.leaves W.ends (Behind.floats W n) W.late {} W.more
abbrev Job.Late (J : Job) (v : ℕ) := FulfilsLate { W.late with toBranch := J.b } J.H W.more J.M J.E J.places J.said T.terms
    T.slots v
variable {T L W X} {P : PairPlans} {J : Job} {N : Meaning} {B : Batch}
theorem Job.Late.fulfils {v} (h : J.Late T W v) : FulfilsIf (W.exact.Met W.late.longData) (Beyond W.late W.more) (J.b,
    J.H) J.M J.E J.places J.said T.terms T.slots v :=
  Longs.fulfils (by exact let k := longs W; ⟨k.1, k.2, k.3, k.4⟩) h
namespace Lone
section
variable (k : Lone T L W B)
include k
theorem branch (w : List ℕ → Z) : L.branch w = 0 := by simp [Layout.branch, k.word, sumT]
theorem pair : pairAt T L B = [W.player] := Lineup.whole_members k.whole
theorem read (kind) (w s : List ℕ → Z) : L.at kind w s = tensors kind (L.laid.getD 0 []) s := by rw [Layout.at, k.branch]
theorem one {b Sh} (e : N = meaning L.toLayout [b] Sh) : (∀ w, N.Format w → b.Format (weightsAt L w)) ∧
    (∀ w, N.claim w = b.claim (weightsAt L w)) ∧
    ∀ w s, N.IsRight w s = b.IsRight (weightsAt L w) (guardAt L s) := by
  simp +contextual [e, Bridge.meaning, Whole, Bridge.Format, Branched, funext_iff, Bridge.claim, IsRight, Layout.at, k.branch,
    weightsAt, guardAt]
theorem shaped (eight : B.cards = L.lineup.cards) (s) (g : guards T L s) : W.honest.Shaped (guardAt L s) := by
  have := g.2 0 (by omega); have e := k.whole; unfold guarding pairAt Setup.members at this
  obtain ⟨_, _, _, _⟩ := B; clear k
  revert e this eight; cases L.lineup <;> rintro this eight ⟨⟩; cases eight; exact (this _ rfl :)
theorem unplain : honestyAt T L B = [] := honesty_nil T L (Lineup.late_whole k.whole).1
end

/-! ## Whole slots -/
section
variable (k : Lone T L W (unshared T L))
include k
theorem honests_eq (w : List ℕ → Z) : (Bridge.honests T L)[L.branch w]? = some W.honest := by
  obtain ⟨a, -, b⟩ := Lineup.late_whole k.whole; rw [k.branch, Bridge.honests, Bridge.honesty, k.unplain, a, b]; rfl
variable (c : flatSizes T L = [])
include c
theorem flat_means : (flatLate T W).Means T L (pairMeaning T L) := by
  obtain ⟨⟨n, z, -⟩, -⟩ := flat_facts T L c; obtain ⟨e, o, x, y⟩ := whole_sized T L z k.whole
  have h := (Bf16.Whole.late_forced o (e ▸ rfl)).1; rw [x, y, show W.B.cards * W.B.slots = T.slots by rw [e]; exact n] at h
  obtain ⟨a, b, d⟩ := k.one (N := pairMeaning T L) (by rw [pairMeaning, Bridge.pair, k.pair]; rfl)
  exact ⟨⟨fun W D H s => ⟨s, W, D, rfl, H⟩, fun _ t m => Bf16.Whole.late_tabs t m _, by simpa [flatLate] using! h.1, by
    simpa [flatLate] using! h.2⟩,
    a, b, d, fun _ _ _ => rfl, fun _ w => w.1.2⟩
variable (s : L.lineup.served)
include s
theorem flat_late : (flatLate T W).Late T W T.verdicts := by
  obtain ⟨⟨n, z, -⟩, -⟩ := flat_facts T L c; obtain ⟨e, o, x, y⟩ := whole_sized T L z k.whole
  have h := (congr (congr (congrArg _ x) (show _ = T.slots by rw [e]; exact n)) y).mp
    (Bf16.Whole.total o (Lineup.few (three := true) s k.whole).1 (e ▸ rfl))
  exact ⟨h.once, fun _ w g t a b c f => (h.batch w g t a b c f).mono (fun _ => id) fun V u U B D x y own asks =>
    u U B (List.append_nil (Branch.data _) ▸ D) x y own (.inr asks), fun _ _ _ _ _ => h.verdict ..⟩
theorem flat_fills : (flatLate T W).Fills T L (pairMeaning T L) :=
  ⟨(k.flat_late c s).fulfils, nofun, (k.flat_means c).format, k.shaped rfl, fun _ _ _ => ⟨_, le_rfl, fun _ _ => rfl⟩,
    (of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 c).1)).imp_right And.left⟩
theorem flat_total (a : (flatLate T W).Placed T L) (b : (flatLate T W).Backed T L (pairMeaning T L) P) : Bridge.FlatTotal T L P :=
  fun x => (a.total (k.flat_means c) (k.flat_fills c s) b x).imp fun _ u => ⟨u.1, fun m r =>
    (u.2.1 m r).trans (and_congr_right' List.forall_mem_map),
    fun m x _ _ => ⟨_, k.honests_eq .., by rw [k.read, k.read]; exact congrFun₂ (u.2.2 m x) _ _⟩⟩
end

/-! ## Shared slots -/
section
variable (k : Lone T L W (packedBatch T))
include k
theorem saids_eq (w : List ℕ → Z) : (saids T L)[L.branch w]? = some W.said := by rw [k.branch, saids, k.unplain, k.whole]; rfl
variable (c : packedSizes T L = [])
include c
theorem packed_means : (packedLate T W).Means T L (pairMeaning T L) := by
  obtain ⟨⟨sp, -, n, -, z, ad⟩, -⟩ := packed_sizes T L c; obtain ⟨e, o, x, y⟩ := whole_sized T L z k.whole
  obtain ⟨a, b, d⟩ := k.one (N := pairMeaning T L) (by
    rw [← packed_meaning T L sp z.near, packedMeaning, packedPair, k.pair]; rfl)
  have h := Bf16.Whole.late_packs o (e ▸ rfl); rw [e, x, y] at h; have nz : T.spans ≠ 0 := by omega
  exact ⟨⟨fun W D H s => ⟨s, W, D, rfl, H⟩, fun _ t m => Bf16.Whole.late_tabs t m _,
    fun _ V i p r k u w => h.1 _ V i p r (ad _) (k.trans_eq n.symm) u (own_old T nz .. ▸ w),
    fun _ V V' i p r x k y u w => h.2 _ V V' i p r x (ad _) (k.trans_eq n.symm) y u (own_old T nz .. ▸ w)⟩, a, b, d,
      packed_mode c, fun _ w => w.1.2⟩
variable (s : L.lineup.served)
include s
theorem packed_late : (packedLate T W).Late T W T.verdicts := by
  obtain ⟨⟨sp, -, n, -, z, ad⟩, -⟩ := packed_sizes T L c; obtain ⟨e, o, x, y⟩ := whole_sized T L z k.whole; have nz :
    T.spans ≠ 0 := by omega
  have h := (congr (congr (congrArg _ e) x) y).mp (Bf16.Whole.packsTotal o (Lineup.few (three := true) s k.whole).1 (e ▸ rfl))
  exact ⟨h.once, fun m w g t a b _ p => (h.batch _ w g t (ad m) a b p).mono (fun _ => id) fun V u U B D x y own ask =>
    u U B D x y own (.inr (n.symm ▸
    ask.imp_left (.imp fun _ => .imp fun _ => .imp_right (.imp_right (·.trans (congrFun (own_old T nz ..) _)))))), fun _ =>
      h.verdict _⟩
theorem packed_fills : (packedLate T W).Fills T L (pairMeaning T L) := by
  obtain ⟨⟨sp, -, -, -, z, -⟩, -⟩ := packed_sizes T L c; have nz : T.spans ≠ 0 := by omega
  exact ⟨(k.packed_late c s).fulfils, fun _ _ => nofun, (k.packed_means c).format, k.shaped (by rw [Lineup.cards, z.near]; rfl),
    fun _ _ _ => ⟨_, le_rfl, by simp [packedLate, funext_iff, Request.ownIn, Request.ownAt, Request.own, Ends.seated, nz]⟩,
    (of_decide_eq_true (Even.need_nil.1 c)).imp And.left And.left⟩
theorem packed_total (a : (packedLate T W).Placed T L) (b : (packedLate T W).Backed T L (pairMeaning T L) P) :
    PackedTotal T L P :=
  fun x => (a.total (k.packed_means c) (k.packed_fills c s) b x).imp fun _ u =>
  ⟨u.1, u.2.1, fun m x => ⟨_, k.saids_eq .., by rw [k.read, k.read]; exact u.2.2 m x⟩⟩
end

/-! ## A classifier -/
section
variable {n : ℕ} (k : Lone T L W (unshared T L)) (c : Judges T L W n)
include k c
theorem sizes : (W.B = unshared T L ∧ W.ok ∧ W.ends.toTerms = T.terms) ∧ W.ends.cards * W.ends.slots = T.slots := by
  obtain ⟨⟨n, z, -⟩, -⟩ := flat_facts _ L c.flat; obtain ⟨e, o, x, -⟩ := whole_sized (full T) L z k.whole
  exact ⟨⟨e, o, x⟩, (e ▸ n :)⟩
theorem behind_own : let D := W.ends; T.slots / 2 = D.cards * Behind.half D ∧
    ∀ m (u : Request), u.Valid D.toTerms → (layouts T).own m u = Behind.ownUnder u D.toTerms (D.cards * Behind.half D) := by
  intro D; obtain ⟨⟨-, -, x⟩, n⟩ := k.sizes c
  have e : T.slots / 2 = D.cards * Behind.half D := by rw [← n, c.ok.1.2.2.1.1, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  replace x : D.toTerms = T.terms := x
  refine ⟨e, fun m u v => funext₃ fun i key l => ?_⟩
  simp only [Papers.under, c.empty, if_true, Request.ownIn, Ends.seated, ne_eq, e, Behind.ownUnder, x]
  by_cases w : D.cards * Behind.half D ≤ i <;> by_cases u : key = "G" <;> cases l <;> simp [w, u, Request.ownAt, x ▸ v,
    Nat.mod_one]
theorem hears : Behind.Hears W.ends (Behind.floats W n) (fun w => Behind.Beats W.ends (W.logits w)) (W.exact.Met W.late.longData)
    W.late.toBranch
    (Spec.Based W.late.data) := have ⟨⟨e, o, _⟩, _⟩ := k.sizes c; have u := c.ok.1
  Behind.hears_floats o u.1.1 (congrArg Batch.packed e) u.1.2.1 n (still c.ok.2 (longs W).kind) (fun _ => id) (L := n) u.2.1.1
theorem behind_means : let D := W.ends; let J := behindLate T W n
    J.Means { T with verdicts := 2 ^ wide D } L (base T L) ∧ Soon J.M J.E D J.b := by
  intro D J; obtain ⟨⟨e, o, x⟩, n'⟩ := k.sizes c; have u := c.ok.1; have h := (Bf16.Whole.late_forced o
    (congrArg Batch.packed e)).1
  have all (V) (d : Spec.Based (W.late.data ++ []) V) : Spec.Based W.late.data V := List.append_nil W.late.data ▸ d
  have le : D.cards * Behind.half D ≤ D.cards * D.slots := Nat.mul_le_mul_left _ (Nat.div_le_self ..)
  have := Behind.owes (P := J.sets) (n := 2 ^ wide D) (X := []) (M₀ := ⟨Unit, fun _ => [], 0, fun _ => (·.own D.toTerms)⟩) nofun
    all () u (k.hears c)
    ⟨fun W D H s => ⟨s, W, D, rfl, H⟩, fun _ t m => Bf16.Whole.late_tabs t m _, fun _ W i p r k u w D =>
      h.1 W i p r (k.trans_le le) u w (all _ D),
      fun _ W W' i p r x k y u w w' s D D' => h.2 W W' i p r x (k.trans_le le) y u w w' s (all _ D) (all _ D')⟩ ⟨n'.symm,
        Nat.pow_le_pow_right two_pos (by
      have := D.prompted.isSome.toNat_le; have : D.flags ≤ _ := (u.1.1.2.2.2.2.2.2 u.1.2.1).2.2.2.1.2.1.2.1; rw [Says.wide]
      omega)⟩ (fun _ => rfl) (k.behind_own c).2
  obtain ⟨a, b, d⟩ := k.one (N := base T L) (by rw [base_flat, Bridge.pair, k.pair]; rfl)
  simp only [sensed_eq, c.prompted] at a b d
  exact ⟨⟨x ▸ this, a, b, d, fun _ _ _ => rfl, fun _ w => w.1.2⟩, fun _ m V r i v O B R => by_contra fun w =>
    Behind.barred u R B.1 (not_lt.1 w) ((k.behind_own c).2 m r v ▸ O)⟩
variable (s : L.lineup.served) (r : Relaxed T L W n)
include s r
theorem behind_late : (behindLate T W n).Late T W (2 ^ wide W.ends) := by
  obtain ⟨⟨e, o, x⟩, n'⟩ := k.sizes c; have u := c.ok.1; obtain ⟨⟨fill, -, whole⟩, lv⟩ := r; obtain ⟨e', own⟩ := k.behind_own c
  have all (V) (d : Spec.Based (W.late.data ++ []) V) : Spec.Based W.late.data V := List.append_nil W.late.data ▸ d
  have := Behind.late_back (filler := filler T.terms) (X := []) nofun () (M₀ := ⟨Unit, fun _ => [], fun _ => 0, fun _ =>
    (·.own W.ends.toTerms)⟩) (fun _ => rfl) own
    (x ▸ fill) (b := W.late) (fun _ _ _ _ _ => rfl) all u lv (k.hears c) (Behind.backs_floats u.2.1.1
      (Nat.mul_le_mul_left 32 (e ▸ whole)) rfl)
    (Behind.slackly_total u.2.1.1 o (Lineup.few (three := true) s k.whole).1 (congrArg Batch.packed e) rfl all fun _ _ => rfl)
  rw [← e', n', x] at this
  simp only [Job.Late, behindLate]; rwa [show Further.placed T = _ from funext₂ fun _ _ => if_pos c.empty]
theorem behind_fills : (behindLate T W n).Fills { T with verdicts := 2 ^ wide W.ends } L (X.meaning T L) := by
  have j : Lone (full T) L W (unshared (full T) L) := ⟨k.1, k.2⟩
  refine ⟨(k.behind_late c s r).fulfils, fun _ => by simp [behindLate, Further.placed, c.empty], fun w f =>
    (j.flat_means c.flat).format w f.1,
    fun g f => ⟨k.shaped rfl g f.1, prompt_fits (by rw [Bridge.pair, k.pair]; exact List.length_pos_iff.2 r.1.2.1) f.2.1 0
      W.player
      (by rw [Bridge.pair, k.pair]; rfl) _ c.ok.1.2.1.1⟩, fun m r i => ⟨if T.slots / 2 ≤ i then 0 else i, by
        split <;> omega, ?_⟩, (j.flat_fills c.flat s).room⟩
  simp [behindLate, funext_iff, Papers.under, c.empty, Request.ownIn, Request.ownAt, Request.own, Ends.seated]
end

/-! ## Bits that aren't shown -/
variable (top : T.verdicts ≤ 2 ^ 120 ∧ X.top + 1 = T.terms.bits + T.terms.prompted.isSome.toNat)
include top
theorem told_flat (k : Lone T L W (unshared T L)) (c : flatSizes (full T) L = []) (pn : T.terms.prompted = none) :
    let D := W.ends; let J := flatLate T W
    X.toTelling.ok D J.b → (J.told T X D).Means T L (X.meaning T L) ∧ ∀ P, ((J.told T X D).Placed T L → L.lineup.served →
      Spare T X J D ∧ Spared X D W.late W.more →
      (J.told T X D).Backed T L (X.meaning T L) P → X.FlatTotal T L P) := by
  intro D J ok; obtain ⟨⟨n, z, -⟩, -⟩ := flat_facts _ L c; obtain ⟨e, -, x, y⟩ := whole_sized (full T) L z k.whole
  have p : D.prompted = .none := (congrArg (·.prompted) x).trans pn; have w := wide_of p y; have j :
    Lone (full T) L W (unshared (full T) L) := ⟨k.1, k.2⟩
  have t : Tells T X J D := ⟨ok, x, by rw [show D.toBatch = _ from e]; exact ((one_mul _).trans n).symm, top, fun _ => ⟨nofun, by
    simp [J, flatLate, Request.own]⟩⟩
  have f : (J.told T X D).Means T L (X.meaning T L) := t.means (by rw [w, base_none pn]; exact j.flat_means c) (.none p)
  refine ⟨f, fun P a r s b x => (a.total f (t.late (Job.Fills.upon (by rw [w, base_none pn]; exact j.flat_fills c r)) ⟨rfl,
    rfl⟩ (longs W)
    (w ▸ j.flat_late c r) s.1 s.2 (by simp [p])) b x).imp fun _ u => ⟨u.1, fun m r =>
      (u.2.1 m r).trans (and_congr_right' List.forall_mem_map),
      fun m x _ _ => ⟨_, k.honests_eq .., ?_⟩⟩⟩
  rw [k.read, k.read]; exact (congrFun₂ (u.2.2 m x) _ _).trans (if_neg (by simp [pn]))
theorem told_packed (k : Lone T L W (packedBatch T)) (c : packedSizes (full T) L = []) (pn : T.terms.prompted = none) :
    let D := W.ends; let J := packedLate T W
    X.toTelling.ok D J.b → (J.told T X D).Means T L (X.meaning T L) ∧ ∀ P, ((J.told T X D).Placed T L → L.lineup.served →
      Spare T X J D ∧ Spared X D W.late W.more →
      (J.told T X D).Backed T L (X.meaning T L) P → X.SharedTotal T L P) := by
  intro D J ok; obtain ⟨⟨sp, -, n, -, z, -⟩, -⟩ := packed_sizes _ L c; obtain ⟨e, -, x, y⟩ := whole_sized (full T) L z k.whole
  have p : D.prompted = .none := (congrArg (·.prompted) x).trans pn; have w := wide_of p y; have j :
    Lone (full T) L W (packedBatch (full T)) := ⟨k.1, k.2⟩
  have nz : T.spans ≠ 0 := by simp only at sp; omega
  have t : Tells T X J D := ⟨ok, x, by rw [show D.toBatch = _ from e]; exact n.symm.trans (mul_comm ..), top, fun m =>
    ⟨by simp [J, packedLate, Batch.layout, packedBatch], fun r => by erw [own_old T nz]; simp [Request.ownAt, Request.own]⟩⟩
  have f : (J.told T X D).Means T L (X.meaning T L) := t.means (by rw [w, base_none pn]; exact j.packed_means c) (.none p)
  refine ⟨f, fun P a r s b x => (a.total f (t.late (Job.Fills.upon (by rw [w, base_none pn]; exact j.packed_fills c r)) ⟨rfl,
    rfl⟩ (longs W)
    (w ▸ j.packed_late c r) s.1 s.2 (by simp [p])) b x).imp fun _ u => ⟨u.1, fun m r => by erw [placed_eq nz]; exact u.2.1 m r,
      fun m x => ⟨_, ?_, by rw [k.read, k.read]; exact u.2.2 m x⟩⟩⟩
  erw [wholes_eq L nz]; exact List.getElem?_map.trans (congrArg _ (k.saids_eq ..))
theorem told_behind {n} (k : Lone T L W (unshared T L)) (c : Judges T L W n) : let D := W.ends; let J := behindLate T W n
    X.toTelling.ok D J.b → (J.told T X D).Means T L (X.meaning T L) ∧ ∀ P, ((J.told T X D).Placed T L → L.lineup.served →
      Spare T X J D ∧ Spared X D W.late W.more →
      Relaxed T L W n → (J.told T X D).Backed T L (X.meaning T L) P → X.SharedTotal T L P) := by
  intro D J ok; obtain ⟨⟨e, -, x⟩, n'⟩ := k.sizes c
  have t : Tells T X J D := ⟨ok, x, by
    rw [show D.packed = false from congrArg Batch.packed e]; exact ((one_mul _).trans n').symm, top, fun _ => ⟨nofun, by
    simp [J, behindLate, Papers.under, c.empty, Request.ownIn, Request.ownAt, Request.own]⟩⟩
  have f : (J.told T X D).Means T L (X.meaning T L) := t.means (k.behind_means c).1 (k.behind_means c).2
  refine ⟨f, fun P a r s z b x => (a.total f (t.late (k.behind_fills c r z) ⟨rfl, rfl⟩ (longs W) (k.behind_late c r z) s.1 s.2
    fun _ => (k.behind_own c).1) b x).imp
    fun _ u => ⟨u.1, u.2.1, fun m x => ⟨_, ?_, by rw [k.read, k.read]; exact u.2.2 m x⟩⟩⟩
  have j := k.whole; rw [Further.wholes, if_pos c.empty, k.branch, c.prompted]; clear * - j
  revert j; unfold Bridge.pair pairAt Setup.members Bridge.honests Bridge.honesty honestyAt Setup.models
  cases L.lineup <;> rintro ⟨⟩; rfl
end Lone
end Readable.Roll
