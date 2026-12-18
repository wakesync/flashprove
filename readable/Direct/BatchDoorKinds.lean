-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The kinds of batches: whole or shared slots, a classifier, and bits that aren't shown. -/
import Direct.BatchDoorTotal
import KL.SaysToldTotal
noncomputable section
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bridge KL.Klv KL.Says KL.Says.Further
local notation "Z" => ZMod HashCore.F128.p128
variable (T : Papers) (L : Setup) (S : Ends.Model) (H : Honesty) (X : Further)
def flatJob : Job := let D := S.at (unshared T L) T.terms.toManner; let h := D.worked.honest H.toHonest
  ⟨⟨Unit, fun _ => T.describe, fun _ => T.data.leaves T.part, fun _ => (·.own T.terms)⟩, fun _ => [], [], fun _ _ => #[], D.branch, h,
    fun _ t => ∀ y ∈ t, (request y.1 y.2).Valid T.terms, fun _ w g t i => h.verdict w g (t.getD i ([], [])), fun _ => True, fun _ => True, fun _ => True⟩
def packedJob : Job := let B := packedBatch T; let D := S.at B T.terms.toManner
  ⟨layouts T, fun m => B.layout (starts T m.1), T.lists.map (·.1, [T.slots - 1, T.spans - 1]),
    fun m back => let e := Papers.entries m.1; if back then e.mapIdx fun j x => j % T.spans - x else e, D.branch, D.worked.honest H.toHonest,
    fun m => B.places (starts T m.1) T.terms, fun m => D.worked.said H.toHonest (starts T m.1), fun _ => True, fun _ => True, fun _ => True⟩
def behindJob (n : ℕ) : Job := let D := S.at (unshared T L) T.terms.toManner; let h := (Behind.slack D).worked.honest H.toHonest; let K := Behind.ints D n
  ⟨layouts T, fun _ => [], [], fun _ _ => #[], Behind.onto D K (Behind.twofold D D.branch), Behind.honestly D K h, Further.placed T,
    fun _ => Behind.answered D K h (filler T.terms), fun _ => True, fun _ => True, fun _ => True⟩
def Job.told (J : Job) (D : Ends.Model) : Job := { J with b := X.on D X.place J.b, said m w g t i := X.shownAt T i (J.said m w g t i) }
/-- One function, with its honest side. -/
structure Single : Prop where
  (models : L.models = [S]) (honests : L.lineup.honests (L.laid.length == 3) = [H]) (word : L.word = [])
def Roomy (B : Batch) : Prop := L.lineup.served ∧ L.lineup.roomy B ∧ ∀ q ∈ honestyAt T L B, q.1.fits q.2.toHonest q.2.most
/-- Tests on a classifier's settings, and those for the way back. -/
structure Classes (n : ℕ) : Prop where
  (flat : flatSizes (full T) L = []) (empty : T.spans = 0) (prompted : T.terms.prompted = some n)
  ok : let D := S.at (unshared T L) T.terms.toManner; Behind.ok D (Behind.ints D n) (Behind.twofold D D.branch) ∧ D.heats = 0 ∧ Behind.parts D
def Eased (n : ℕ) : Prop := let B := unshared T L; let D := S.at B T.terms.toManner
  ((request (filler T.terms).1 (filler T.terms).2).Valid T.terms ∧ L.laid ≠ [] ∧ B.spans ≤ B.longest) ∧
  Behind.leaves D (Behind.ints D n) ⟨Behind.twofold D D.branch, [], [], {}, [], []⟩ (H.promised B) {} ∧ Behind.halved (Behind.slack D.worked) (H.promised B)
variable {T L S H X} {P : PairPlans} {J : Job} {N : Meaning}
theorem owes_if {p b Y s v} {M : Modes p} {E} : Owes b M E Y s v ↔ OwesIf (fun _ => True) (fun _ => True) b M E Y s v :=
  ⟨fun h => ⟨fun W a b _ => h.format W a b, h.one, by simpa using h.claim, by simpa using h.right⟩,
    fun h => ⟨fun W a b => h.format W a b trivial, h.one, by simpa using h.claim, by simpa using h.right⟩⟩
theorem owes_flat {p b Y s v x y} (f : Branch.Forced b Y s v) : OwesIf (p := p) (fun _ => True) (fun _ => True) b ⟨Unit, x, y, fun _ => (·.own Y)⟩ (fun _ => []) Y s v :=
  ⟨fun W a b _ => f.format W a b, by simpa using f.one, by simpa using f.claim, by simpa using f.right⟩
/-- The list of the spans at which requests begin. -/
theorem first_list (c : packedSizes T L = []) : ∃ q ∈ T.lists, ∀ m : (layouts T).Mode, ∀ y < T.slots, (Papers.entries m.1)[y]! ≤ T.spans - 1 ∧
    ∀ x ≤ T.spans - 1, (layouts T).data m q.1 [y, x] = if x = (Papers.entries m.1)[y]! then 1 else 0 := by
  simp only [packedSizes, Even.need_nil, decide_eq_true_eq] at c
  obtain ⟨-, -, -, ⟨sp, -⟩, -, -, kinds, -, fresh⟩ := c
  rcases e : T.lists with _ | ⟨⟨i, _, x⟩, _⟩ <;> simp only [e, List.map, List.cons.injEq, reduceCtorEq, List.forall_mem_cons] at kinds fresh
  refine ⟨_, .head _, fun m y lt => ⟨?_, fun j le => ?_⟩⟩
  · have r := Nat.mod_lt y (show 0 < T.spans by omega); have := first_entry T (a := 0) (s := y / T.spans) m.2 _ r
    simp only [mul_zero, zero_add, Nat.div_add_mod, lt, if_true] at this; exact this.ge.trans (Batch.first_le.trans (Nat.le_sub_one_of_lt r))
  have size : (Papers.entries m.1).size = T.slots := by simp [Papers.entries, m.2.1, show T.spans ≠ 0 by omega]
  simp [Data.leaves, Data.rep, Papers.under, e, kinds.1, fresh.1.2.1, Act.seen, Run.Rep.val, Run.inB, le, Nat.le_sub_one_of_lt lt, flat, size, lt,
    apply_ite Word.toZ, Act.toZ0, Act.toZ1]
namespace Single
variable (k : Single L S H)
include k
theorem mem : S ∈ L.models := k.models ▸ .head _
theorem branch (w : List ℕ → Z) : L.branch w = 0 := by simp [Layout.branch, k.word, sumT]
theorem late (B q) : L.lineup.late B q = none := by
  by_contra n; obtain ⟨_, n⟩ := Option.ne_none_iff_exists'.1 n; simpa [Setup.models, (Lineup.late_members n).2] using k.models
theorem pair (T B) : pairAt T L B = [(S.at B T.terms.toManner).player] := by
  rw [pairAt, Setup.members, Lineup.plain_members (k.late ..), ← Setup.models, k.models]; rfl
theorem honesty (T B) : honestyAt T L B = [(S.at B T.terms.toManner, H)] := by rw [honestyAt, k.models, k.honests]; rfl
theorem honest (T B) : (S.at B T.terms.toManner, H) ∈ honestyAt T L B := by rw [k.honesty]; exact .head _
theorem read (kind) (w s : List ℕ → Z) : L.at kind w s = tensors kind (L.laid.getD 0 []) s := by rw [Layout.at, k.branch]
theorem one {b Sh} (e : N = meaning L.toLayout [b] Sh) : (∀ w, N.Format w → b.Format (weightsAt L w)) ∧ (∀ w, N.claim w = b.claim (weightsAt L w)) ∧
    ∀ w s, N.IsRight w s = b.IsRight (weightsAt L w) (guardAt L s) := by
  simp +contextual [e, Bridge.meaning, Whole, Bridge.Format, Branched, funext_iff, Bridge.claim, IsRight, Layout.at, k.branch, weightsAt, guardAt]
theorem flat_is : pairMeaning T L = meaning L.toLayout [(S.at (unshared T L) T.terms.toManner).branch] (guards T L) := by
  rw [pairMeaning, Bridge.pair, k.pair]; rfl
theorem sides {j n i p} (s : L.lineup.served) : let D := S.at ⟨j, n, i, p⟩ T.terms.toManner; let h := D.worked.honest H.toHonest
    (∀ w, D.branch.Format w → h.Valid w) ∧ ∀ s, guards T L s → h.Shaped (guardAt L s) :=
  ⟨fun w f => ⟨(honesty_total T L s _ (k.honest ..)).1.valid w f.1, f⟩, fun _ g => guards_shaped T L g 0 _ (by rw [k.honesty]; rfl)⟩

/-! ## Whole slots -/
theorem flat_means (c : flatSizes T L = []) : (flatJob T L S H).Means T L (pairMeaning T L) := by
  obtain ⟨-, f, -⟩ := (flat_facts T L c).2.2 S k.mem; obtain ⟨x, y, z⟩ := k.one (k.flat_is (T := T))
  exact ⟨owes_flat f, x, y, z, fun _ _ _ => rfl, fun _ w => w.1.2⟩
theorem flat_fills (c : flatSizes T L = []) (r : Roomy T L (unshared T L)) : (flatJob T L S H).Fills T L (pairMeaning T L) := by
  obtain ⟨⟨n, z, ok⟩, -, forced⟩ := flat_facts T L c; obtain ⟨s, room, fits⟩ := r
  have m := k.honest T (unshared T L)
  obtain ⟨x, w, o⟩ := z.2.1 _ (model_mem T L k.mem); have tot := flat_total T L c s room k.mem m
  have h := (congr (congr (congrArg _ x) n) w).mp ((Lineup.agrees S k.mem).total o (fits _ m) (forced S k.mem).1 tot.1
    ⟨(honesty_total T L s _ m).1.worked, tot.2⟩ (flat_limited T L z.1 ok S k.mem))
  exact ⟨fulfils_if ⟨h.once, fun _ w g t a b c f => (h.batch w g t a b c f).imp fun W u D x y own asks => u (List.append_nil (Branch.data _) ▸ D) x y own (.inr asks),
    fun _ _ _ _ _ => h.verdict ..⟩, nofun, fun w f => (k.sides s).1 _ ((k.flat_means c).format w f), (k.sides s).2, fun _ _ _ => ⟨_, le_rfl, fun _ _ => rfl⟩,
    (of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 c).1)).imp_right And.left⟩
theorem honests_eq (T) (w : List ℕ → Z) : (Bridge.honests T L)[L.branch w]? = some (flatJob T L S H).H := by
  rw [k.branch, Bridge.honests, Bridge.honesty, k.honesty]; rfl
theorem flat_total (a : (flatJob T L S H).Placed T L) (c : flatSizes T L = []) (r : Roomy T L (unshared T L))
    (b : (flatJob T L S H).Backed T L (pairMeaning T L) P) : Bridge.FlatTotal T L P := fun x => (a.total (k.flat_means c) (k.flat_fills c r) b x).imp fun _ u =>
  ⟨u.1, fun m r => (u.2.1 m r).trans (and_congr_right' List.forall_mem_map), fun m x _ _ => ⟨_, k.honests_eq .., by rw [k.read, k.read]; exact congrFun₂ (u.2.2 m x) _ _⟩⟩

/-! ## Shared slots -/
theorem packed_means (c : packedSizes T L = []) : (packedJob T S H).Means T L (pairMeaning T L) := by
  obtain ⟨⟨sp, ok, n, -, z, ad⟩, -⟩ := packed_sizes T L c
  obtain ⟨x, y, u⟩ := k.one (N := pairMeaning T L) (by rw [← packed_meaning T L sp z.near, packedMeaning, packedPair, k.pair]; rfl)
  refine ⟨owes_if.1 ?_, x, y, u, fun m m' i => ?_, fun _ w => w.1.2⟩
  · obtain ⟨x, y, s⟩ := z.2.1 _ (model_mem T L k.mem); have fit := Lineup.suits_ok z.1 (.inr rfl); have nz : T.spans ≠ 0 := by omega
    have h := (congr (congrArg _ x) y).mp ((Lineup.agrees S k.mem).packs s (Lineup.packs ok fit S k.mem) (Lineup.limited _ (fun _ => ⟨ok, fit⟩) nofun S k.mem))
    exact ⟨h.format, fun _ => h.one _ (ad _), fun _ W i p r k u w => h.claim _ W i p r (ad _) (k.trans_eq n.symm) u (own_old T nz .. ▸ w),
      fun _ W W' i p r x k y u w => h.right _ W W' i p r x (ad _) (k.trans_eq n.symm) y u (own_old T nz .. ▸ w)⟩
  · obtain ⟨q, a, b⟩ := first_list c
    refine congrArg (packedBatch T).layout (funext₃ fun x y j => decide_eq_decide.2 (imp_congr_right fun lt => ?_))
    have := i _ (List.mem_map_of_mem a) _ (.cons (Nat.le_sub_one_of_lt lt) (.cons (b m _ lt).1 .nil))
    replace this := ((b m _ lt).2 _ (b m _ lt).1).symm.trans (this.trans ((b m' _ lt).2 _ (b m _ lt).1))
    rw [of_not_not fun e => one_ne_zero ((if_pos rfl).symm.trans (this.trans (if_neg e)))]
theorem packed_fills (c : packedSizes T L = []) (r : Roomy T L (packedBatch T)) : (packedJob T S H).Fills T L (pairMeaning T L) := by
  obtain ⟨⟨sp, ok, n, -, z, ad⟩, -⟩ := packed_sizes T L c; obtain ⟨s, -, fits⟩ := r; have fit := Lineup.suits_ok z.1 (.inr rfl)
  have m := k.honest T (packedBatch T)
  obtain ⟨r, t⟩ := honesty_total T L s _ m; obtain ⟨x, w, o⟩ := z.2.1 _ (model_mem T L k.mem); have nz : T.spans ≠ 0 := by omega
  have h := (congr (congrArg _ x) w).mp ((Lineup.agrees S k.mem).packsTotal o (fits _ m) (Lineup.packs ok fit S k.mem) (t _ ok fit rfl)
    ⟨r.worked, Lineup.gauged ok fit S k.mem⟩ (Lineup.limited _ (fun _ => ⟨ok, fit⟩) nofun S k.mem))
  exact ⟨fulfils_if ⟨h.once, fun m w g t a b _ p => (h.batch _ w g t (ad m) a b p).imp fun W u D x y own ask => u D x y own (.inr (n.symm ▸ ask.imp_left
      (.imp fun _ => .imp fun _ => .imp_right (.imp_right (·.trans (congrFun (own_old T nz ..) _)))))), fun _ => h.verdict _⟩, fun _ _ => nofun,
    fun w f => (k.sides s).1 _ ((k.packed_means c).format w f), (k.sides s).2,
    fun _ _ _ => ⟨_, le_rfl, by simp [packedJob, funext_iff, Request.ownIn, Request.ownAt, Request.own, Ends.seated, nz]⟩,
    (of_decide_eq_true (Even.need_nil.1 c)).imp And.left And.left⟩
theorem saids_eq (T) (w : List ℕ → Z) : (saids T L)[L.branch w]? = some ((S.at (packedBatch T) T.terms.toManner).worked.said H.toHonest) := by
  rw [k.branch, saids, k.honesty]; rfl
theorem packed_total (a : (packedJob T S H).Placed T L) (c : packedSizes T L = []) (r : Roomy T L (packedBatch T))
    (b : (packedJob T S H).Backed T L (pairMeaning T L) P) : PackedTotal T L P := fun x => (a.total (k.packed_means c) (k.packed_fills c r) b x).imp fun _ u =>
  ⟨u.1, u.2.1, fun m x => ⟨_, k.saids_eq .., by rw [k.read, k.read]; exact u.2.2 m x⟩⟩

/-! ## A classifier -/
variable {n : ℕ} (c : Classes T L S n)
include c
theorem behind_own : let D := S.at (unshared T L) T.terms.toManner; T.slots / 2 = D.cards * Behind.half D ∧
    ∀ m (u : Request), u.Valid D.toTerms → (layouts T).own m u = Behind.ownUnder u D.toTerms (D.cards * Behind.half D) := by
  intro D; obtain ⟨⟨n, z, -⟩, -⟩ := flat_facts _ L c.flat; have x : D.toTerms = T.terms := (z.2.1 _ (model_mem _ L k.mem)).1
  have e : T.slots / 2 = D.cards * Behind.half D := by
    rw [← show D.cards * D.slots = T.slots from n, c.ok.1.2.2.1.1, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  refine ⟨e, fun m u v => funext₃ fun i key l => ?_⟩
  simp only [Papers.under, c.empty, if_true, Request.ownIn, Ends.seated, ne_eq, e, Behind.ownUnder, x]
  by_cases w : D.cards * Behind.half D ≤ i <;> by_cases u : key = "G" <;> cases l <;> simp [w, u, Request.ownAt, x ▸ v, Nat.mod_one]
theorem behind_means : let D := S.at (unshared T L) T.terms.toManner; let J := behindJob T L S H n
    J.Means { T with verdicts := 2 ^ wide D } L (base T L) ∧ Soon J.M J.E D J.b := by
  intro D J; obtain ⟨⟨n', z, ok⟩, -, forced⟩ := flat_facts _ L c.flat; obtain ⟨x, y, o⟩ := z.2.1 _ (model_mem _ L k.mem)
  obtain ⟨u, cold, two⟩ := c.ok; have f := (forced S k.mem).1; have lim := flat_limited T L z.1 ok S k.mem; have ag := Lineup.agrees (B := unshared T L) (q := T.terms.toManner) S k.mem
  have all (W) (d : Spec.Based (D.branch.data ++ []) W) : Spec.Based D.branch.data W := List.append_nil D.branch.data ▸ d
  have h := owes_flat (p := HashCore.F128.p128) (x := fun _ => []) (y := 0) ((congr (congr (congrArg _ x) n') y).mpr (forced S k.mem).2.1)
  replace x : D.toTerms = T.terms := x
  have := Behind.owes (n := 2 ^ wide D) (X := []) (b := Behind.twofold D D.branch) (M₀ := ⟨Unit, fun _ => [], 0, fun _ => (·.own D.toTerms)⟩) nofun all () u
    (Behind.hears_worked ag o u.1.2.1 cold f lim (flat_last _ L c.flat k.mem) n u.2.1.1 two u.2.2.1.1 u.2.2.1.2.1)
    (Behind.owes_worked ag o f lim two u.2.2.1.1 u.2.2.1.2.1 rfl all (fun _ _ => rfl) h) ⟨n'.symm, Nat.pow_le_pow_right two_pos (by
      have := D.prompted.isSome.toNat_le; have : D.flags ≤ _ := (u.1.1.2.2.2.2.2.2 u.1.2.1).2.2.2.1.2.1.2.1; rw [Says.wide]; omega)⟩ (fun _ => rfl) (k.behind_own c).2
  obtain ⟨a, b, d⟩ := k.one (N := base T L) (by rw [base_flat, Bridge.pair, k.pair]; rfl)
  simp only [sensed_eq, c.prompted] at a b d
  exact ⟨⟨x ▸ this, a, b, d, fun _ _ _ => rfl, by rw [base_flat]; exact fun _ w => w.1.2⟩, fun _ m V r i v O B R => by_contra fun w => Behind.barred u R B.1 (not_lt.1 w) ((k.behind_own c).2 m r v ▸ O)⟩
theorem behind_fills (r : Roomy T L (unshared T L)) : let B := unshared T L; let D := S.at B T.terms.toManner; Eased T L S H n →
    (behindJob T L S H n).Fills { T with verdicts := 2 ^ wide D } L (X.meaning T L) := by
  intro B D ⟨⟨fill, few, whole⟩, lv⟩; obtain ⟨⟨n', z, ok⟩, -, forced⟩ := flat_facts _ L c.flat; obtain ⟨x, y, o⟩ := z.2.1 _ (model_mem _ L k.mem)
  obtain ⟨u, cold, two⟩ := c.ok; have f := (forced S k.mem).1; have lim := flat_limited T L z.1 ok S k.mem; have ag := Lineup.agrees (B := B) (q := T.terms.toManner) S k.mem
  obtain ⟨s, room, fits⟩ := r; have m := k.honest T B; have tot := Bridge.flat_total (full T) L c.flat s room k.mem m
  have all (W) (d : Spec.Based (D.branch.data ++ []) W) : Spec.Based D.branch.data W := List.append_nil D.branch.data ▸ d
  obtain ⟨e, own⟩ := k.behind_own c; replace x : D.toTerms = T.terms := x
  have := Behind.fulfils (H := (Behind.slack D).worked.honest H.toHonest) (filler := filler T.terms) (X := []) nofun () (M₀ := ⟨Unit, fun _ => [], fun _ => 0, fun _ => (·.own D.toTerms)⟩)
    (fun _ => rfl) own (x ▸ fill) (b := Behind.twofold D D.branch) (fun w g t i h => Behind.byHalf_first (S := (Behind.slack D).worked) w g t i h) all u lv.1
    (Behind.hears_worked ag o u.1.2.1 cold f lim (flat_last _ L c.flat k.mem) n u.2.1.1 two u.2.2.1.1 u.2.2.1.2.1)
    (Behind.backs_worked ag u.2.1.1 (Nat.mul_le_mul_left 32 whole) H.toHonest rfl) (Behind.twofold_worked_total ag u.2.1.1 o (fits _ m) f tot.1
      ⟨(honesty_total T L s _ m).1.worked, tot.2⟩ lim two u.2.2.1.1 u.2.2.1.2.1 lv.2 rfl all fun _ _ => rfl)
  rw [← e, show D.cards * D.slots = T.slots from n', x] at this
  refine ⟨fulfils_if ?_, fun _ => by simp [behindJob, Further.placed, c.empty], fun w f => (k.sides s).1 _ ((k.flat_means c.flat).format w f.1), fun g f => ⟨(k.sides s).2 g f.1,
    prompt_fits (by rw [Bridge.pair, k.pair]; exact List.length_pos_iff.2 few) f.2.1 0 D.player (by rw [Bridge.pair, k.pair]; rfl) _ c.prompted⟩,
    fun m r i => ⟨if T.slots / 2 ≤ i then 0 else i, by split <;> omega, ?_⟩, (k.flat_fills c.flat ⟨s, room, fits⟩).room⟩
  · simp only [behindJob]; rwa [show Further.placed T = _ from funext₂ fun _ _ => if_pos c.empty]
  · simp [behindJob, funext_iff, Papers.under, c.empty, Request.ownIn, Request.ownAt, Request.own, Ends.seated]
end Single

/-! ## Bits that aren't shown -/
variable {D : Ends.Model} (T X J D) in
structure Tells : Prop where
  (ok : X.toTelling.ok D J.b) (terms : D.toTerms = T.terms) (slots : T.slots = (if D.packed then D.spans else 1) * (D.cards * D.slots))
  (top : T.verdicts ≤ 2 ^ 120 ∧ X.top + 1 = T.terms.bits + T.terms.prompted.isSome.toNat)
  mute : ∀ m, (∀ q ∈ J.E m, q.1.kind = .data) ∧ ∀ r i l, J.M.own m r i "reveal" l = 0
variable {D : Ends.Model} (t : Tells T X J D)
include t
theorem Tells.place (x) : X.place x < wide D := Nat.lt_of_le_of_lt (min_le_right ..) (by rw [Says.wide, t.ok.2.2.2.1.1.1, t.terms, ← t.top.2]; omega)
theorem Tells.means (f : J.Means { T with verdicts := 2 ^ wide D } L N) (soon : Soon J.M J.E D J.b) : (J.told T X D).Means T L (X.upon T L N) :=
  ⟨(t.terms ▸ Telling.owes t.ok t.place (t.terms ▸ f.owes) ⟨t.slots, t.top.1⟩ (soon := soon) fun m =>
    ⟨fun k => let ⟨q, k, e⟩ := List.mem_map.1 k; absurd (e ▸ (t.mute m).1 q k :) nofun, (t.mute m).2⟩), fun w k => f.format w k.1, f.claim,
    fun w s => by simp only [upon, f.right, ← t.terms]; rfl, f.mode, fun w k => f.tidy w k.1⟩
theorem Tells.fills (f : J.Fills { T with verdicts := 2 ^ wide D } L N) (apart : X.apart D X.place J.b ∧ J.H.promised.only (X.spare D X.place))
    (few : 2 ^ (X.bits fun _ => false).length ≤ T.verdicts) (half : D.prompted.isSome → T.slots / 2 = D.cards * (D.slots / 2))
    (plain : J.met = (fun _ => True) ∧ J.kept = fun _ => True := by exact ⟨rfl, rfl⟩) : (J.told T X D).Fills T L N := by
  have := Telling.fulfils t.place ⟨t.slots, few⟩ t.mute t.ok apart.1 apart.2 (t.terms ▸ f.fulfils.toFulfils)
  rw [show X.shareAt D X.place = X.shownAt T from funext₂ fun _ _ => if_congr (t.terms ▸ and_congr_right fun y => by rw [half y]) rfl rfl, t.terms] at this
  exact { f with fulfils := show FulfilsIf J.met J.kept .. from plain.1 ▸ plain.2 ▸ fulfils_if this }
omit t
theorem Job.Fills.upon {U} (f : J.Fills U L N) : J.Fills U L (X.upon T L N) := { f with valid w k := f.valid w k.1, shaped s k := f.shaped s k.1 }
/-- Tests on the settings, for the way back. -/
def Spare (T : Papers) (X : Further) (J : Job) (D : Ends.Model) : Prop :=
  (X.apart D X.place J.b ∧ J.H.promised.only (X.spare D X.place)) ∧ 2 ^ (X.bits fun _ => false).length ≤ T.verdicts
namespace Single
variable (k : Single L S H) (top : T.verdicts ≤ 2 ^ 120 ∧ X.top + 1 = T.terms.bits + T.terms.prompted.isSome.toNat)
include k top
section
variable (c : flatSizes (full T) L = []) (pn : T.terms.prompted = none) (ok : X.toTelling.ok (S.at (unshared T L) T.terms.toManner) (flatJob T L S H).b)
include c pn ok
theorem told_flat : let D := S.at (unshared T L) T.terms.toManner; let J := flatJob T L S H; (J.told T X D).Means T L (X.meaning T L) ∧
    ((J.told T X D).Placed T L → Roomy T L (unshared T L) → Spare T X J D → (J.told T X D).Backed T L (X.meaning T L) P → X.FlatTotal T L P) := by
  intro D J; obtain ⟨⟨n, z, -⟩, -⟩ := flat_facts _ L c; obtain ⟨x, y, -⟩ := z.2.1 _ (model_mem _ L k.mem); have w := wide_of (D := D) pn y
  have t : Tells T X J D := ⟨ok, x, ((one_mul _).trans n).symm, top, fun _ => ⟨nofun, by simp [J, flatJob, Request.own]⟩⟩
  have f : (J.told T X D).Means T L (X.meaning T L) := t.means (by rw [w, base_none pn]; exact k.flat_means c) (.none pn)
  refine ⟨f, fun a r s b x => (a.total f (t.fills (Job.Fills.upon (by rw [w, base_none pn]; exact k.flat_fills c r)) s.1 s.2 (by simp [D, Model.at, pn])) b x).imp
    fun _ u => ⟨u.1, fun m r => (u.2.1 m r).trans (and_congr_right' List.forall_mem_map), fun m x _ _ => ⟨_, k.honests_eq .., ?_⟩⟩⟩
  rw [k.read, k.read]; exact (congrFun₂ (u.2.2 m x) _ _).trans (if_neg (by simp [pn]))
end
theorem told_packed (c : packedSizes (full T) L = []) (pn : T.terms.prompted = none) : let D := S.at (packedBatch T) T.terms.toManner; let J := packedJob T S H
    X.toTelling.ok D J.b → (J.told T X D).Means T L (X.meaning T L) ∧
    ((J.told T X D).Placed T L → Roomy T L (packedBatch T) → Spare T X J D → (J.told T X D).Backed T L (X.meaning T L) P → X.SharedTotal T L P) := by
  intro D J ok; obtain ⟨⟨sp, -, n, -, z, -⟩, -⟩ := packed_sizes _ L c; obtain ⟨x, y, -⟩ := z.2.1 _ (model_mem _ L k.mem); have w := wide_of (D := D) pn y
  have nz : T.spans ≠ 0 := by simp only at sp; omega
  have t : Tells T X J D := ⟨ok, x, n.symm.trans (mul_comm ..), top, fun m => ⟨by simp [J, packedJob, Batch.layout, packedBatch], fun r => by
    erw [own_old T nz]; simp [Request.ownAt, Request.own]⟩⟩
  have f : (J.told T X D).Means T L (X.meaning T L) := t.means (by rw [w, base_none pn]; exact k.packed_means c) (.none pn)
  refine ⟨f, fun a r s b x => (a.total f (t.fills (Job.Fills.upon (by rw [w, base_none pn]; exact k.packed_fills c r)) s.1 s.2 (by simp [D, Model.at, pn])) b x).imp
    fun _ u => ⟨u.1, fun m r => by erw [placed_eq nz]; exact u.2.1 m r, fun m x => ⟨_, ?_, by rw [k.read, k.read]; exact u.2.2 m x⟩⟩⟩
  erw [wholes_eq L nz]; exact List.getElem?_map.trans (congrArg _ (k.saids_eq ..))
theorem told_behind {n} (c : Classes T L S n) : let B := unshared T L; let D := S.at B T.terms.toManner; let J := behindJob T L S H n
    X.toTelling.ok D J.b → (J.told T X D).Means T L (X.meaning T L) ∧ ((J.told T X D).Placed T L → Roomy T L B → Spare T X J D →
      Eased T L S H n → (J.told T X D).Backed T L (X.meaning T L) P → X.SharedTotal T L P) := by
  intro B D J ok; obtain ⟨⟨n, z, -⟩, -⟩ := flat_facts _ L c.flat
  have t : Tells T X J D := ⟨ok, (z.2.1 _ (model_mem _ L k.mem)).1, ((one_mul _).trans n).symm, top, fun _ => ⟨nofun, by
    simp [J, behindJob, Papers.under, c.empty, Request.ownIn, Request.ownAt, Request.own]⟩⟩
  have f : (J.told T X D).Means T L (X.meaning T L) := t.means (k.behind_means c).1 (k.behind_means c).2
  refine ⟨f, fun a r s e b x => (a.total f (t.fills (k.behind_fills c r e) s.1 s.2 fun _ => (k.behind_own c).1) b x).imp
    fun _ u => ⟨u.1, u.2.1, fun m x => ⟨_, ?_, by rw [k.read, k.read]; exact u.2.2 m x⟩⟩⟩
  rw [Further.wholes, if_pos c.empty, k.branch, Bridge.pair, k.pair, Bridge.honests, Bridge.honesty, k.honesty, c.prompted]; rfl
end Single
end Readable.Roll
