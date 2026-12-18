-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The function of a class on requests of several chunks has the rules of its branch (KL.Reach.spread). -/
import Direct.MenuFunction
import Direct.MenuFarPlays
import Direct.MenuFarMoves
import Direct.MenuEndsFar
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model List Readable.Menu
open KL.Menu (Depth stream featuresOn)
open KL.Reach (Deal room renamed_off dealtName unserved)
/-- The family on the dealt rows. -/
def dealtFamily (G : KL.Menu.Family) : KL.Menu.Family := { G with
  tabs B i := (G.tabs B i).map (·.as Reach.renamed), rules B i := (G.rules B i).as Reach.renamed, promised B i := (G.promised B i).as Reach.renamed
  nowEx B i := (G.nowEx B i).as Reach.renamed, laterEx B i := (G.laterEx B i).as Reach.renamed, ownHead := G.ownHead.map fun h B => (h B).as Reach.renamed }
theorem hold_as {R : Rules} {g W} : (R.as g).Hold W ↔ R.Hold (W ∘ g) := forall₂_congr fun _ _ => Rules.at_as
theorem sums_congr {a b : Spec.Ex} {W} (h : a.val W = b.val W) (vs) : (a.sums vs).val W = (b.sums vs).val W := by
  induction vs with
  | nil => exact h
  | cons v vs ih => exact funext fun e => by simp only [Ex.sums, foldr_cons, Ex.val_sum] at ih ⊢; rw [ih]
variable [Setting] [β : Booked] [M : Outline] [Depth] {B : Batch} {G : KL.Menu.Family} {W : Spec.World} {e : Env} {i : ℕ}
theorem dealt_weight {k} : Reach.renamed ⟨.weight, i, k⟩ = ⟨.weight, i, k⟩ := renamed_off (.inl nofun)
theorem dealt_forms {v l} : (KL.Menu.formsOn v l (stream B i)).val W e = (KL.Menu.formsOn v l (stream B i)).val (W ∘ Reach.renamed) e := by
  rw [KL.Menu.formsOn, Ex.val_upTo, Ex.val_upTo]; exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (Look.dealt.form ..).symm
theorem dealt_switch : ((dealtFamily G).switch 0 "family").val W e = (G.switch 0 "family").val (W ∘ Reach.renamed) e := congrArg (W · _) dealt_weight.symm
theorem dealt_head : (KL.Menu.headOn B (dealtFamily G)).val W e = (KL.Menu.headOn B G).val (W ∘ Reach.renamed) e := by
  unfold KL.Menu.headOn dealtFamily; cases G.ownHead; exacts [dealt_forms, congrArg (_ * ·) (Ex.val_as ..)]
theorem dealt_features : (featuresOn B i (dealtFamily G)).val W e = (featuresOn B i G).val (W ∘ Reach.renamed) e := by
  unfold featuresOn dealtFamily; cases G.fixed; exacts [dealt_forms, by simp [← dealt_forms, dealt_weight]]
theorem dealt_cell {k} (h : k ≠ "embedded" ∧ k ≠ "dealt/embedded" := by decide) : Reach.renamed ⟨.cell, i, k⟩ = ⟨.cell, i, k⟩ := renamed_off (.inr h)
variable {H : Known} {x : Both}
theorem carried_dealt (keys : ∀ k ∈ G.keys, k ∉ embedKeys) : Carried .dealt B H G (dealtFamily G) dealtName :=
  ⟨fun _ _ _ _ => ⟨hold_as, hold_as.1⟩, fun _ _ t m => ⟨_, mem_map_of_mem m, ⟨rfl, rfl, fun _ => id⟩, fun e o => ⟨e, o, rfl, fun _ _ h => (Rules.at_as (R := t.own)).2 h⟩⟩,
    fun _ _ _ _ _ _ => ⟨Ex.val_as .., Ex.val_as ..⟩, ⟨Equiv.swap_apply_left .., fun n _ m => by
      rwa [show Look.dealt.name n = n from renamed_off (.inr (by simpa [embedKeys] using keys _ m))]⟩, rfl,
    fun _ _ _ _ => ⟨dealt_switch, dealt_head, fun _ => dealt_features⟩⟩
variable {I U : KL.Menu.Family} (off : ∀ e, (unserved.switch 0 "family").val (x.W ∘ Reach.renamed) e = 0)
include off
theorem dealt_by {f g} (h : ∀ G e, (f (dealtFamily G)).val x.W e = (g G).val (x.W ∘ Reach.renamed) e) (e) :
    (KL.Menu.byFamily [dealtFamily I, dealtFamily U] f).val x.W e = (KL.Menu.byFamily [I, U, unserved] g).val (x.W ∘ Reach.renamed) e := by
  simp only [KL.Menu.byFamily, map, Ex.val_total, Ex.val_mul, sum_cons, sum_nil, dealt_switch, h, off, zero_mul, add_zero]
/-- A family that is off adds nothing. -/
theorem middle_dealt : Middle B [dealtFamily I, dealtFamily U] x ↔ Middle B [I, U, unserved] (Look.dealt.both x) := by
  have a i := dealt_by off (I := I) (U := U) (f := (·.x.on (stream B i))) (g := (·.x.on (stream B i))) fun _ _ => (Look.dealt.form ..).symm
  have b i := dealt_by off (I := I) (U := U) fun G e => dealt_features (B := B) (i := i)
  have c := dealt_by off (I := I) (U := U) fun G e => dealt_head (B := B)
  have none i : (unserved.rules B i).Hold (x.W ∘ Reach.renamed) := fun _ _ => ⟨nofun, nofun, nofun⟩
  have bits i e : (stream B i).bits (x.W ∘ Reach.renamed) e = (stream B i).bits x.W e := Look.dealt.bits
  have stored k (h : k ≠ "embedded" ∧ k ≠ "dealt/embedded") i l : (x.W ∘ Reach.renamed) ⟨.cell, i, k⟩ l = x.W ⟨.cell, i, k⟩ l := congrArg (x.W · l) (dealt_cell h)
  have weight k i l : (x.W ∘ Reach.renamed) ⟨.weight, i, k⟩ l = x.W ⟨.weight, i, k⟩ l := congrArg (x.W · l) dealt_weight
  refine and_congr ?_ (forall₂_congr fun i _ => and_congr ?_ ?_)
  · simp only [KL.Menu.headRules, forall_mem_cons, Both.Zero, Ex.val_sub, Ex.val_mul, c, KL.Menu.headEx, KL.Menu.headInput, Ex.val_leaf, KL.Menu.Mask.on,
      KL.Menu.Mask.name, Look.dealt, weight, stored _ (by decide : "head/input" ≠ _ ∧ _), not_mem_nil, false_imp_iff, implies_true]
  · rw [x.hold_iff, (Look.dealt.both x).hold_iff]; cases i <;>
      simp only [KL.Menu.streamRules, forall_mem_cons, forall_mem_append, Both.Zero, Both.Bits, Ex.val_sub, Ex.val_mul, a, b, KL.Menu.x, KL.Menu.features,
        Ex.val_leaf, KL.Menu.Mask.on, KL.Menu.Mask.name, KL.Menu.word, Look.dealt, weight, stored _ (by decide : "stream/x" ≠ _ ∧ _),
        stored _ (by decide : "stream/features" ≠ _ ∧ _), Cell.val_number, bits, not_mem_nil, false_imp_iff, implies_true, if_true, Nat.succ_ne_zero, if_false]
  · simp only [forall_mem_cons, dealtFamily, hold_as, Look.dealt, none, true_and, not_mem_nil, false_imp_iff, implies_true]
omit off in
theorem pledged_dealt (h : Pledged B [I, U, unserved] (Look.dealt.both x)) : Pledged B [dealtFamily I, dealtFamily U] x := fun i le =>
  ⟨fun e o => by simpa [KL.Menu.Mask.on, KL.Menu.Mask.name, Look.dealt, dealt_weight, stream, Nemotron.cell, dealt_cell] using (h i le).1 e o,
    forall_mem_cons.2 ⟨hold_as.2 ((h i le).2 _ (.head _)), forall_mem_singleton.2 (hold_as.2 ((h i le).2 _ (.tail _ (.head _))))⟩⟩
omit off
theorem capped_dealt : ((KL.Menu.body [dealtFamily I, dealtFamily U]).cappedEx B i).val W = (((KL.Menu.body [I, U, unserved]).cappedEx B i).as Reach.renamed).val W :=
  funext fun e => by
    rw [Ex.val_as]; cases i <;> simp [KL.Menu.body, dealtFamily, Ex.val_as, show unserved.nowEx = fun _ _ => 0 from rfl, show unserved.laterEx = fun _ _ => 0 from rfl]
theorem AllBooked.dealt [Classy B] (h : AllBooked) : @AllBooked _ _ _ Look.dealt.booked :=
  @AllBooked.mk _ _ _ Look.dealt.booked (fun i l q m => ⟨id, dealt_weight.symm ▸ h.1 i l q m⟩) (fun i l q m => ⟨id, dealt_weight.symm ▸ h.2 i l q m⟩)
    (fun i l q m => ⟨id, dealt_weight.symm ▸ h.3 i l q m⟩) ⟨id, dealt_weight.symm ▸ h.4⟩ ⟨id, dealt_weight.symm ▸ h.5⟩ ⟨id, dealt_weight.symm ▸ h.6⟩
variable [N : Deal] {c : Ints.Cells}
omit [Setting] β M in
theorem keys_far : (fixedKinds.flatten :: [KL.Reach.ints c, KL.Reach.super].map (·.keys)).Pairwise List.Disjoint := by
  have a : (KL.Reach.ints c).keys = KL.Reach.Int.layerKeys := keys_plain rfl _
  have b : KL.Reach.super.keys = Super.Hybrid.Far.keys := (keys_plain rfl _).trans (keys_plain rfl _)
  simp only [map, a, b]; show List.Pairwise (fun u v : List String => ∀ k ∈ u, k ∉ v) _; decide +kernel
omit β M in
theorem lined_far (far : Depth.far) (none : Depth.kinds = []) {A} (e : KL.Reach.dealOf A = N) (q) :
    let S := (KL.Menu.lined ⟨some c⟩ Ends.oneSlot).at A q; let fs := KL.Reach.families c; let X := KL.Menu.body fs
    (S.body.data A = X.data room ++ KL.Reach.seating A ∧ S.body.tabs A = (X.tabs room).map (·.as Reach.renamed) ∧ ∀ w, S.body.Format w → X.Format w) ∧
    S.body.rules A = .all [((KL.Reach.thinned fs).rules room).as Reach.renamed, { zero := (KL.Reach.dealtOut A KL.Menu.channel ::
      KL.Reach.moved A KL.Reach.spreadName KL.Menu.headInput KL.Menu.inputs :: (range (KL.Menu.layers + 1)).map fun i =>
        KL.Reach.moved A (KL.Reach.viewName i) ⟨.cell, i, "stream/x"⟩ KL.Menu.channel) }] ∧
    (∀ i, S.body.cappedEx A i = KL.Reach.spreadOut A (((X.cappedEx room i).as Reach.renamed).to KL.Reach.aside)) ∧
    (S.body.outName = KL.Reach.spreadName ∧ S.body.probedName = KL.Reach.viewName) ∧
    (KL.Menu.linedHonest ⟨some c⟩).promised A = ((KL.Menu.honest fs).promised room).as Reach.renamed := by
  subst e; intro S fs X
  obtain ⟨rules, tabs, promised⟩ := lined_uncut (D := ⟨some c⟩) none q A
  have laced : KL.Menu.laced ⟨some c⟩ = KL.Reach.spread _ fun N => KL.Reach.thinned (@KL.Reach.families _ c N) := KL.Menu.laced_far far
  have two : KL.Menu.families ⟨some c⟩ = @KL.Reach.families _ c ⟨2⟩ := if_pos far
  refine ⟨⟨congrArg (Body.data · A) laced, tabs.trans (congrArg (Body.tabs · A) laced), fun w h => (@KL.Reach.out_alike _ c (KL.Reach.dealOf A)).2 ▸ two ▸ h.1⟩,
    rules.trans (congrArg (Body.rules · A) laced), fun i => (congrArg (Cut.lean · _) (cutting_none none)).trans (congrArg (Body.cappedEx · A i) laced),
    ⟨congrArg Body.outName laced, congrArg Body.probedName laced⟩, promised.trans (congrFun (if_pos far) A)⟩
attribute [local instance] classReach superBounds
variable [Classy room] [Orderly] [Fact Sane]
/-- What the layers know, in their world. -/
def knownDealt (c : Ints.Cells) : Known := fun y => Based ((KL.Menu.body (KL.Reach.families c)).data room) y.W ∧ PlainWording y ∧
  (KL.Menu.body (KL.Reach.families c)).Format y.W.weights
theorem schedules_far {I U} {Y : Ending} {more E Q G T oracles promised} : let S := Y.S; let A := S.toBatch; let b := widened' S.branch more; let H := knownOf b
    let fs := [KL.Reach.ints c, KL.Reach.super, unserved]
    @Plays' _ Look.dealt.booked _ room _ _ I (KL.Reach.ints c) 0 (knownDealt c) headByte ∧
      @Plays' _ Look.dealt.booked _ room _ _ U KL.Reach.super 1 (knownDealt c) headByte → KL.Reach.families c = fs →
    KL.Menu.apart fs → (∀ x, H x → PlainWording x ∧ knownDealt c (Look.dealt.both x)) → layers = KL.Menu.layers → Y.source = dealtName →
    Ended E Q room Y H G T headByte ((KL.Menu.body [dealtFamily (KL.Reach.ints c), dealtFamily KL.Reach.super]).cappedEx room) →
    (∀ x, (∀ e, (KL.Menu.word 0 "mask/wide/family").val x.W e = 0) → Y.refusal x) →
    (∀ x : Both, (S.body.rules A).Hold x.W ↔ ((KL.Reach.thinned fs).rules room).Hold (x.W ∘ Reach.renamed) ∧ Y.back x ∧ Y.there x ∧ ∀ i ≤ layers, Y.view i x) →
    S.body.tabs A = ((KL.Menu.body fs).tabs room).map (·.as Reach.renamed) → promised = ((KL.Menu.honest fs).promised room).as Reach.renamed → Coherent b.data →
    (∀ W, Booked.worded W → HasWording wordOf W.weights ∧ b.Format W.weights) →
    ClassSchedulesBy G T b promised (Menu.schedule.V [I, U] Q E oracles) := by
  rintro S A b H fs ⟨i, u⟩ fam apart known deep source ends refusal rules tabs rfl data worded
  have keys := keys_far (c := c); have far G (m : G ∈ [KL.Reach.ints c, KL.Reach.super]) k (j : k ∈ G.keys) (o : k ∈ embedKeys) :=
    (pairwise_cons.1 keys).1 _ (mem_map_of_mem m) (mem_flatten.2 ⟨_, .tail _ (.head _), o⟩) j
  have format x h := fam ▸ (known x h).2.2.2
  have off (x : Both) h (e : Env) : (unserved.switch 0 "family").val (x.W ∘ Reach.renamed) e = 0 := KL.Reach.off ((format x h).2 _ (.tail _ (.tail _ (.head _))))
  have sub G (g : G ∈ [dealtFamily (KL.Reach.ints c), dealtFamily KL.Reach.super]) j (le : j ≤ layers) a (t : a ∈ G.tabs room j) : a ∈ S.body.tabs A := by
    rw [tabs]
    obtain ⟨F, f, rfl⟩ : ∃ F ∈ fs, G = dealtFamily F := by simp only [mem_cons, not_mem_nil, or_false] at g; rcases g with rfl | rfl <;> exact ⟨_, by simp [fs], rfl⟩
    obtain ⟨t, m, rfl⟩ := mem_map.1 t
    exact mem_map_of_mem (mem_flatMap.2 ⟨j, mem_range.2 (Nat.lt_succ_of_le (deep ▸ le)), mem_flatMap.2 ⟨F, f, m⟩⟩)
  obtain ⟨Z, cast⟩ := Cast.of (families := [I, U]) (fs := [dealtFamily (KL.Reach.ints c), dealtFamily KL.Reach.super]) (tabs := S.branch.tabs) (by simp) rfl
    (by rintro (_ | _ | k) _ _ ⟨⟩ ⟨⟩; exacts [i.look (carried_dealt (far _ (.head _))) fun x h => (known x h).2,
      u.look (carried_dealt (far _ (.tail _ (.head _)))) fun x h => (known x h).2]) keys (fun G g j le _ t => mem_append_left _ (sub G g j le _ t)) (fun x h => (known x h).1) deep
  exact classSchedulesBy (source ▸ cast) ends ⟨rfl, rfl⟩ (subset_append_right ..) (knownOf_base data)
      (fun x a b => ⟨a, worded _ b⟩) (fun x h a m => (rules x).2 ⟨(middle_iff (x := Look.dealt.both x)).2 ⟨(middle_dealt (off x h)).1 a, fun z m =>
        both_zero apart (format x h) z (mem_of_mem_filter m)⟩, m⟩) fun x h a p => have r := (rules x).1 a
      ⟨⟨(middle_dealt (off x h)).2 ((middle_iff (x := Look.dealt.both x)).1 r.1).1, pledged_dealt (.of (hold_as (g := Reach.renamed).1 p))⟩, r.2,
        refusal x fun e => (congrArg (x.W · _) dealt_weight.symm).trans (off x h e)⟩
variable {more : Data} [Worded'] [Dealing] [T : ClassSuits ⟨some c⟩ farBatch]
local notation "𝕊" => classEnds (Llama.Dial.mk (some c)) farBatch
local notation "𝕓" => widened' (Ends.Model.branch 𝕊) more
/-- **Requests of several chunks.** -/
theorem far_function (far : Depth.far) (made : Depth.ints ∧ Depth.super ∧ Depth.kinds = []) (checked : KL.Reach.checked c)
    (whole : KL.Reach.whole farBatch ∧ KL.Reach.dealOf farBatch = N) (seats : KL.Menu.seats room) (booked : AllBooked) (data : Coherent (𝕓).data)
    (worded : ∀ W, Booked.worded W → HasWording wordOf W.weights ∧ (𝕓).Format W.weights) (ok : (𝕊).ok)
    (plain : M.unshown = [] ∧ M.terms.prompted = none) (guarded : @Guarded _ Far.spread) :
    Makes (Far.function.V c) fun z => (SpreadOn (M := Far.spread) 𝕊 z.2.2.1 ∧
      Hears (M := Far.spread) z.2.2.1 (·.Good (M := Far.spread) []) (·.True (M := Far.spread) [])) ∧ ∀ oracles,
      ClassSchedulesBy (·.Good (M := Far.spread) []) (·.True (M := Far.spread) []) 𝕓 ((KL.Menu.linedHonest ⟨some c⟩).promised farBatch)
        (Menu.schedule.V z.1 z.2.2.1 z.2.1 oracles) := by
  have : Fact Deal.ok := ⟨(of_decide_eq_true checked).1.1⟩
  have fam : KL.Reach.families c = [KL.Reach.ints c, KL.Reach.super, unserved] := by simp [KL.Reach.families, made]
  obtain ⟨⟨body, tabs, format⟩, rules, capped, names, promised⟩ := lined_far (c := c) far made.2.2 whole.2 M.terms.toManner
  have base x (h : knownOf 𝕓 x) := h.1.mono (subset_append_left ..)
  have known x (h : knownOf 𝕓 x) : PlainWording x ∧ knownDealt c (Look.dealt.both x) :=
    have w : (Look.dealt.both x).W.weights = x.W.weights := KL.Reach.weights_renamed
    ⟨.of h.2.1, KL.Reach.based_renamed (of_decide_eq_true checked).2.2.2.2 (body ▸ (base x h).mono (subset_append_left ..)), .of (w ▸ h.2.1),
      w ▸ format _ h.2.2.1⟩
  unfold Far.function.V
  refine Makes.require.bind fun _ p => ?_
  obtain ⟨-, four, shut, -⟩ := of_decide_eq_true p; have := onCards_far (D := ⟨some c⟩) shut
  have s : @FarScene _ Look.dealt.booked _ _ _ c (knownDealt c) := @FarScene.mk _ Look.dealt.booked _ _ _ _ _ far
    ⟨T.parted, made.1, made.2.1, made.2.2, T.blocks⟩ checked ⟨T.layers, four⟩ booked.dealt (fun _ h => h.2.1) (fun _ h => h.2.2) fun _ h => h.1
  refine (makes_common (L := fun _ _ _ => False) (seated'_alone rfl) seats).bind fun C ⟨a, k⟩ => (@FarScene.plays _ Look.dealt.booked _ _ _ _ _ _ _ _ _ _ s a k).bind
    fun ps ⟨i, u⟩ => i.bind fun _ i => i.bind fun I i => u.bind fun _ u => u.bind fun _ u => u.bind fun U u => ?_
  have hears {Q} (q : SpreadOn (M := Far.spread) 𝕊 Q) : Hears (M := Far.spread) Q (·.Good (M := Far.spread) []) (·.True (M := Far.spread) []) :=
    (SpreadOn.axes (M := Far.spread) q).1 ▸ Seating.Whole.hears (M := Far.spread) (SpreadOn.whole (M := Far.spread) q)
  by_cases m : @Mannered Far.spread; swap
  · exact Makes.bind (Q := fun E => E.outline = Far.spread) (makes_deals.bind fun _ _ => makes_view.bind fun _ _ => .pure rfl) fun E e =>
      (makes_spread (M := Far.spread) (E := 𝕊)).bind fun Q q => .pure ⟨⟨q, hears q⟩, fun _ => .unmannered (e ▸ m)⟩
  refine (makes_farEnds (S := 𝕊) (H := knownOf 𝕓)
    (capped := (KL.Menu.body [dealtFamily (KL.Reach.ints c), dealtFamily KL.Reach.super]).cappedEx room) whole names fun x h =>
      ⟨(body ▸ (base x h).mono (subset_append_left ..) :).mono (subset_append_right ..), (known x h).1, fun j _ e _ => ?_⟩).bind
    fun E ⟨⟨_, _, _, _, _, e⟩, moves⟩ => (makes_spread (M := Far.spread) (E := 𝕊)).bind fun Q q => .pure ⟨⟨q, hears q⟩, fun oracles => ?_⟩
  · refine Eq.trans (congrFun (sums_congr (funext fun e => congrArg (_ * ·) ?_) _) e) (congrArg (·.val x.W e) (capped j)).symm
    rw [KL.Reach.val_to KL.Reach.aside_is.1 KL.Reach.aside_is.2.1, KL.Reach.val_to KL.Reach.aside_is.1 KL.Reach.aside_is.2.1, capped_dealt, ← fam]
  subst e
  refine schedules_far ⟨i, u⟩ fam (fam ▸ (of_decide_eq_true checked).2.2.2.1) known T.layers rfl (ended_far far ⟨booked.4, booked.5, booked.6⟩ shut q plain ok
    (fun x h => ⟨(base x h).mono (subset_append_right ..), (known x h).1.number (key := "gain") (by simp [modelNumbers])⟩) moves) (fun x z e _ => by simp [z]) (fun x => ?_)
    (fam ▸ tabs) (fam ▸ promised) data worded
  refine (congrArg (·.Hold x.W) rules).to_iff.trans ?_
  simp only [hold_all, forall_mem_cons, hold_as, x.hold_iff { zero := _ }, forall_mem_map, mem_range, not_mem_nil, false_imp_iff, implies_true,
    and_true, ← fam, T.layers, ← Nat.lt_succ_iff]
  rfl
end Readable.Direct
