-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The proof of a batch is sound. -/
import Direct.BatchStages
import Direct.BatchWeights
import Direct.OutputWhole
import Direct.Frame
import Direct.GroundEnd
import Direct.Played
import Direct.Rerun
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model Stand List
attribute [local instance] strictWalk books
variable [Setting] {all : List Holder} {own : String → Own} {b : Branch} {w g : Tensors}
/-- Arrays like those of a holder, whose checks pass. -/
def Accepting (all : List Holder) (own : String → Own) (S : Holder → Prop) (a : Arrays) : Prop := ∃ h ∈ all, ∃ h', S h' ∧
  (h'.arrays own = h.arrays own ∧ h' 0 = h 0) ∧ ∀ name, 0 < (own name).number → ∀ l, InBox l (own name).shape → a name l = h.arrays own name l
/-- m runs from the start of all layers over the stacks, and what it leaves gives P. -/
def ProvesStages (m : FV (List OwnCheck.V)) (stack : Array Stack.V) (P : List OwnCheck.V → Prop) (base := 0) : Prop :=
  ∀ least spare widest lastMasks μ i o s, o.Fine μ s → IFine i μ o s → o.stack = stack → base ≤ s.count →
  Goes m (Descent.start.V least) ({ Stages.start.V spare with widest, lastMasks }, (All.start spare i o s).2) fun cs d w => ∃ μ' Ω',
    w.2.o.stack.map (fun z => (z.oracle, z.width, z.limbs)) = stack.map (fun z => (z.oracle, z.width, z.limbs)) ∧ w.2.Fine μ' Ω' ∧ (Descent.empty.V d → Stages.empty.V w.1 → w.2.Holds μ' Ω' 0 → P cs)
/-- From the first stage to the end. -/
theorem goes_plans [M : Outline] [Booked] {Q promised G T r n l plans first hashed θ w₀ g₀ θ₀ f Ω H A d v ways} {X : Course}
    [Fact (KeepsValue ways)]
    (R : Renders b promised G T r n l plans) (hears : Hears Q G T) (c : Coherent b.data) (one : ∀ q ∈ b.tabs, q.One b.data b.Format)
    (cards : M.cards = cardCount) (paging : Paging) (far : Distant) (few : all.length ≤ requests.V Q * (42 + verdicts)) (k₀ : Lodged r first w₀ g₀ θ₀)
    (k : X.One → b.Format w ∧ Lodged r first w g θ) (order : inOrder first hashed (plans.map Planned.numbers.V)) : let ys := closings plans
    (X.Ref = fun Ω => reference ys (rooted ys θ Ω)) → ((∀ i < first, i ≺ X.γ.base) ∧ ∀ y ∈ ys, y.id ≺ X.γ.base) → UnderRoots ys hashed H →
    (∀ (p : (Planned.V × List ℕ) × ℕ) {Ω H K A d w P}, X.Rest Ω H K A d w → (∀ w, X.Rest Ω H K A d w →
      Goes (Planned.run.V Q p.1.1 (p.2 = plans.length) (fun i => i < first ∨ i ∈ p.1.2) own ways) d w P) → Goes (f p) d w P) →
    (∀ n, (d.commitments n).isSome → n < first) → X.Rest Ω H (· < first) A d v →
    Goes (((plans.zip (staying hashed (plans.map Planned.numbers.V))).zipIdx 1).flatMapM f >>= fun cs =>
      endBatch.V (plans.flatMap (·.outputs)) (StateT.lift lastRiders.V) >>= fun _ => pure cs) d v fun cs d v => ∃ μ' Ω',
      X.w.2.unsigned.Past X.γ.μ X.γ.Ω μ' Ω' v.2 ∧ v.2.Fine μ' Ω' ∧ (Descent.empty.V d → Stages.empty.V v.1 → v.2.Holds μ' Ω' 0 → X.One →
        ServesBranch b w g (Accepting all own fun h => ∀ c ∈ cs, Passes (own "verdict") c h)) := by
  intro ys ref base under lead held rest
  obtain ⟨nodup, good, due, outs⟩ := R.good c k₀
  have tables : Tables first ys := .of_order order nodup good
  have low Ω i (h : i < first) : X.Ref Ω i = θ i := ref ▸ (tables.low h).trans (rooted_low tables h)
  have ready : StagesReady Q own θ first ys X plans := ⟨tables, .refl _, ref, base, cards, paging, R.roots,
    fun x m a k => due a (mem_flatMap.2 ⟨x, m, k⟩), fun o m f => (hears o own (outs o m) f).1, fun f Ω all s i y m z θ' η =>
      ref ▸ R.forced c (R.holding (k f).2 fun _ => rooted_low tables) one (k f).1 tables s i m z⟩
  refine (goes_loop far few lead ready order rest under (fun _ _ _ i h => (low _ i h).trans (low _ i h).symm) held).then fun cs d w ⟨Ω, H, K, _, rest⟩ => ?_
  unfold endBatch.V
  refine .bind ((rest.ending far).then fun _ _ _ h => h.then fun _ _ _ h => h.then fun _ _ _ ⟨μ', Ω', later, f, a⟩ => .require fun _ =>
    .pure ⟨μ', Ω', later, f, fun x y z format => ?_⟩)
  obtain ⟨-, facts⟩ := a x y z format
  refine (R.serves c (R.holding (k format).2 (low Ω)) fun x m => (facts x m).2).mono fun own' ⟨h, m, h', pass, ⟨e, e'⟩, like⟩ o p => ?_
  obtain ⟨x, q, p'⟩ := mem_flatMap.1 p; obtain ⟨⟨g, fits⟩, told⟩ := (facts x q).1 o p'
  obtain ⟨-, -, shape, pos, parts⟩ := of_decide_eq_true fits
  refine ((hears o own (outs o p) fits).2 ..).1 ((told h m h' e e' pass).congr g (fun _ _ _ _ => rfl)
    (fun i lt => like _ pos _ (shape ▸ .cons (lt.trans_le g.room) .nil)) fun q m l box => ?_)
  obtain ⟨-, shape, pos⟩ := of_decide_eq_true (all_eq_true.1 parts q m); exact like _ pos l (shape ▸ box)
section
variable [M : Model] {Q : Seating.V} {promised G T schedule} {u v : Values} {stack : Array Stack.V}
theorem filed_nil {n} : Filed [] [] ⟨[], #[], [], [], []⟩ n := by constructor <;> simp
theorem largest_lt {oracles r n} (h : Filed stock oracles r n) : largest oracles < n := by
  obtain _ | ⟨o, l⟩ := oracles; · simpa using h.ids.2.1
  exact h.ids.2.2 _ (max?_mem (xs := o :: l) (max?_cons'.trans (by simp [largest])))
theorem proves_stages (S : SchedulesBy b promised G T schedule) (hears : Hears Q G T) (c : Coherent b.data)
    (one : ∀ q ∈ b.tabs, q.One b.data b.Format) (cards : M.cards = cardCount) (paging : Paging) (far : Distant)
    (few : all.length ≤ requests.V Q * (42 + verdicts)) (bare : ∀ y ∈ stock.flatten, Bare (y.rows ++ y.columns))
    (lodged : ∀ oracles r n θ, Filed stock oracles r n → Stocks oracles θ u v → Lodged r (largest oracles + 1) w g θ)
    (serving : ∀ i : ℕ, ∀ q ∈ (stock.zip (modelLayout.V ++ [guardLayout.V]))[i]?, ∀ μ Ω (x : Low), x.o.stack = stack →
      Serves' (stocked u v i) (.inl (q.2, q.1)) μ Ω x) :
    ProvesStages (stages.V Q schedule own) stack fun cs => b.Format w → ServesBranch b w g (Accepting all own fun h => ∀ c ∈ cs, Passes (own "verdict") c h) := by
  intro least spare widest lastMasks μ i o s fine index st _
  unfold stages.V
  have plan := ((gives_filed (width := 512) bare (filed_nil (n := s.count))).bind fun y n _ f => (S y.2 n f.plain (f.shaped bare)
    fun a m i k => f.ids.2.2 i (f.reads a m i k)).bind fun z n' le ⟨l, steps, R⟩ => Gives.pure (a := ((y.1, z.1), z.2))
      (Q := fun (x : (List ℕ × List Planned.V) × Relation.V) n' => ∃ r n l r',
         n ≤ n' ∧ Filed stock x.1.1 r n ∧ Steps r n l r' n' ∧ Renders b promised G T r n l x.1.2) ⟨_, _, l, _, le, f, steps, R⟩)
  refine .bind (.lift (wp_fromP (wp_map (plan.wp ?_))))
  rintro ⟨⟨oracles, plans⟩, _⟩ n' le ⟨r, n, l, r', le', filed, steps, R⟩
  refine .bind (.require fun order => .bind (.lift (wp_fromP (wp_ghost ?_))))
  let first := largest oracles + 1; let θ (o) := stocked u v (oracles.idxOf o); let ys := closings plans
  let Ref Ω := reference ys (rooted ys θ Ω)
  have k := lodged _ _ _ θ filed (stocks filed.ids.1); obtain ⟨nodup, good, due, outs⟩ := R.good c k
  have tables : Tables first ys := .of_order order nodup good
  have low Ω i (h : i < first) : Ref Ω i = θ i := (tables.low h).trans (rooted_low tables h)
  have lt o (m : o ∈ oracles) : o < first := Nat.lt_succ_of_le (Ring.le_largest m)
  have room : first ≤ n' := le_trans (largest_lt filed) le'
  have more := fine_gains fine (fine.state.1.more le)
  let X : Course := ⟨.first μ default (Ref default) n', ({ Stages.start.V spare with widest, lastMasks }, (All.start spare i o { s with count := n' }).2),
    Ref, b.Format w⟩
  have rest : X.Rest default [] (· < first) _ (Descent.start.V least) X.w := .start
    { Ghost.fine_first (spare := spare) more.1 (index_stable index more.2.keeps rfl).1 le_rfl with } trivial ⟨rfl, rfl, rfl, fun _ => rfl⟩
    (fun i h => ⟨h.trans_le room, rfl⟩) (stands_start (I := fun _ _ _ => True) (w := X.w) (r := 0) trivial).1 ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  let I (d : Descent.V) w := (∀ n, (d.commitments n).isSome → n < first) ∧ X.Rest default [] (· < first) (X.γ.Holds X.w 0) d w
  refine (Goes.forIn (d := Descent.start.V least) (Q := fun _ => I) (fun _ _ => I) ⟨fun _ k => absurd k Bool.false_ne_true, rest⟩ ?_ fun _ _ _ => id).then fun _ d w ⟨held, rest⟩ => ?_
  · rintro done ⟨j, q⟩ _ _ d w e ⟨a, h⟩
    obtain ⟨p, p'⟩ := getElem?_zip_eq_some.1 (show _ = some (j, q) from (congrArg (·[done.length]?) e).trans (by simp))
    have m := lt j (mem_of_getElem? p)
    refine (h.registerRows m ((show X.Ref default j = _ from (low _ j m).trans (stocks filed.ids.1 _ j p)).symm ▸
      serving _ q p' _ _ _ st)).then fun _ _ _ ⟨e, h⟩ => .pure ⟨fun n k => ?_, h⟩
    by_cases z : n = j; exacts [z ▸ m, a n (by simpa [e, z] using k)]
  exact (goes_plans (X := X) R hears c one cards paging far few k (⟨·, k⟩) order rfl ⟨fun _ i => i.trans_le room, R.below steps⟩ nofun (fun _ _ _ _ _ _ _ _ h k => k _ h) held rest).mono
    fun _ _ _ ⟨μ', Ω', ⟨_, later, _⟩, f⟩ => ⟨μ', Ω', st ▸ later.stack, f⟩
end
def _root_.Readable.Frame.stacked (f : Frame) (word width t : ℕ) (limbs := 1) : Stack.V := { (default : Stack.V) with width, limbs, oracle := f.oracle word t }
def _root_.Readable.Frame.Good (f : Frame) (word : ℕ) : Prop := ∀ row < f.cards * f.rows.sum, (f.oracle word 0).Good row
def named [Outline] (Q : Seating.V) (name : String) : Own := ((ownArrays.V Q).lookup name).get!
variable [Outline] {f f' : Frame} {width width' limbs file : ℕ} {index seating stages} {Seated : Seating.V → Prop} {P : Seating.V → List OwnCheck.V → Prop}
  (p : 0 < cardCount ∧ Setting.parameters.folds ∈ [1, 2])
abbrev BatchDone (f f' : Frame) (Seated : Seating.V → Prop) (P : Seating.V → List OwnCheck.V → Prop) (y : List Own × List OwnCheck.V) : Prop :=
  (f.Good 1 ∧ f'.Good 8) ∧ ∃ Q, Seated Q ∧ P Q y.2 ∧ y.1 = (ownArrays.V Q).map (·.2)
theorem sound_checked {m} (h : wp m .start fun y _ => BatchDone f f' Seated P y) : ((checkedByReaders.V m).tree fun _ => []).Sound
      fun _ S => (f.Good 1 ∧ f'.Good 8) ∧ ∃ Q cs, Seated Q ∧ P Q cs ∧ ∀ h, S h → ∀ c ∈ cs, Passes ((ownArrays.V Q).map (·.2)).getLast! c h :=
  h _ _ fun y s ⟨good, Q, a, b, e⟩ => sound_checkReaders fun _ => @holds_ite _ strict _ _ _ (_) fun _ => @if_pos _ (_) ⟨good, Q, _, a, b, fun h k => e ▸ k.2.1⟩ ..
theorem wp_wordsEnding {β μ o s i words Q} {k : Unit → StateT IndexState.V OV β} (fine : o.Fine μ s) (laid : IFine i μ o s)
    (has : ∀ q ∈ words, HasWords o q.2 q.1) (h : ∀ p, Indexing μ i o s 0 → RowsRight μ o → wp (k ()) p Q) :
    wp (delegate.V file words >>= fun _ => StateT.lift openAll.V >>= k) (i, o, s) Q :=
  wp_then (wp_delegate fine laid.2 0 has) fun _ ⟨_, _, _⟩ ⟨_, l, f, _, e⟩ => wp_bind (wp_lift (wp_mono (wp_openAll f) fun _ _ u =>
    h _ (e u.1) (.back fine l u.2)))
def _root_.Readable.Frame.Piled (f : Frame) (word width : ℕ) (z : Stack.V) : Prop := z.New ∧ ∃ t, z = f.stacked word width t
include p in
theorem wp_proveBatch {s base words first second} (a : wp first s fun z s' => s' = s ∧ f.Piled 1 width z)
    (a' : wp second s fun z s' => s' = s ∧ f'.Piled 8 width' z) (calm : s.pending = []) (start : wp index s fun y s' => base ≤ s'.count ∧
      Gains s s' 0 ∧ y.1.New ∧ (∀ s, y.2.Fine s) ∧ ∀ o : Oracles.V, o.stack[2]? = some y.1 → y.2.Laid o)
    (seat : Makes seating Seated) (proves : ∀ Q, Seated Q → ∀ t t' z,
      ProvesStages (stages Q (named Q)) #[f.stacked 1 width t limbs, f'.stacked 8 width' t', z] (P Q) base)
    (has : ∀ q ∈ words, ∀ (o : Oracles.V) t, (∃ z ∈ o.stack[0]?, z.oracle = f.oracle 1 t ∧ z.limbs = limbs) → HasWords o q.2 q.1)
    (cut : limbs = 1 ∨ cardCount * limbs * width ∣ f.length := by exact .inl rfl) :
    wp (proveBatch.V first second index seating stages file words limbs) s fun y _ => BatchDone f f' Seated P y := by
  unfold proveBatch.V
  refine wp_then a ?_; rintro _ _ ⟨rfl, new, t, rfl⟩
  replace new : (f.stacked 1 width t limbs).New := cut.elim (by rintro rfl; exact new) fun cut => ⟨fun μ x s => { new.1 μ x s with
    oracle r := ((new.1 μ x s).oracle r).imp_right (.imp_right (.imp_left fun _ => cut)), live _ := by simp [Frame.stacked, default, Stack.blank.V] }, rfl, rfl⟩
  refine wp_then a' ?_; rintro _ _ ⟨rfl, new', t', rfl⟩
  refine wp_then start fun ⟨z, i⟩ s ⟨room, gains, new'', held, laid⟩ => wp_bind ((seat _).wp fun Q n le seated => wp_run' (wp_run' (wp_bind ?_)))
  refine wp_toDelegation (wp_mono (proves Q seated t t' z _ _ _ _ 0 i (Oracles.start.V _) _ (fine_start ⟨(gains.fine.more le).fine, gains.pending.trans calm⟩ p
    (by simpa using ⟨new, new', new''⟩)) ⟨held _, laid _ rfl⟩ rfl (room.trans le)) fun y w ⟨μ, Ω, stack, low, holds⟩ e e' =>
      wp_wordsEnding low.o low.i (fun q m => has q m _ t ?_) fun _ h right => ?_)
  · have := congrArg (·[0]?) stack; simp only [Array.getElem?_map] at this
    obtain ⟨y, u, e⟩ := Option.map_eq_some_iff.1 this; exact ⟨y, u, congrArg (·.1) e, congrArg (·.2.2) e⟩
  replace stack := congrArg (·.map (·.1)) stack
  have good x (m : x ∈ #[f.oracle 1 t, f'.oracle 8 t', z.oracle]) : ∀ row < x.rows, x.Good row := by
    obtain ⟨y, k, rfl⟩ := Array.mem_map.1 (show x ∈ w.2.o.stack.map (·.oracle) by
      simp only [Array.map_map, Function.comp_def] at stack; simpa [stack, Frame.stacked] using m); exact fun row lt => (right y k row lt).1
  exact wp_pure ⟨⟨good (f.oracle 1 t) (by simp), good (f'.oracle 8 t') (by simp)⟩, Q, seated, holds e e'.1 ((Low.holds_empty e'.2.1 e'.2.2).2 h), rfl⟩
theorem fine_first : State.start.Fine := fun _ => ⟨⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩, fun h => (h rfl).elim⟩
/-- **The batch**: both words are good, and the stages' result holds of checks that the readers pass. -/
theorem sound_batch (cut : limbs = 1 ∨ cardCount * limbs * width ∣ f.length) (a : f.Parted 1) (a' : f'.Parted 8) (start : StartsIndex index) (p : 0 < cardCount ∧ Setting.parameters.folds ∈ [1, 2])
    (seat : Makes seating Seated) (proves : ∀ Q, Seated Q → ∀ t t' z,
      ProvesStages (stages Q (named Q)) #[f.stacked 1 width t limbs, f'.stacked 8 width' t', z] (P Q)) :
    ((checkedByReaders.V (proveBatch.V (f.stackV 1 width) (f'.stackV 8 width') index seating stages file none limbs)).tree fun _ => []).Sound
      fun _ S => (f.Good 1 ∧ f'.Good 8) ∧ ∃ Q cs, Seated Q ∧ P Q cs ∧ ∀ h, S h → ∀ c ∈ cs, Passes ((ownArrays.V Q).map (·.2)).getLast! c h :=
  sound_checked (wp_proveBatch p (wp_stackV a) (wp_stackV a') rfl (wp_mono (start _ fine_first) fun _ _ => (⟨zero_le, ·⟩)) seat proves nofun cut)
end Readable.Direct
