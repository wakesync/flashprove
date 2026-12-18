-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One key of the function with all kinds in bf16. -/
import Mixed.HonestBatch
import Mixed.Once
import Mixed.DoorKey
import Floats.Key
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Direct.Once Roll Model Bfloat
namespace Mixed
variable [M : Mixed]
/-- Tests on sizes. -/
def fitting : Bool := (Bfloat.fits kinds more oracles ∧ guardFits) ∧ 2 ^ 15 ∣ M.rowLength ∧ supported ∧
  Dy.batch.longest = M.spans ∧ M.unshown = [] ∧ volume mark = max M.spans 32
theorem even (h : supported) : Even := by
  obtain ⟨a, b, -, c, d, e⟩ := of_decide_eq_true h; exact ⟨⟨a, by simpa using b⟩, ⟨c, d⟩, by simpa using e⟩
section
variable (s : Suited) (long : 2 ^ 15 ∣ M.rowLength) {file : ℕ}
include s long
theorem proves (rows : (stackFrame oracles).rows.sum ≠ 0) : ProvesOnce (modelProof file) (stackFrame oracles) (blend.Format <| weightsIn ·) :=
  once_proves (Y := blend.toWhole) s.fit.1 s.even.1.1 (congrArg (·.vocabulary) s.terms) long rows
theorem proved {x} (of : x.IsHybrid M) : OnceProved (modelProof x.modelFile) (.commit x false) (stackFrame oracles) (blend.Format <| weightsIn ·) :=
  once_proved (Y := blend.toWhole) s.fit.1 s.even.1.1 (congrArg (·.vocabulary) s.terms) long of
end
theorem stock_cases {q} (m : q ∈ stock) : q.1 ≠ [] ∧ (q.2.stack = 0 ∨ q.2.stack = 1) := by
  obtain rfl | m := List.mem_cons.1 m; · exact ⟨nofun, .inr rfl⟩
  obtain ⟨a, b⟩ := List.of_mem_zip m; refine ⟨?_, .inl (layout_stack _ b)⟩
  simp only [oracles, Bfloat.oracles, List.map_cons, List.map_append, List.map_map, List.cons_append, List.mem_append, List.mem_cons, List.mem_map,
    List.mem_eraseDups, List.not_mem_nil, or_false, List.map_nil] at a
  obtain e | e | ⟨_, ⟨y, u, rfl⟩, e⟩ | e := a; iterate 2 exact e ▸ List.cons_ne_nil _ _
  exacts [e ▸ List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨u, by simp⟩)), by simp [e]]
section
variable [Setting] [Unclassed] (eight : M.cards = 8) (cards : cardCount = 8)
include eight cards
theorem stock_serves {u v t t' z} (a : ∀ a t, stackRows ((stackFrame oracles).copy.stacked 1 a t) = u)
    (b : ∀ a t, stackRows (guardFrame.copy.stacked 8 a t) = v) : ∀ q ∈ stock, ∀ μ Ω (x : Low),
      x.o.stack = #[(stackFrame oracles).copy.stacked 1 1024 t 4, guardFrame.copy.stacked 8 guardWidth t', z] →
      Serves' (Bfloat.stocked u v q) (.inl (q.2.plain, q.1)) μ Ω x := fun q m μ Ω x st => by
  obtain ⟨some, e⟩ := stock_cases m; have := serving_cutOff some (μ := μ) (Ω := Ω) (u := x)
  rw [← a 1024 t, ← b guardWidth t']
  obtain e | e := e <;> simp only [st, e, stackLimbs, cards] at this <;> simp only [Bfloat.stocked, e, Bfloat.run, eight, one_ne_zero, if_false]
  exacts [this four_pos, (by norm_num : 2 ^ 23 / 8 = 2 ^ 20) ▸ this one_pos]
theorem stock_read {o : Oracles.V} {L : Direct.Ledger} (a : L.Reads o.stack[0]! (stackFrame oracles).length wts 4)
    (b : L.Reads o.stack[1]! (2 ^ 23) guardWts) : ∀ q ∈ stock, q.1 ≠ [] ∧ 0 < o.stack[q.2.stack]!.limbs ∧ ∀ h (D : Decoding) μ, L.Allows h D μ →
      (if q.2.stack = 0 then limbsIn q.2 q.1 M.cards Bfloat.run (h.leaves wts) else limbsIn q.2 q.1 8 (2 ^ 20) (h.leaves guardWts)) =
      stackLimbs o.stack[q.2.stack]! q.2 q.1 := fun q m => by
  obtain ⟨some, e | e⟩ := stock_cases m <;> simp only [e, a.1, b.1, stackLimbs, a.2.1, b.2.1, cards, Bfloat.run, eight] <;>
    refine ⟨some, by decide, fun h D μ u => funext₃ fun _ _ _ => .symm ?_⟩
  exacts [a.2.2 h D μ u .., b.2.2 h D μ u ..]
end
theorem reads {L : Bridge.Setup} (laid : L.toLayout = Bfloat.laidOut kinds more oracles) : weightsAt L = weightsIn ∧ guardAt L = guardIn := by
  have e : L.laid.getD 0 [] = entries ++ guardLaid := by rw [laid, Bfloat.laidOut, List.getD_cons_zero]
  exact ⟨funext fun _ => by rw [weightsAt, e]; rfl, funext fun _ => by rw [guardAt, e, guard_both]⟩
variable {K : Key} {file passes p choices N L X q T} (s : Suited) (long : 2 ^ 15 ∣ M.rowLength) (laid : L.toLayout = Bfloat.laidOut kinds more oracles)
  (k : K.Batched seating (@body _) file passes p choices) (f : K.listing.Formed N L)
include s long laid k f
attribute [local irreducible] blend
theorem shown (checked : ∀ P, passes P → ∀ c ∈ P.circuit, c.compiles (P.handed c) P.data (N.files c.file)) :
    K.listing.Shows N L (flatMix T blend) X := by
  have eight : M.cards = 8 := (of_decide_eq_true s.fit.2).2.1.1
  refine k.shown (recv := toOne) f eight (.inr (show 8 * 4 * 1024 ∣ M.rowLength from .trans (by decide) long)) checked seats
    ⟨_, _, fun _ => ⟨seating.den, body.den⟩,
    fun m lay cards paging _ far => Dy.makes_alone (p := fun Q => Roll.Job.Proves _ L m Q (body.V Q (Direct.named Q))) s.flat ?_⟩
  intro hs u v t t' z few a b
  rw [(reads laid).1, (reads laid).2]; simp only [flatMix, List.append_nil]
  exact proves_body s cards far few (stock_serves eight cards a b)
theorem batch_proved {x} (hinted : ∀ [Setting], BatchHinted x file seating.V body.V) (moded : (flatMix T blend).Moded K.listing N) : BatchProved x K N L (flatMix T blend) X
    (readerMask · M.terms M.slots (Readable.sizes names) (toOne <| (flatMix T blend).layoutIn ·)) (batchText q file) choices := by
  have eight : M.cards = 8 := (of_decide_eq_true s.fit.2).2.1.1
  refine k.proved f moded eight (.inr (show 8 * 4 * 1024 ∣ M.rowLength from .trans (by decide) long)) (fun h => nomatch (congrArg Option.isSome s.all.2).symm.trans h) seats
    ⟨_, _, ⟨fun _ => ⟨seating.den, body.den⟩, hinted⟩,
    fun m lay cards paging _ => Dy.makes_alone (p := fun Q => Roll.Job.Completes _ L m Q (body.V Q (ownOf Q))) s.flat ?_⟩
  intro A o L' fresh a b filled aim
  rw [(reads laid).1, (reads laid).2] at filled; simp only [flatMix, List.append_nil] at filled
  exact completes_body s cards fresh (stock_read eight cards a b) (fun h p => (filled h p).imp_right
    (.imp fun _ x => ⟨x.1, x.2.1, fun a y => (x.2.2 a y).imp_left (.imp_right fun z => (Ends.Model.hold_append z).1)⟩)) aim
omit s long laid k f
@[reducible] def once' (M : Mixed) : Mixed := { M with toBfloat := M.toBfloat.once' }
def inFormat (w : Blocks.Rows) : Prop := blend.Format (weightsIn w)
def parts :=
  (fun a b => (stackFrame oracles, modelProof a, guardFrame, guardProof b, some (Bfloat.laidOut kinds more oracles)), Mixed.inFormat, inShape)
theorem parts_eq (h : supported) : @parts M = @parts M.once' := by
  have : @supported M.once' = supported := h.symm ▸ by
    obtain ⟨h, z⟩ := of_decide_eq_true h; obtain ⟨a, b, c, d, e, f, g, i, j, k, l, m, -, n⟩ := of_decide_eq_true h
    exact decide_eq_true ⟨decide_eq_true ⟨a, b, c, d, e, f, g, i, j, k, l, m, Nat.zero_le _, n⟩, z⟩
  unfold parts modelProof Format.mixed; rw [this]; refine Eq.symm ?_; kern
end Mixed
open Mixed
section
variable [M : Mixed] (x : Inputs)
/-- The inputs are those of this function, and pass the tests on sizes. -/
def Inputs.Blends (b e n : ℕ) : Prop := (x.lineup = .hybrid M.frame M.sizes b e n ∧ M = x.mixed M.frame M.sizes n) ∧ Mixed.fitting
variable {x} {w} {K : Key} {N L d text b e n} (u : x.Blends b e n)
include u
namespace Inputs.Blends
theorem texts : x.texts = .ok ⟨stackFrame Mixed.oracles, guardFrame, Mixed.modelProof x.modelFile, guardProof x.guardFile,
    Mixed.batchText x.queryWork x.batchFile, verdicts, Bfloat.laidOut Mixed.kinds more Mixed.oracles⟩ ∧ x.terms = M.terms := by
  obtain ⟨⟨l, is⟩, -⟩ := u; generalize M.frame = Z at l is; generalize M.sizes = S at l is; subst is; rw [Inputs.texts, l]; exact ⟨rfl, rfl⟩
theorem runs : x.Runs seating (@Mixed.body _) :=
  ⟨u.texts.2, _, _, _, fun _ t => by cases u.texts.1.symm.trans t; exact ⟨rfl, rfl, rfl, rfl⟩⟩
theorem ready : x.Seated ∧ x.Twinned ∧ ∀ T, x.texts = .ok T → T.layout.isSome := by
  refine ⟨by rw [Inputs.Seated, u.1.1], fun T t => ?_, fun T t => ?_⟩ <;> cases u.texts.1.symm.trans t; swap; · rfl
  exact ⟨Mixed.twinned, guard_twinned, run_twinned rfl ⟨_, _, seating.den, Mixed.body.den⟩,
    by rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩) <;> exact ⟨rfl, rfl⟩⟩
variable (k : x.Made (Program.compiles (Labels.files N)) K N L) (c : K.listing.MixConstant N L blend d text)
include k
theorem given : K.listing.terms = M.terms ∧ L.toLayout = Bfloat.laidOut Mixed.kinds more Mixed.oracles :=
  let ⟨⟨_, y⟩, _⟩ := batched k.key u.runs; ⟨y.terms, (Option.some.inj (k.layout.2 _ u.texts.1)).symm⟩
include c
theorem suited : Suited := by
  obtain ⟨⟨f, g⟩, long, near, longest, all, marks⟩ := of_decide_eq_true u.2; obtain ⟨⟨y, ok, t⟩, whole, S, core, fine⟩ := c.ok
  have eight : M.cards = 8 := (of_decide_eq_true g).2.1.1; have terms := (u.given k).1
  obtain ⟨_, _, _, _, l, -⟩ := c.blended.sizes; cases (k.layout.1.trans u.1.1).symm.trans l
  obtain ⟨⟨-, z, -⟩, -⟩ := flat_facts _ L c.sizes; have := Ends.Lineup.suits_ok z.1 (.inl (by rw [l]; rfl)); rw [l] at this
  replace this : M.sizes.ok M.frame Dy.batch := (show Dy.batch = _ from y) ▸ (Bool.and_eq_true_iff.1 this).2
  exact ⟨⟨⟨f, eight ▸ .trans (by decide) long, (even near).1.2⟩, g⟩, even near, ⟨ok, whole, this⟩, t.trans terms, longest,
    congrArg (·.packed) y, ⟨all, terms ▸ c.stock.1⟩, List.append_nil blend.late.data ▸ c.data.1 (), near, marks⟩
theorem stated : let R := pairMeaning (K.listing.slim N).unfed L
    (∀ w, R.Format w ↔ Mixed.inFormat w) ∧ ∀ s, R.Shaped s ↔ RowsFit (rawAt s 0) (rawAt s 1) := by
  have s := u.suited k c; obtain ⟨terms, laid⟩ := u.given k; have e := s.terms; have z := of_decide_eq_true s.even.1.1
  have eight : M.cards = 8 := (of_decide_eq_true s.fit.2).2.1.1; have l := k.layout.1.trans u.1.1
  refine ⟨fun w => ?_, fun g => ?_⟩
  · show Bridge.Whole L.toLayout _ w ↔ _; rw [laid, Bridge.pair, c.blended.pair]; exact Mixed.whole_iff ..
  have same : Matches blend.ends := by
    refine ⟨eight, rfl, (Nat.sub_add_cancel s.ok.1.2.1.1).trans (volume_splitAxis (by simp)).symm, ((congrArg (·.vocabulary) e).trans
      z.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans ?_, congrArg (·.test.patterns) e, congrArg (·.toManner) e, congrArg (·.vocabulary) e⟩
    show _ = M.cards * volume (cutLines _ M.cards _).tail; rw [eight]; decide +kernel
  obtain ⟨V, a, same⟩ : ∃ V : Bf16.Mix.Whole, pairAt (K.listing.slim N).unfed L Ends.oneSlot = [V.player] ∧ Matches V.ends := by
    have j := c.blended.blend; have := same.cards; generalize blend = Y at *; generalize unshared _ L = B at j; obtain ⟨_, _, _, _⟩ := B
    revert j; unfold pairAt Setup.members; rw [l]; rintro ⟨⟩; cases this
    exact ⟨_, rfl, { same with }⟩
  exact guards_iff s.fit.2 g (laid ▸ Mixed.lying.only_guard) a same (c.ends _ (by erw [a]; exact .head _)) s.all.2
/-- **The key is valid, and plans serve it.** -/
theorem key (certs : Certificates) : let v := K.listing.mixVariant N L blend; 
    v.Sealed ∧ ∃ X, v.Plans X ∧ v.key.Voiced x N L (v.key.mixJob N blend) (pairMeaning (K.listing.slim N).unfed L) X := by
  have s := u.suited k c; obtain ⟨a, g⟩ := u.stated k c; have t := u.texts.1; have fit := s.fit.2; have long := (of_decide_eq_true u.2).2.1
  have some : 0 < M.terms.vocabulary := (of_decide_eq_true s.even.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ Nat.two_pow_pos 18
  have eight : M.cards = 8 := (of_decide_eq_true fit).2.1.1
  have laid := (u.given k).2; obtain ⟨⟨_, y⟩, -⟩ := batched k.key u.runs; have l := c.laid k.formed
  obtain ⟨valid, planned⟩ := c.key k.formed certs (k.sound (fun _ e rows => by
    cases t.symm.trans e; exact ⟨(proves s long rows.1).mono fun w => (a w).2, (guard_proves fit some rows.2).mono fun w => (g w).2⟩)
    (shown s long laid y k.formed k.checked))
  have of : x.IsHybrid M := ⟨_, _, _, u.1⟩
  obtain ⟨mask, masks, batch⟩ : ∃ mask, x.Masks _ mask ∧ BatchProved x K N L _ (pairMeaning (K.listing.slim N).unfed L) mask (Mixed.batchText x.queryWork _) _ :=
    ⟨_, .inr (.inr (.inl ⟨_, .inr ⟨_, of, rfl⟩, _, _, _, fun _ _ => (Dy.makes_alone (p := ⊤) s.flat trivial).mono fun _ => And.left, rfl⟩)),
      batch_proved s long laid y k.formed (Hinted.housed of) ⟨l.2.1, nofun, fun _ _ _ => ⟨rfl, rfl⟩, by simp [c.stock.1]⟩⟩
  refine ⟨valid, k.plans (mask := mask) (fun _ e => ?_) masks valid.1 l planned⟩
  cases t.symm.trans e
  exact ⟨funext (propext <| a ·) ▸ proved s long of,
    commit_proved ⟨eight, eight⟩ (fun w => (g w).1) ⟨.cons guardRows.den .nil, _, ⟨guardFormat.den, .floatsGuard (.inr ⟨_, of, rfl⟩)⟩, states_guard fit some⟩, batch⟩
theorem meant : let R := pairMeaning (K.listing.slim N).unfed L; (R.Format = Mixed.inFormat ∧ R.Shaped = inShape) ∧
    (K.listing.mixVariant N L blend).files.functions.length = 1 := have ⟨a, s⟩ := u.stated k c
  ⟨⟨funext fun w => propext (a w), funext fun w => propext ((s w).trans inShape_iff)⟩, congrArg List.length c.blended.pair⟩
end Inputs.Blends
end
theorem Inputs.Blends.parts {x y M M' b e n b' e' n'} (u : @Inputs.Blends M x b e n) (v : @Inputs.Blends M' y b' e' n') (same : M.once' = M'.once') :
    @Mixed.parts M = @Mixed.parts M' :=
  (@Mixed.parts_eq M (of_decide_eq_true u.2).2.2.1).trans ((congrArg (@Mixed.parts) same).trans (@Mixed.parts_eq M' (of_decide_eq_true v.2).2.2.1).symm)
theorem Inputs.Blends.akin {x y : Inputs} {M M' b e n b' e' n'} (u : @x.Blends M b e n) (v : @y.Blends M' b' e' n') (same : M.once' = M'.once')
    (files : x.modelFile = y.modelFile ∧ x.guardFile = y.guardFile) :
    x.texts.map (·.committing) = y.texts.map (·.committing) ∧ x.terms.toManner = y.terms.toManner := by
  rw [(@texts M _ _ _ _ u).1, v.texts.1, (@texts M _ _ _ _ u).2, v.texts.2, files.1, files.2]
  exact ⟨congrArg Except.ok (congrFun₂ (Prod.mk.inj (u.parts v same)).1 _ _), congrArg (·.terms.toManner) same⟩
/-- **All that a set with all kinds owes**: closed tests. -/
structure OpenFamily.Blends (F : OpenFamily) (M : Fin (F.last + 1) → Mixed) : Prop where
  inputs : ∀ i, let _ := M i; (∃ b e n, (F.room i).inputs.Blends b e n) ∧ (M i).once' = (M 0).once'
  job : F.further = none ∧ ∀ i K N, let _ := M i; F.job i K N = (K.mixJob N blend, pairMeaning (K.slim N).unfed (F.room i).setup)
  asked : let _ := M 0; F.format = Mixed.inFormat ∧ F.shape = inShape ∧ F.restricted = fun _ => false
  constants : ∀ i files passes K, let _ := M i; let r := F.room i; let N := r.labels files K.listing
    K.tested r.inputs F.most F.places (i = 0) → r.inputs.Made passes K N r.setup → K.listing.MixConstant N r.setup blend (F.stated i) r.text
attribute [local irreducible] Room.setup OpenFamily.key in
theorem OpenFamily.Blends.done {F : OpenFamily} [F.Expands] {M} (h : F.Blends M) (certs : Certificates) (files) : F.Done files := by
  intro i; obtain ⟨⟨_, _, _, v⟩, -⟩ := h.inputs 0; obtain ⟨⟨_, _, _, u⟩, same⟩ := h.inputs i
  obtain ⟨-, e⟩ := Prod.mk.inj (u.parts v same); obtain ⟨e, e'⟩ := Prod.mk.inj e
  let _ := M i; have k := F.made files i; have c := h.constants i files _ _ (F.tested files i) k
  obtain ⟨⟨a, b⟩, one⟩ := u.meant (N := F.labels files i) k c; obtain ⟨x, y, z⟩ := h.asked
  rw [show F.work files i = _ from h.job.2 .., x, y, z]; unfold Roster.variant; rw [h.job.1]
  exact ⟨⟨a.trans e, b.trans e'⟩, ⟨c.snug, one⟩, c.tied, u.key (N := F.labels files i) k c certs⟩
end Readable
