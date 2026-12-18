-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch of long requests in bf16 are sound. -/
import Chain.Late
import Chain.ToldOwn
import Chain.Body
import Floats.Batch
import Direct.HonestBatchKey
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec List Bfloat Readable.Bfloat Readable.Chain Chain Account Stand
variable [Setting] [Unclassed] [M : Far] [Lengthy] {own : String → Own} {all : List Holder} {u v : Direct.Values} {b met held} {kept : Shelves} {S r n marks steps late θ}
  (B : Begins kept S r n steps late b met held marks) (hold : kept.Hold u v θ)
include B hold
theorem Begins.start {μ Ω least spare widest lastMasks} {c : Assoc ℕ (Kept.V × List Model.Shape ⊕ List Words ⊕ Readable.Tree)} {x : Low}
    (le : n ≤ x.s.count) (hashed : ∀ t ∈ marks, Table.asHashed.V t ∈ x.b.hashed)
    (filed : ∀ n, ∀ y ∈ c n, ∃ q ∈ kept, q.1 = n ∧ y = .inl (q.2.1.plain, q.2.2))
    (serving : ∀ q ∈ Bfloat.stock, Serves' (Bfloat.stocked u v q) (.inl (q.2.plain, q.1)) μ Ω x) :
    let X := kept.account S n (steps ++ late) θ (b.Format (Bfloat.weightsIn u))
    let w : All := ({ Stages.start.V spare with widest, lastMasks }, x); let s : Floats.V := ⟨[], [], [], [], [], [], ()⟩
    let γ := Ghost.first μ Ω (X.ref Ω) n; γ.Fine w → X.Mid own all ⊤ ⊤ 0 (marks.map (·.id)) [] [] 0 ⟨⟨[], [], []⟩, [], [], [], []⟩ γ
      ((S, r), s, { Descent.start.V least with commitments := c }, w) s 0 n [] [] := by
  intro X w s γ fine; have R : X.Ready := B.ready hold; have Q := R.ready 0 []
  have low j (m : j ∈ X.weights) : j < X.first := Nat.lt_succ_of_le (Ring.le_largest (mem_append_left _ m))
  have weights j (k : (c j).isSome) : j ∈ X.weights :=
    let ⟨x, e⟩ := Option.isSome_iff_exists.1 k; mem_map.2 ((filed j x e).imp fun _ => .imp_right (·.1))
  have has i y : ¬w.1.Has i y := fun ⟨_, m, _⟩ => nomatch m
  have no {α} {P : α → Prop} : ∀ a ∈ [], P a := nofun
  have root j (k : j ∈ marks.map (·.id)) : ∃ z ∈ X.ys, z.hashed ∧ z.id = j ∧ Table.asHashed.V z.toGrid.table ∈ x.b.hashed :=
    let ⟨t, m, e⟩ := mem_map.1 k; (B.marks t m).imp fun _ ⟨a, h, o⟩ => ⟨a, h, (congrArg (·.id) o).trans e, o ▸ hashed t m⟩
  refine ⟨⟨rfl, lasting_nil⟩, ⟨nil_subset _, fun j k => let ⟨z, a, h, e, _⟩ := root j k; mem_map.2 ⟨z, mem_filter.2 ⟨a, h⟩, e⟩, fun j k =>
      (mem_append.1 (append_nil (_ ++ _) ▸ k :)).elim (low j · |>.trans_le Q.low.1) fun k => let ⟨z, a, _, e, _⟩ := root j k; e ▸ Q.low.2.1 z a⟩,
    ⟨⟨fine, ⟨no, fun i y m => (has i y m).elim, no, no, ⟨0, 0, 0, 0, []⟩, (absurd rfl ·), fun _ => trivial⟩, ⟨no, no, no, no⟩, rfl, fun _ => And.left,
      fun _ => And.left, ⟨nofun, nofun, nofun, nofun, rfl⟩, rfl, fun j x e => ?_, fun j k => have := (low j (weights j k)).trans_le Q.low.1
      ⟨⟨this, no⟩, this, fun _ => .inr k⟩, no, fun i _ y m => (has i y m).elim, no⟩, fun _ => (⟨·, no⟩), weights, ⟨le_rfl, le⟩, fun Ω' a j k => ?_,
      fun z m k => let ⟨_, a, _, e, o⟩ := root _ k; inj_on_of_nodup_map R.plated.nodup a m e ▸ o, no, no,
      fun _ _ _ _ _ _ _ => ⟨trivial, (told_start (s := x.s)).2⟩⟩, ⟨rfl, rfl⟩, ⟨B.between.later le, le, by simp [B.none], ⟨[], rfl, nofun⟩, fun _ => .inl,
      Subset.refl _, fun _ => .inl⟩, (told_start (all := all) (μ := μ)).1, no, by simp [B.none], ⟨no, fun _ _ _ => no⟩, by simp [B.none, ids], no⟩
  · obtain ⟨q, m, rfl, rfl⟩ := filed j x e; have := serving _ (B.stock.2 q m); have k := mem_map_of_mem (f := (·.1)) m
    rw [show Ghost.θ _ _ = _ from (R.ref_weight k (low _ k)).trans (hold q m)]
    exact ⟨by simpa only [limbed_bits] using! this.take, this.close, nofun⟩
  · refine (mem_append.1 (append_nil (_ ++ _) ▸ k :)).elim (fun k => (R.ref_weight k (low j k)).trans (R.ref_weight k (low j k)).symm) fun k => ?_
    obtain ⟨z, o, h, rfl, e⟩ := root j k; exact (R.ref_at o h).trans ((under_congr (a _ e)).symm.trans (R.ref_at o h).symm)
theorem Begins.serves (one : b.Format (Bfloat.weightsIn u)) {Ω} {Acc : Arrays → Prop} :
    let X := kept.account S n (steps ++ late) θ (b.Format (Bfloat.weightsIn u)); let P := pairsIn ((pairing steps).map (·.2.1.toP)) (X.ref Ω)
    (∀ x ∈ late, X.Shown Ω x.toPlan) → (P.Tame ∧ P.Even → ((∀ x ∈ steps, X.Shown Ω x.toPlan) ∧ P.Tabled) ∧ ∀ a, Acc a →
      ∀ o ∈ outputs (plansOf (steps ++ late)), Chain.Said o.toP (X.ref Ω) a) → ServesIf met b (Bfloat.weightsIn u) (guardIn v) Acc := by
  intro X P shown rest; have R : X.Ready := B.ready hold; have each := (B.staged θ X.One).each
  obtain ⟨Θ, tame, akin, met⟩ := R.glue (Ω := Ω) rfl (forall_mem_map.2 fun x m => ⟨_, (each x m).1⟩)
  have low i (lt : i < X.first) : Θ i = X.exact Ω i := R.plated.akin akin fun m =>
    let ⟨y, j, e⟩ := mem_map.1 m; lt.not_ge (e ▸ (R.plated.tables y (mem_of_mem_filter j)).2.1)
  have lt i (m : i ∈ kept.map (·.1) ++ (pairing steps).map (·.2.1.number)) : i < X.first :=
    Nat.lt_succ_of_le (Ring.le_largest (by simpa [B.pairs.1] using m))
  have same {own a c x i} (U : X.Staged own a c x) (m : i ∈ X.integers ++ x.roots a) : Θ i = X.exact Ω i ∧ X.ref Ω i = tabsP Θ i := by
    refine (and_iff_left_of_imp fun e => ?_).2 (R.plated.akin akin (R.plated.bound U.staged (mem_append.2 ((mem_append.1 m).imp_left (U.staged.whole ·)))))
    refine ((R.ready (X.imp (X.toBill.exact Ω)) own).down (Ω := Ω) U.staged m).symm.trans ?_; unfold tabsP; rw [e]; rfl
  obtain ⟨_, k⟩ := B.realizes (θ := X.ref Ω) (fun q m => have j := mem_map_of_mem m; (R.ref_weight j (lt _ (mem_append_left _ j))).trans (hold q m)) tame
    (fun i m => (low i (lt i m)).trans (congrFun R.up_ref i).symm) one
  have pair q (m : q ∈ pairing steps) : q.2.1.toP.bits (X.ref Ω) = q.2.1.toP.bits (tabsP Θ) ∧ Θ q.2.1.number = (.lift <| q.2.1.sums q.2.2 Θ ·) := by
    obtain ⟨x, j, e⟩ := mem_filterMap.1 m; obtain ⟨⟨_, _, U⟩, F⟩ := each x (mem_append_left _ j); obtain ⟨p, reads, blind, reads', imp⟩ := F.pairs q e
    have on i (o : i ∈ _) := same U (mem_append_right _ (U.staged.roots.symm.subset (mem_append_right _ (reads o))))
    have off i (o : i ∈ _) : X.toBill.exact Ω i = X.exact Ω i := let ⟨y, c, e⟩ := R.tabled U (.inr o); e ▸ (R.off (R.table c)).1.symm
    refine ⟨bits_congr p.fine (on · · |>.2), (low _ (lt _ (mem_append_right _ (mem_map_of_mem m)))).trans (R.exact_number (U.sub (by simp [e]))
      ((imp _).trans (limbs_congr p (fun i o => (off i (mem_append_left _ (reads o))).trans (on i o).1.symm) fun η i => ?_)))⟩
    exact (p.good.1.val_reads fun i o => off i (reads' o)).trans (akin.blind R.plated.good p.good.1 blind i).symm
  rw [show P = pairsAt steps Θ from pairsIn_congr (forall_mem_map.2 (pair · · |>.1))] at rest
  obtain ⟨⟨early, tabled⟩, said⟩ := rest (k.bounded (forall_mem_map.2 fun x m => met _ (mem_map_of_mem (mem_append_right _ m)) (shown x m)))
  refine (k.sound B.sited (forall_mem_map.2 fun x m => met _ (mem_map_of_mem m) ((mem_append.1 m).elim (early x) (shown x))) tabled
    (pair · · |>.2)).mono fun a c o m => ?_
  obtain ⟨_, j, e⟩ := mem_flatMap.1 m; obtain ⟨x, i, rfl⟩ := mem_map.1 j; obtain ⟨⟨_, _, U⟩, F⟩ := each x i
  exact (said_toP (F.said o e)).1 <| (said a c o m).congr (F.said o e).toP (forall_mem_map.2 fun q c i b =>
    (same U (U.staged.due _ (mem_flatMap.2 ⟨o, e, mem_map_of_mem c⟩) (toP_tensorReads ▸ b))).2)
end Direct.Dy
namespace Chain
open KL Direct Roll Bfloat List Direct.Dy Dy.Account Stand
attribute [local instance] strictWalk
variable [M : Far]
theorem framed [S : Lengthy] (h : g ∈ [256, 512] ∧ M.slots = 2 ∧ M.spans = 256 ∧ 8 ∣ M.frame.heads) (n : seated.Nodup) : Framed :=
  have p := (of_decide_eq_true S.supported).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  ⟨S.cards, h.2.1, h.2.2.1, by simpa using h.1, ⟨h.2.2.2, by simp at p; omega⟩, by simp at p; omega, n⟩
theorem far_lines [S : Lengthy] : far.near.ends.lines = volume Model.embeddingLines := by
  refine ((congrArg (·.vocabulary) S.terms).trans (of_decide_eq_true S.supported).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans ?_
  rw [show Model.embeddingLines = Model.cutLines (2 ^ 18) 8 4 from S.cards ▸ rfl]; decide +kernel
omit M in
theorem zip_parts {α β} {l : List α} {k : List (List β)} {x y} (n : k.length = l.length) (e : l.zip k = x :: y) :
    l = x.1 :: y.map (·.1) ∧ k.flatten = x.2 ++ y.flatMap (·.2) :=
  ⟨(map_fst_zip n.ge).symm.trans (e ▸ rfl), by rw [← map_snd_zip n.le, e]; simp [flatMap_def]⟩
variable [Setting] [Unclassed] [L : Lengthy] {Q : Seating.V} (fit : Bfloat.Fit ∧ guardFits) (shown : M.unshown = []) (cards : M.cards = cardCount)
  (seat : Q.names = [Model.card] ∧ Q.apart = [] ∧ Q.parts = parts ∧ Q.rows = Model.axis "part" parts :: Model.position)
include fit shown cards seat
theorem proves_body {stack u v} {all : List Holder} (distant : Distant) (few : all.length ≤ requests.V Q * (42 + verdicts))
    (serving : ∀ q ∈ Bfloat.stock, ∀ μ Ω (x : Low), x.o.stack = stack → Serves' (Bfloat.stocked u v q) (.inl (q.2.plain, q.1)) μ Ω x) : let own := ownOf Q
    ProvesStages (body.V Q own) stack fun cs => far.Format (Bfloat.weightsIn u) → ServesIf (far.exact.Met far.late.longData) far.late.toBranch
      (Bfloat.weightsIn u) (guardIn v) (Accepting all own fun h => ∀ c ∈ cs, Passes (own "verdict") c h) := by
  intro own least spare widest lastMasks μ i o s fine index st _
  refine Direct.wp_run (m := body.V Q own) ?_; unfold body.V; refine wp_run' ?_; refine wp_run' ?_; unfold Dy.Chain.stages.V wideStart.V
  refine wp_bind ?_; iterate 8 refine wp_lift ?_
  refine wp_require fun e => wp_bind (wp_lift (wp_lift (wp_lift (wp_bind (wp_lift (wp_modifyGet (wp_modifyGet ?_)))))))
  obtain ⟨-, -, -, -, -, e₁, e₂, e₃, e₄, -, e₅, asks⟩ := of_decide_eq_true e; have f := framed ⟨e₁, e₂, e₃, e₄⟩ e₅
  refine wp_then (wp_opened (evaluates f fit shown) fit cards (W := far.near) rfl (fun _ => id) far_lines) fun kept _ h => wp_then h fun _ _ h => wp_then h ?_
  rintro ⟨marks, steps, late⟩ _ ⟨S, r, n, rfl, le, B⟩
  refine wp_bind (wp_get (wp_bind ?_)); iterate 8 refine wp_lift ?_
  refine wp_require fun k => wp_bind ?_; iterate 8 refine wp_lift ?_
  replace B := B (of_decide_eq_true k); have tells := tellers B.sizes ⟨seat.1, seat.2.1, seat.2.2.1⟩ asks
  refine wp_ghost (wp_then wp_register ?_); rintro _ _ ⟨c, rfl, filed⟩; change Shelves at kept
  obtain ⟨θ, hold⟩ : ∃ θ, kept.Hold u v θ := Shelves.exists_hold B.stock.1 fun q => bitsOnly (fun _ => Bfloat.stocked u v (q.2, q.1)) 0
  have R := B.ready hold; have more := fine_gains fine (fine.state.1.more le)
  have first := Ghost.fine_first (spare := spare) (Ω := default) (θ := 0) more.1 (index_stable index more.2.keeps rfl).1 le_rfl
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_mono (wp_hashRoot (γ := .first μ default 0 n) (r := 0) (tables := marks) (rootA := false)
    (by exact { first with low := { first.low with b := { first.low.b with } } })) ?_))))
  rintro _ _ ⟨Ω, y, t, rfl, step, hashed⟩
  refine wp_then (Mid.loop R f distant tells few (B.start hold step.later.low.count hashed filed (serving · · μ Ω _ st)
    { step.fine with rows := nofun, onU := rfl }) (B.staged ..)) ?_
  rintro a ⟨p, _, _, _, _, _, _, _, _⟩ ⟨γ, rooted, loose, _, _, _, past, staged, kins, h⟩
  refine wp_bind (wp_ready fun none reads => wp_bind ?_); iterate 8 refine wp_lift ?_
  refine wp_require fun len => wp_bind (wp_lift (wp_mono (h.chain R f distant none reads :) ?_))
  rintro ⟨⟨tables, ends, W⟩, sheet⟩ q ⟨γ₁, _, _, k, past₁, ending, paid, h₁⟩
  obtain ⟨each, fines, bits, -⟩ := folds_on (fun c j => (h.entered c j).1) reads
  have sees Ω (e : Alike _ Ω γ.Ω) := bits _ _ fun i j => h.held.refs Ω e i (mem_append_left _ (mem_append_right _ (h.stays.1 j)))
  dsimp only at *; cases e : late.zip _ with | nil => wp_step | cons x others => ?_
  obtain ⟨rfl, parts⟩ := zip_parts (of_decide_eq_true len) e; rw [(chunks_all ..).1] at parts
  have see : Account.Sees _ γ₁ (p, q) γ.θ (x.2 ++ others.flatMap (·.2)) := fun z j => have j := mem_map_of_mem (fst_mem_of_mem_zipIdx (parts ▸ j :))
    ⟨fines _ j, fun Ω e => sees Ω (alike_past past₁ e) _ j⟩
  have bare := filterMap_eq_nil_iff.1 B.pairs.1; rw [Account.Sees, forall_mem_append] at see; rw [forall_mem_cons, forall_mem_map] at bare
  rw [zipIdx_map, parts, joining, map_append, map_append, sum_append] at h₁
  refine wp_then (h₁.joined R f distant tells few staged.1 see.1 bare.1) ?_
  rintro a₂ ⟨⟨_, _⟩, _, d₂, w₂⟩ ⟨γ₂, _, past₂, h₂⟩
  refine wp_bind (wp_ready fun _ _ => wp_bind (wp_lift (wp_lift (wp_lift (wp_lift (wp_mono (h₂.held.rest.letGo
    (r := d₂.owed γ₂.θ + (0 + joining W (inP (others.flatMap (·.2))) γ.θ))) fun _ _ ⟨_, _, go, rest⟩ => ?_))))))
  replace past₂ := past₂.trans go.later.low.past
  refine wp_then ((h₂.later go.later rest rfl (go.holds · |>.1)).closes R f distant tells few staged.2
    (fun z j => (see.2 z j).imp_right fun e Ω o => e Ω (alike_past past₂ o)) bare.2) ?_
  rintro a₃ ⟨_, s₃, d₃, w₃⟩ ⟨γ₃, _, _, _, past₃, h₃⟩; replace past₂ := past₂.trans past₃; have H := h₃.held; unfold finishing.V
  have rest : AtRest _ _ γ₃ s₃ d₃ ({ w₃.1 with widest := 60 }, w₃.2) :=
    { H.rest with fine := { H.rest.fine with }, between := { H.rest.between with }, paged := { H.rest.paged with } }
  refine wp_bind (wp_lift (wp_bind (wp_lift (wp_lift (wp_modifyGet (wp_bind (wp_lift (wp_mono (rest.endingWith distant ending.testing fun _ e =>
    ending.congr fun i b c => (e i b (past₂.keeps c).1).trans ((past₂.keeps c).2 b)) fun _ _ k =>
      wp_bind (wp_get (wp_bind (wp_lift (wp_mono k fun _ _ k => wp_lift (wp_mono k ?_)))))))))))))
  rintro _ ⟨d', w'⟩ ⟨none, μ', Ω', later, fine, back⟩; iterate 8 refine wp_lift ?_
  refine wp_mono (wp_all h₃.told.1) ?_; rintro _ _ ⟨rfl, rfl, -, done⟩
  obtain ⟨_, later, -⟩ := (past.trans (past₁.trans past₂)).unsigned.trans later
  refine ⟨μ', Ω', st ▸ later.stack, fine, fun x y z one => ?_⟩
  obtain ⟨holds, C⟩ := back x y z
  obtain ⟨⟨⟨early, b⟩, c⟩, gives⟩ := H.holds (by simpa using! holds) one (by simp [Floats.V.Owes, show s₃.carried = [] from none]) _ (fun _ _ => rfl)
    (fun c j => .inl (paid c j)) (by simp)
  refine B.serves hold one (forall_mem_cons.2 ⟨b, forall_mem_map.2 c⟩) fun P => ?_
  rw [pairsIn_congr (sees _ (alike_past (past₁.trans past₂) fun _ _ => rfl)), pairs_kin kins] at early gives
  refine ⟨(early ⟨C, P⟩).imp_left And.right, fun _ k => forall_mem_map.1 ((gives.mono fun _ t => ?_).accepting B.sizes ⟨seat.1, seat.2.1, seat.2.2.1⟩ asks
    seat.2.2.2 ?_ done k)⟩ <;> simp only [Dy.outputs, forall_mem_map, forall_mem_flatMap]
  exacts [forall_mem_append.2 ⟨(t.1.1 ⟨C, P⟩).2, forall_mem_cons.2 ⟨t.1.2, forall_mem_map.2 t.2⟩⟩,
    fun x j o k => (((B.staged θ True).each x j).2.said o k).toP]
end Readable.Chain
