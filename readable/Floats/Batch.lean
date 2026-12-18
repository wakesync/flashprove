-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch in bf16 are sound. -/
import Floats.Billed
import Floats.Run
import Direct.Batch
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec List Bfloat Readable.Bfloat Stand
attribute [local instance] strictWalk
variable [Setting] [M : Bfloat] {Q : Readable.Seating.V} {own : String → Own} {all : List Holder} {u v : Direct.Values}
omit M [Setting] in
theorem limbed_bits {l T} : limbed l (bitsOnly (fun _ => T) 0) = limbed l T := by cases l <;> rfl
theorem AllStaged.each {first sites ys weights integers rooted loose plans}
    (h : AllStaged first sites ys weights integers rooted loose plans) :
    ∀ x ∈ plans, ∃ rooted loose, Staged first sites ys weights integers rooted loose x := by
  induction plans generalizing rooted loose with
  | nil => nofun
  | cons x l ih => exact forall_mem_cons.2 ⟨⟨_, _, h.1⟩, ih h.2⟩
section
variable {b met held G T} {kept : Shelves} {S r n marks plans θ}
  (B : Billed kept S r n b met held G T marks plans) (hold : kept.Hold u v θ)
include B hold
theorem Billed.start {μ Ω least spare widest lastMasks} {c : Assoc ℕ (Kept.V × List Model.Shape ⊕ List Words ⊕ Readable.Tree)} {x : Low}
    (le : n ≤ x.s.count) (hashed : ∀ t ∈ marks, Table.asHashed.V t ∈ x.b.hashed)
    (filed : ∀ n, ∀ y ∈ c n, ∃ q ∈ kept, q.1 = n ∧ y = .inl (q.2.1.plain, q.2.2))
    (serving : ∀ q ∈ Bfloat.stock, Serves' (Bfloat.stocked u v q) (.inl (q.2.plain, q.1)) μ Ω x) :
    let X := kept.bill plans S n θ (b.Format (Bfloat.weightsIn u))
    let w : All := ({ Stages.start.V spare with widest, lastMasks }, x)
    let γ := Ghost.first μ Ω (X.ref Ω) n; γ.Fine w → X.Mid ⊤ (marks.map (·.id)) [] γ
      ((S, r), ⟨[], [], [], [], [], [], ()⟩, { Descent.start.V least with commitments := c }, w) := by
  intro X w γ fine; have R : X.Ready := B.ready hold
  have low q (m : q ∈ kept) : q.1 < X.first := Nat.lt_succ_of_le (Ring.le_largest (mem_map_of_mem m))
  have weights j (k : (c j).isSome) : ∃ q ∈ kept, q.1 = j :=
    let ⟨x, e⟩ := Option.isSome_iff_exists.1 k; (filed j x e).imp fun _ => .imp_right (·.1)
  have has i y : ¬w.1.Has i y := fun ⟨_, m, _⟩ => nomatch m
  have no {α} {P : α → Prop} : ∀ a ∈ [], P a := nofun
  refine ⟨⟨⟨fine, ⟨no, fun i y m => (has i y m).elim, no, no, ⟨0, 0, 0, 0, []⟩, (absurd rfl ·), fun _ => trivial⟩, ⟨no, no, no, no⟩,
    rfl, fun _ => id, fun j k => ?_, ⟨nofun, nofun, nofun, nofun, rfl⟩, rfl, fun j x e => ?_, fun _ => .inr,
    no, fun i _ y m => (has i y m).elim, no⟩, fun j k => mem_map.2 (weights j k),
    fun Ω' a j k => ?_, fun z m k => ?_, no, fun _ _ _ _ _ => trivial⟩, ⟨B.between.later le, le, by simp [B.none],
    ⟨[], rfl, nofun⟩, fun _ => .inl, Subset.refl _, fun _ => .inl⟩, by simp [B.none], by simp [B.none, ids], no⟩
  · obtain k | k := k; swap; · obtain ⟨q, m, rfl⟩ := weights j k; exact (low q m).trans_le R.low.1
    obtain ⟨t, m, rfl⟩ := mem_map.1 k; obtain ⟨z, a, -, e⟩ := B.marks t m; exact (congrArg (·.id) e).symm.trans_lt (R.low.2.1 z a)
  · obtain ⟨q, m, rfl, rfl⟩ := filed j x e; have := serving _ (B.stock.2 q m)
    rw [show Ghost.θ _ _ = _ from (R.ref_low (low q m)).trans (hold q m)]
    exact ⟨by simpa only [limbed_bits] using! this.take, this.close, nofun⟩
  · simp only [append_nil, mem_append] at k; obtain k | k := k <;> obtain ⟨t, m, rfl⟩ := mem_map.1 k
    · exact (R.ref_low (low t m)).trans (R.ref_low (low t m)).symm
    obtain ⟨z, k, h, e⟩ := B.marks t m; rw [← show z.id = t.id from congrArg (·.id) e]
    exact (R.ref_at k h).trans ((under_congr (a _ (e ▸ hashed t m))).symm.trans (R.ref_at k h).symm)
  · obtain ⟨t, k, e⟩ := mem_map.1 k; obtain ⟨z', a, -, e'⟩ := B.marks t k
    exact inj_on_of_nodup_map R.plated.nodup a m ((congrArg (·.id) e').trans e) ▸ e' ▸ hashed t k
theorem Billed.serves (heard : Relays Q G T) (one : b.Format (Bfloat.weightsIn u)) {cs Ω} :
    let X := kept.bill plans S n θ (b.Format (Bfloat.weightsIn u))
    (∀ x ∈ plans, X.Shown Q own all cs Ω x) →
    ServesIf met b (Bfloat.weightsIn u) (guardIn v) (Accepting all own fun h => ∀ c ∈ cs, Passes (own "verdict") c h) := by
  intro X facts; have R : X.Ready := B.ready hold; have staged := (B.staged θ X.One).1
  obtain ⟨_, -, k⟩ := B.renders (Θ := X.exact Ω) hold (Tame.reference tame_up) (fun q m => R.up_ref ▸ up_congr 
    (R.ref_low (Nat.lt_succ_of_le (Ring.le_largest (mem_map_of_mem m))))) one
  refine (k.sound B.sited fun x m => (facts x m).2).mono fun own' ⟨h, m, h', pass, ⟨e, e'⟩, like⟩ o p => ?_
  obtain ⟨x, q, p'⟩ := mem_flatMap.1 p; obtain ⟨⟨g, fits⟩, told⟩ := (facts x q).1 o p'; obtain ⟨_, _, z⟩ := staged.each x q
  obtain ⟨-, -, shape, pos, parts⟩ := of_decide_eq_true fits
  refine ((heard o own (B.good o p) fits).2 ..).1 ((told h m h' e e' pass).congr g (forall_mem_map.2 fun a m j k => (R.down z
    (z.due _ (mem_append_right _ (mem_flatMap.2 ⟨o, p', mem_map_of_mem m⟩)) (toP_tensorReads ▸ k))).symm)
    (fun i lt => like _ pos _ (shape ▸ .cons (lt.trans_le g.room) .nil)) fun q m l box => ?_)
  obtain ⟨-, shape, pos⟩ := of_decide_eq_true (all_eq_true.1 parts q m); exact like _ pos l (shape ▸ box)
end
theorem proves_body [Unclassed] {b met held G T stack} (C : Computes b met held {} G T function.V) (heard : Relays Q G T)
    (fit : Bfloat.Fit ∧ guardFits) (cards : M.cards = cardCount) (format : ∀ w, b.Format w → whole.Format w)
    (lines : whole.ends.lines = volume Model.embeddingLines)
    (far : Distant) (few : all.length ≤ requests.V Q * (42 + verdicts))
    (serving : ∀ q ∈ Bfloat.stock, ∀ μ Ω (x : Low), x.o.stack = stack →
      Serves' (Bfloat.stocked u v q) (.inl (q.2.plain, q.1)) μ Ω x) :
    ProvesStages (body.V Q own) stack fun cs => b.Format (Bfloat.weightsIn u) →
      ServesIf met b (Bfloat.weightsIn u) (guardIn v) (Accepting all own fun h => ∀ c ∈ cs, Passes (own "verdict") c h) := by
  intro least spare widest lastMasks μ i o s fine index st _
  refine wp_run (m := body.V Q own) ?_; unfold body.V; refine wp_run' ?_; refine wp_run' ?_; unfold Bfloat.stages.V; wp_steps
  refine wp_require fun _ => wp_then (wp_declared C fit cards format lines) fun kept _ h => wp_then h ?_
  rintro ⟨marks, plans⟩ _ ⟨S, r, n, rfl, le, B⟩
  refine wp_bind (wp_get (wp_bind (wp_get ?_))); wp_steps; refine wp_require fun k => wp_bind (wp_get ?_)
  replace B := B (of_decide_eq_true k)
  wp_steps; refine wp_ghost (wp_then wp_register ?_); rintro _ _ ⟨c, rfl, filed⟩; change Shelves at kept
  obtain ⟨θ, hold⟩ : ∃ θ, kept.Hold u v θ :=
    Shelves.exists_hold B.stock.1 fun q => bitsOnly (fun _ => Bfloat.stocked u v (q.2, q.1)) 0
  obtain ⟨staged, roots⟩ := B.staged θ (b.Format (Bfloat.weightsIn u))
  have more := fine_gains fine (fine.state.1.more le)
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_mono (wp_hashRoot (γ := .first μ default 0 n) (r := 0)
    (tables := marks) (rootA := false)
    (by exact { Ghost.fine_first (spare := spare) more.1 (index_stable index more.2.keeps rfl).1 le_rfl with })) ?_))))
  rintro _ _ ⟨Ω, y, t, rfl, step, hashed⟩
  refine wp_then (Bill.Mid.loop (B.ready hold) far few (B.start hold step.later.low.count hashed filed (serving · · μ Ω _ st)
    { step.fine with rows := nofun, onU := rfl }) staged fun x m =>
      ⟨roots x m, fun z k f => (heard z own (B.good z (mem_flatMap.2 ⟨x, m, k⟩)) f).1⟩) ?_
  rintro cs ⟨p, f, d, w⟩ ⟨γ, past, h, -⟩
  unfold endBatch.V
  refine wp_bind (wp_lift (wp_get (wp_bind (wp_lift (wp_lift (wp_then (h.rest.ending far)
    fun _ _ k => wp_then k fun _ _ k => wp_then k ?_))))))
  rintro _ ⟨d', w'⟩ ⟨none, μ', Ω', later, fine, a⟩; wp_steps
  obtain ⟨_, later, -⟩ := past.unsigned.trans later
  refine ⟨μ', Ω', st ▸ later.stack, fine, fun x y z one => ?_⟩
  exact B.serves hold heard one
    (h.holds (a x y z) one (by simp [Floats.V.Owes, show f.carried = [] from none]) γ.Ω fun _ _ => rfl).2
end Readable.Direct.Dy
