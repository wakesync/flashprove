-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch with all kinds are sound. After Floats/Batch. -/
import Floats.Batch
import Floats.Heard
import Mixed.Billed
import Mixed.Run
import Mixed.Begin
noncomputable section
namespace Readable.Mixed
open KL KL.Spec List Direct Stand Dy Dy.Bfloat Dy.Mixed Model
open Readable.Bfloat hiding weightsIn stock
attribute [local instance] strictWalk
variable [Setting] [Unclassed] [M : Mixed] {own : String → Own} {all : List Holder} {u v : Direct.Values}
theorem Suited.lines (s : Suited) : whole.ends.lines = volume embeddingLines := by
  have := of_decide_eq_true s.even.1.1; have c : M.cards = 8 := (of_decide_eq_true s.fit.2).2.1.1; have v := this.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ((congrArg (·.vocabulary) s.terms).trans v).trans ?_
  show _ = M.cards * volume (cutLines _ M.cards _).tail; rw [c]; decide +kernel
theorem Suited.mix (s : Suited) : have := s.blends; blend.Format = mix.Format ∧ blend.exact = mix.exact ∧ blend.late = mix.late ∧
    blend.more = mix.more := by rw [blend, Bf16.Mix.Sizes.laid, if_pos s.blends.mix]; exact ⟨rfl, rfl, rfl, rfl⟩
section
variable [Blends] {Q : Seating.V} {b met held G T} {kept : Shelves} {S r n marks plans θ} (B : Mixed.Billed kept S r n b met held G T marks plans) (hold : kept.Hold u v θ)
include B hold
theorem started {μ Ω least spare widest lastMasks} {c : Assoc ℕ (Kept.V × List Model.Shape ⊕ List Words ⊕ Readable.Tree)} {x : Low} (le : n ≤ x.s.count)
    (hashed : ∀ t ∈ marks, Table.asHashed.V t ∈ x.b.hashed)
    (filed : ∀ n, ∀ y ∈ c n, ∃ q ∈ kept, q.1 = n ∧ y = .inl (q.2.1.plain, q.2.2))
    (serving : ∀ q ∈ stock, Serves' (Bfloat.stocked u v q) (.inl (q.2.plain, q.1)) μ Ω x) :
    let X := kept.bill plans S n θ (mix.Format (weightsIn u)); let w : All := ({ Stages.start.V spare with widest, lastMasks }, x)
    let γ := Ghost.first μ Ω (X.ref Ω) n; γ.Fine w →
    X.Mid ⊤ (marks.map (·.id)) [] γ ((S, r), ⟨[], [], [], [], [], [], ()⟩, { Descent.start.V least with commitments := c }, w) := by
  intro X w γ fine; have R : X.Ready := B.ready hold
  have low q (m : q ∈ kept) : q.1 < X.first := Nat.lt_succ_of_le (Ring.le_largest (mem_map_of_mem m))
  have weights j (k : (c j).isSome) : ∃ q ∈ kept, q.1 = j := let ⟨x, e⟩ := Option.isSome_iff_exists.1 k; (filed j x e).imp fun _ => .imp_right (·.1)
  have has i y : ¬w.1.Has i y := fun ⟨_, m, _⟩ => nomatch m
  have no {α} {P : α → Prop} : ∀ a ∈ [], P a := nofun
  refine ⟨⟨⟨fine, ⟨no, fun i y m => (has i y m).elim, no, no, ⟨0, 0, 0, 0, []⟩, (absurd rfl ·), fun _ => trivial⟩, ⟨no, no, no, no⟩, rfl, fun _ => id, fun j k => ?_,
    ⟨nofun, nofun, nofun, nofun, rfl⟩, rfl, fun j x e => ?_, fun _ => .inr, no, fun i _ y m => (has i y m).elim, no⟩, fun j k => mem_map.2 (weights j k),
    fun Ω' a j k => ?_, fun z m k => ?_, no, fun _ _ _ _ _ => trivial⟩, ⟨B.between.later le, le, by simp [B.none],
    ⟨[], rfl, nofun⟩, fun _ => .inl, Subset.refl _, fun _ => .inl⟩, by simp [B.none], by simp [B.none, Dy.ids], no⟩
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
theorem served (heard : Relays Q G T) (one : mix.Format (weightsIn u)) {cs Ω} : let X := kept.bill plans S n θ (mix.Format (weightsIn u))
    (∀ x ∈ plans, X.Shown Q own all cs Ω x) →
    ServesIf met b (weightsIn u) (guardIn v) (Accepting all own fun h => ∀ c ∈ cs, Passes (own "verdict") c h) := by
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
theorem proves_body {stack} (s : Suited) (cards : cardCount = 8) (far : Distant) (few : all.length ≤ requests.V alone.V * (42 + verdicts))
    (serving : ∀ q ∈ stock, ∀ μ Ω (x : Low), x.o.stack = stack → Serves' (Bfloat.stocked u v q) (.inl (q.2.plain, q.1)) μ Ω x) :
    ProvesStages (body.V alone.V own) stack fun cs => blend.Format (weightsIn u) → ServesIf (blend.exact.Met blend.late.longData)
      blend.late.toBranch (weightsIn u) (guardIn v) (Accepting all own fun h => ∀ c ∈ cs, Passes (own "verdict") c h) := by
  have K := s.blends; simp only [s.mix]
  intro least spare widest lastMasks μ i o s₀ fine index st _
  refine wp_run (m := body.V alone.V own) ?_; unfold body.V; refine wp_run' ?_; refine wp_run' ?_; unfold Ho.stages.V; wp_steps
  refine wp_require fun _ => wp_then Dy.Mixed.wp_declared ?_
  rintro kept _ ⟨r₀, n₀, rfl, le₀, filed, some⟩; change Shelves at kept
  obtain ⟨θ, hold⟩ : ∃ θ, kept.Hold u v θ := Shelves.exists_hold (by simpa [Function.comp_def] using filed.ids.1)
    fun q => bitsOnly (fun _ => Bfloat.stocked u v (q.2, q.1)) 0
  have more₀ := fine_gains fine (fine.state.1.more le₀)
  refine wp_bind (wp_opening s.fit.1 filed fun oracle part m bits => ?_)
  let σ := Sides.read (.some (oracle, part)) θ
  refine wp_mono (wp_giveBits (γ := .first μ default 0 0) (r := 0)
    (by exact { Ghost.fine_first (spare := spare) more₀.1 (index_stable index more₀.2.keeps rfl).1 (Nat.zero_le _) with }) σ) ?_
  rintro _ _ ⟨μ₁, b, s₁, rfl, shape, step₀, keys⟩
  have le₁ : n₀ ≤ s₁.count := step₀.later.low.count
  refine wp_then (wp_function (computes s.fit s.even (blend_late.1 ▸ s.data) s.all) s.fit (K.cards.trans cards.symm) s.lines (filed.later le₁) some) ?_
  rintro ⟨marks, plans⟩ _ ⟨S, r, n, rfl, le, B⟩
  refine wp_bind (wp_get (wp_bind (wp_get ?_))); wp_steps; refine wp_require fun k => wp_bind (wp_get ?_); replace B := B (of_decide_eq_true k)
  wp_steps; refine wp_ghost (wp_then Dy.Mixed.wp_register ?_); rintro _ _ ⟨c, rfl, filed, every⟩
  have R := B.ready hold; obtain ⟨staged, roots⟩ := B.staged θ (mix.Format (weightsIn u))
  have more := fine_gains step₀.fine.low.o (step₀.fine.low.o.state.1.more le)
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_mono (wp_hashRoot (γ := .first μ₁ default 0 n) (r := 0) (tables := marks) (rootA := false)
    (by exact { Ghost.fine_first (spare := spare) more.1 (index_stable step₀.fine.low.i more.2.keeps rfl).1 le_rfl with })) ?_))))
  rintro _ _ ⟨Ω, y, t, rfl, step, hashed⟩
  have mid := started (least := least) B hold step.later.low.count hashed filed (serving · · μ₁ Ω _ st) (by exact { step.fine with rows := fun _ _ ⟨_, m, _⟩ => (nomatch m), onU := rfl })
  refine wp_then (Ho.Mid.loop (σ := σ) R far few ⟨mid.held, mid.book, mid.seconds, ⟨⟨keys.keeps (more.2.keeps.trans step.later.low.keeps),
    forall_mem_nil _, .nil, .nil, forall_mem_nil _⟩, fun one => ?_, ?_⟩, fun _ k => (nomatch k.2), by simp [B.none, Dy.ids], forall_mem_nil _⟩ staged
    fun x m => ⟨roots x m, fun z k f => (heard_alone z own (B.good z (mem_flatMap.2 ⟨x, m, k⟩)) f).1⟩) ?_
  · rintro _ ⟨⟩ j lt; exact bits.spells s.fit s.even B.stock.2 hold one j (by simpa [shape] using lt)
  · rintro _ ⟨⟩; obtain ⟨q, m, rfl, -⟩ := bits; exact every q m
  rintro cs ⟨p, ⟨f, l⟩, d, w⟩ ⟨γ, past, h, -, -, lodge, unlet, -⟩
  unfold endBatch.V
  refine wp_bind (wp_lift (wp_get (wp_bind (wp_lift (wp_lift (wp_then (Ho.ending h.rest lodge.lodged unlet (fun q m => .inr (lodge.kept q m)) far)
    fun _ _ k => wp_then k fun _ _ k => wp_then k ?_))))))
  rintro _ ⟨d', w'⟩ ⟨none, μ', Ω', later, fine, a⟩; wp_steps
  obtain ⟨_, later, -⟩ := past.unsigned.trans later
  refine ⟨μ', Ω', st ▸ later.stack, fine, fun x y z one => ?_⟩
  refine served B hold heard_alone one (h.holds (a x y z fun q m j lt => ?_) one (by simp [Floats.V.Owes, show f.carried = [] from none]) γ.Ω
    fun _ _ => rfl).2
  have k := h.weights _ (lodge.kept q m)
  rw [h.refs γ.Ω (fun _ _ => rfl) q.1 (by simp [k]), R.ref_low (Nat.lt_succ_of_le (Ring.le_largest k))]; exact lodge.spelled one q m j lt
end Readable.Mixed
