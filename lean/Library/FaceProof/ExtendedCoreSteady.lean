-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ExtendedCoreSteady.lean: simulators that never change an answer that they gave; extensions that keep this; the second clause of zero knowledge from it.
-/
import Face.Extended
import Face.SimulatorShowing
import FaceProof.SimulatorComposed

set_option autoImplicit false
noncomputable section

namespace VerifiableInference
variable {I J K : Interface} {Now Later α β : Type}

/-- What the simulator has answered stays known. -/
structure Steady (X : ServiceSimulator I Now Later) (known : X.State → Table) : Prop where
  learns : ∀ s x, ∀ r ∈ (X.query s x).support, known r.2 x = some r.1
  query : ∀ s x, ∀ r ∈ (X.query s x).support, (known s).Within (known r.2)
  batch : ∀ s mode requests now, ∀ r ∈ (X.batch s mode requests now).support, (known s).Within (known r.2.2)
  part : ∀ s i ask later, ∀ r ∈ (X.part s i ask later).support, (known s).Within (known r.2)

variable {X : ServiceSimulator I Now Later} {known : X.State → Table}

theorem Steady.steps (h : Steady X known) (leak : Batch I.Mode → PMF (Now × Later)) (count : ℕ) (scheduler) :
    ∀ (adversary : Adversary I) (n : ℕ) (view : ServiceView I) (s : X.State) (l : List Later), (∀ e ∈ view.queryLog, known s e.1 = some e.2) →
      ∀ u ∈ ((X.world leak count).steps scheduler adversary n view (s, l)).support, ∃ t : Table, ∀ e ∈ u.queryLog, t e.1 = some e.2 := by
  intro adversary
  induction adversary with
  | «stop» => exact fun n view s l k u hu => (PMF.mem_support_pure_iff _ _).1 hu ▸ ⟨_, k⟩
  | query x next ih =>
    intro n view s l k u hu
    obtain ⟨y, hy, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    refine ih _ _ _ _ _ (fun e he => ?_) u hu
    rcases List.mem_append.1 he with he | he
    · exact h.query s x r hr _ _ (k e he)
    · obtain rfl := List.mem_singleton.1 he
      exact h.learns s x r hr
  | sample b next ih =>
    intro n view s l k u hu
    obtain ⟨y, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    exact ih _ _ _ _ _ (by exact k) u hu
  | nextBatch next ih =>
    intro n view s l k u hu
    cases n with
    | zero => exact (PMF.mem_support_pure_iff _ _).1 hu ▸ ⟨_, k⟩
    | succ n =>
      unfold World.steps at hu
      cases hb : scheduler view with
      | none => rw [hb] at hu; exact (PMF.mem_support_pure_iff _ _).1 hu ▸ ⟨_, k⟩
      | some batch =>
        rw [hb] at hu
        obtain ⟨y, hy, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
        obtain ⟨told, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
        obtain ⟨r, hr, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
        exact ih _ _ _ _ _ (by exact fun e he => h.batch _ _ _ _ r hr _ _ (k e he)) u hu
  | askPart i ask next ih =>
    intro n view s l k u hu
    unfold World.steps at hu
    dsimp only [ServiceSimulator.world] at hu
    obtain ⟨y, hy, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
    cases e : l[i]? with
    | none =>
      rw [e] at hy
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      exact ih _ _ _ _ _ (by exact k) u hu
    | some later =>
      rw [e] at hy
      obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      exact ih _ _ _ _ _ (by exact fun e he => h.part _ _ _ _ r hr _ _ (k e he)) u hu

theorem Steady.answersConsistently (h : Steady X known) (leak) (limits : Limits I.Mode) : X.AnswersConsistently leak limits := by
  intro run
  rw [eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  intro u hu bad
  obtain ⟨y, hy, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  obtain ⟨t, k⟩ := h.steps leak _ _ _ _ _ _ _ (by exact fun _ he => absurd he List.not_mem_nil) u hu
  exact bad fun x a b ha hb => Option.some.inj ((k _ ha).symm.trans (k _ hb))

theorem always_answered {σ : Type} {P : α → Prop} (answer : σ → BitString → PMF (Digest × σ)) :
    ∀ (x : RandomizedOracleAlgorithm α) (s : σ), x.Always P → ∀ r ∈ (x.answeredBy answer s).support, P r.1
  | .done a, s, h, r, hr => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | .query x k, s, h, r, hr => by
    obtain ⟨z, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact always_answered answer _ _ (h _) r hr
  | .sample b k, s, h, r, hr => by
    obtain ⟨z, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact always_answered answer _ _ (h _) r hr

/-- Over every steady simulator the extended one is steady. -/
def Extension.Steadies (e : Extension I J) : Prop :=
  ∀ (Now Later : Type) (X : ServiceSimulator I Now Later) (known), Steady X known → ∃ known', Steady (X.extend e) known'

/-- What a state of a layer knows over what is known below grows from one state to the other. -/
def Grows {σ : Type} (layer : σ → Table → Table) (s t : σ) : Prop := ∀ a b : Table, a.Within b → (layer s a).Within (layer t b)

/-- The layer answers from its own state, or hands the query down and then knows the answer. -/
def Learns {σ : Type} (layer : σ → Table → Table) (s : σ) (x : BitString) (q : RandomizedOracleAlgorithm (Digest × σ)) : Prop :=
  (∃ d t, q = .done (d, t) ∧ Grows layer s t ∧ ∀ a, layer t a x = some d) ∨
  ∃ t : Digest → σ, q = .query x (fun d => .done (d, t d)) ∧ ∀ d, Grows layer s (t d) ∧ ∀ a, a x = some d → layer (t d) a x = some d

theorem Extension.steadies (e : Extension I J) (layer : e.State → Table → Table) (query : ∀ s x, Learns layer s x (e.query s x))
    (batch : ∀ s shown, (e.batch s shown).Always fun r => Grows layer s r.2.2)
    (part : ∀ s i ask below, (e.part s i ask below).Always fun r => Grows layer s r.2) : e.Steadies := fun _ _ X known h => by
  have asked s x (r) (hr : r ∈ ((X.extend e).query s x).support) :
      layer r.2.1 (known r.2.2) x = some r.1 ∧ (layer s.1 (known s.2)).Within (layer r.2.1 (known r.2.2)) := by
    obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
    rcases query s.1 x with ⟨d, t, eq, grows, has⟩ | ⟨t, eq, all⟩ <;> rw [eq] at hz
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
      exact ⟨has _, grows _ _ (.refl _)⟩
    · obtain ⟨y, hy, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
      exact ⟨(all _).2 _ (h.learns _ _ y hy), (all _).1 _ _ (h.query _ _ y hy)⟩
  refine ⟨fun s => layer s.1 (known s.2), fun s x r hr => (asked s x r hr).1, fun s x r hr => (asked s x r hr).2, fun s mode requests now r hr => ?_,
    fun s i ask later r hr => ?_⟩
  · obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
    exact always_answered _ _ _ (batch _ _) y hy _ _ ((h.batch _ _ _ _ z hz).trans (answeredBy_within X.query known h.query _ _ y hy))
  · obtain ⟨z, hz, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
    refine always_answered _ _ _ (part _ _ _ _) y hy _ _ (Table.Within.trans ?_ (answeredBy_within X.query known h.query _ _ y hy))
    cases e' : e.asks s.1 i ask with
    | none => rw [e'] at hz; obtain rfl := (PMF.mem_support_pure_iff _ _).mp hz; exact .refl _
    | some a => rw [e'] at hz; exact h.part _ _ _ _ z hz

theorem always_of {P : α → Prop} (h : ∀ a, P a) : ∀ x : RandomizedOracleAlgorithm α, x.Always P
  | .done a => h a
  | .query _ k => fun d => always_of h (k d)
  | .sample _ k => fun d => always_of h (k d)

theorem Extension.steadies_passOn (e : Extension I J) (he : ∀ s x, e.query s x = .query x fun d => .done (d, s)) : e.Steadies :=
  e.steadies (fun _ a => a) (fun s x => .inr ⟨fun _ => s, he s x, fun _ => ⟨fun _ _ w => w, fun _ h => h⟩⟩)
    (fun _ _ => always_of (fun _ _ _ w => w) _) fun _ _ _ _ => always_of (fun _ _ _ w => w) _

end VerifiableInference
