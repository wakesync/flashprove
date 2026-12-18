-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A key's batch serves all who accept. -/
import Direct.BatchKind
import Direct.Batch
import Direct.Serving
import Direct.IndexJoin
import Direct.BookingLaid
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Roll Model
theorem Committed.On.sizes {C : Committed} {f} (h : C.On f) : (C.copySymbols = f.copy.n ∧ C.rows + C.spare = f.copy.cards * f.copy.rows.sum) ∧ C.columns = f.length := by
  obtain ⟨_, _, rfl⟩ := h; exact ⟨⟨rfl, rfl⟩, rfl⟩
section
variable [Setting]
theorem Program.Enforces.mono {P : Program} {r g g'} (h : P.Enforces r g) (le : ∀ r S, g r S → g' r S) : P.Enforces r g' :=
  fun D σ ρ p => (h D σ ρ p).carry fun _ _ _ _ k e => (k e).imp fun _ => .imp_left (le _ _)
theorem Committed.On.stacked {C : Committed} {f w y} (h : C.On f) (pos : 0 < f.length)
    (s : Stacked Setting.ground Setting.start (C.word w (w + 1) (w + 2) C.copySymbols) C.tails y) : f.copy.Parted w ∧
    (∀ a t, stackRows (f.copy.stacked w a t) = Setting.start y) ∧ (f.copy.Good w → let W := C.word w (w + 1) (w + 2) C.copySymbols
      (Debt.good W 0 W.rows).Holds Setting.ground Setting.start) := by
  have code : C.code C.copySymbols = (f.copy.oracle w 0).code.decoded := by
    obtain ⟨_, _, rfl⟩ := h; simp [Frame.oracle, Code.decoded, Code.tested, Code.johnson, Committed.code, codeOf, add_comm, Frame.copy]
  simp only [Committed.word, code] at s ⊢; obtain ⟨_, _, rfl⟩ := h
  refine ⟨s.1, fun _ _ => (s.2.trans (funext fun i => ?_)).symm, fun g j u => (zero_add j).symm ▸ g j u⟩
  refine ite_eq_left_iff.2 fun no => Eq.symm (if_neg fun k => no ?_)
  obtain _ | ⟨c, i⟩ := i <;> obtain _ | ⟨a, k⟩ := k; · cases k
  exact .cons (by simp only [List.headD, Frame.stacked, Frame.oracle, Code.decoded, Frame.copy] at a ⊢; omega) k
end
variable {seating : P Seating} {body : [Seating] → (String → Own) → F (List OwnCheck)} {K : Key} {p choices names rows recv N L passes file} {J : Roll.Job}
theorem accepting [M : Outline] [Setting] {Q : Seating.V} {shape : String → List ℕ} {hs R a} {S : Own → Holder → Prop}
    (eq : ownArrays.V Q = M.terms.keys.mapIdx fun i k => (k, ⟨i + 1, shape k⟩)) (told : "verdict" ∈ M.terms.keys)
    (pass : ∀ h, R h → S ((ownArrays.V Q).map (·.2)).getLast! h) : let own := Roll.numbered M.terms fun k => tops (shape k)
    Accepts M.terms.keys.length own hs R (leavesOf M.terms (own.map (·.1)) a) → Accepting hs (named Q) (S (named Q "verdict")) a := fun h => by
  obtain ⟨h, m, ⟨h', r, e⟩, like⟩ := h.named
  have last : ((ownArrays.V Q).map (·.2)).getLast! = named Q "verdict" := by
    rw [Direct.named, eq]; revert told; unfold Ends.Terms.keys; split; exacts [(absurd · (by decide +kernel)), fun _ => rfl]
  have look name : (named Q name).number = 0 ∨ ∃ i, M.terms.keys[i]? = some name ∧ named Q name = ⟨i + 1, shape name⟩ := by rw [Direct.named, eq]; exact looked_up name
  refine ⟨h, m, h', last ▸ pass h' r, ⟨funext fun name => e _ ?_, e 0 zero_le⟩, fun name p l box => ?_⟩
  · obtain z | ⟨i, u, z⟩ := look name <;> rw [z]; exacts [zero_le, (List.getElem?_eq_some_iff.1 u).1]
  · obtain z | ⟨i, u, z⟩ := look name; · exact absurd z p.ne'
    rw [Holder.arrays, z]; rw [z] at box
    exact like i name u l (List.forall₂_map_right_iff.2 (box.imp fun _ _ => Nat.le_sub_one_of_lt))
/-- The stages show the job's rules, on the rows u and v of the stacks. -/
def Roll.Job.Proves [Outline] [W : Stored] [Setting] (J : Roll.Job) (L : Bridge.Setup) (m : J.M.Mode) (Q : Seating.V) (body : FV (List OwnCheck.V)) : Prop := ∀ hs u v t t' z,
  hs.length ≤ requests.V Q * (42 + verdicts) → (∀ a t, stackRows (W.frame.copy.stacked 1 a t) = u) → (∀ a t, stackRows (guardFrame.copy.stacked 8 a t) = v) →
  ProvesStages body #[W.frame.copy.stacked 1 W.width t W.limbs, guardFrame.copy.stacked 8 guardWidth t', z] fun cs => J.b.Format (weightsAt L u) →
    ServesIf J.met { J.b with data := J.b.data ++ J.E m } (weightsAt L u) (guardAt L v) (Accepting hs (Direct.named Q) fun h => ∀ c ∈ cs, Passes (Direct.named Q "verdict") c h)
theorem Key.Batched.shown [M : Outline] [W : Stored] {X n} (k : K.Batched seating @body file passes p choices) (f : K.listing.Formed N L) (eight : M.cards = 8)
    (cut : W.limbs = 1 ∨ 8 * W.limbs * W.width ∣ W.frame.length)
    (checked : ∀ P, passes P → ∀ c ∈ P.circuit, c.compiles (P.handed c) P.data (N.files c.file))
    (seated : RunsTo seating fun Q => Q.names = names ∧ Q.rows = rows ∧ Q.parts = n)
    (twins : ∀ [Setting], ∃ sv bv, (∀ ω, den ω seating sv ∧ den ω @body bv) ∧ ∀ m, Setting.layout = J.lay m → cardCount = 8 → Paging → Unclassed → Distant →
      Makes sv fun Q => Q.Like names rows recv n ∧ J.Proves L m Q (bv Q (Direct.named Q))) : K.listing.Shows N L J X := by
  obtain ⟨-, slots⟩ := k.owns seated; obtain ⟨shape, eq, numbers⟩ := k.numbered seated
  obtain ⟨par, owns, hands⟩ := k.parameters
  refine ⟨p, Text.future ⟨p, batchRun seating @body file >>= finishBatch⟩ choices, ⟨by rw [owns, ← numbered_ids, ← numbers, List.map_map]; rfl, k.plain.1⟩, ?_⟩
  have laid : K.batch.Laid := by
    exact (key_tidy (K := K) f.tidy.1 f.tidy.2 (run_twinned hands (let ⟨a, b, h, _⟩ := twins
      ⟨a, b, h _⟩)) k.expands.1 (List.forall_mem_cons.2 ⟨k.weights.sizes.1, List.forall_mem_singleton.2 k.safeguard.sizes.1⟩) k.plain.1).2.2.2.1.2
  intro S G hs m b few lay format _
  obtain ⟨sv, bv, means, seats⟩ := twins
  obtain ⟨⟨first, second⟩, good, near, far⟩ := Key.batch_begun b (f.tidy.apart f.coded).2
  obtain ⟨e, future, shown, words, files, -⟩ := b.given
  obtain rfl : S.parameters = p := e
  have cards : cardCount = M.cards := par.1
  obtain ⟨a₁, a₂, a₃⟩ := k.weights.stacked (by exact (f.budget.once false).1.2.2.1.trans_eq k.weights.sizes.2) first
  obtain ⟨b₁, b₂, b₃⟩ := k.safeguard.stacked (Nat.two_pow_pos 23) second
  obtain ⟨s₁, s₂, s₃⟩ := k.starts f.indexed shown words
  refine .mono (Text.enforced (out := fun _ => []) k.expands.1
    (fun _ _ => by constructor <;> first | rfl | exact List.Subset.refl _) (by constructor <;> first | rfl | exact List.subset_append_right ..)
    (checkedByReaders.den _ le_rfl _ _ <| den_proof (den_stack s₁) (den_stack s₂) (den_startIndex s₃) (means _)) (fun _ _ _ _ _ _ => .nil) nofun
    (sound_batch (cards.trans eight ▸ cut) a₁ b₁ (startsIndex ((cards.trans eight).symm ▸ Matrix.listed_fit) rfl (Program.indexNear laid f.indexed b.rows near)) ⟨by omega, par.2 ▸ .head _⟩ 
      (seats m lay (cards.trans eight) (by rw [Paging, k.plain.2]; nofun) ⟨by simp [classed, k.plain.1]⟩ (far ⟨f.listed.1, f.listed.2.1, f.listed.2.2, rfl⟩))
      (P := fun Q cs => J.b.Format (weightsAt L (S.start wts)) → ServesIf J.met { J.b with data := J.b.data ++ J.E m } (weightsAt L (S.start wts))
        (guardAt L (S.start guardWts)) (Accepting hs (Direct.named Q) fun h => ∀ c ∈ cs, Direct.Passes (Direct.named Q "verdict") c h)) ?_)
    f.tidy.batch.1 (by unfold Key.start; cases K.listing.batch.index <;> (dsimp only [Option.toList, List.map]; decide)) future
    (Key.generates b (congrArg (listedKinds ++ ·) k.kinds)) b.rows fun c m => k.expands.2.imp_right fun h => files ▸ checked K.batch h c m) ?_
  · rintro Q ⟨⟨rfl, rfl, parts, -⟩, h⟩ t t' z
    exact h _ _ _ _ _ _ (few.trans_eq (by rw [requests.V, parts, mul_add, ← k.verdicts]; erw [← slots]; exact congrArg (_ * · + _) (if_pos f.indexed))) (a₂ · ·) b₂
  · rintro _ R ⟨⟨g, g'⟩, Q, cs, ⟨⟨rfl, rfl, parts, -⟩, -⟩, serves, pass⟩
    replace g := a₃ g; replace g' := b₃ g'; rw [b.ground] at g g'
    refine ⟨⟨nofun, List.forall_mem_cons.2 ⟨g, List.forall_mem_singleton.2 g'⟩⟩, ?_⟩
    exact (serves (format (good g))).mono fun a h => accepting (S := fun o h => ∀ c ∈ cs, Direct.Passes o c h) ((ownArrays_eq parts).trans eq)
      (show _ ∈ M.terms.keys from k.terms ▸ List.mem_of_getElem? f.told.1) pass (by erw [← numbers, ← owns, show Outline.terms = _ from k.terms.symm]; exact h)
attribute [local instance] books
theorem BatchKind.shown [M : Model] {X y} (kind : BatchKind seating @body names rows recv L J y) (k : K.Batched seating @body file passes p choices)
    {x : Inputs} (key : x.Keyed passes K N L) (one : ∀ m, ∀ q ∈ J.b.tabs, q.One (J.b.data ++ J.E m) J.b.Format)
    (coherent : ∀ m, Coherent (J.b.data ++ J.E m)) (met : J.met = fun _ => True) : K.listing.Shows N L J X := by
  have eight : M.cards = 8 := (of_decide_eq_true kind.fit.2).2.1.1
  refine k.shown (recv := recv) key.formed eight (.inl rfl) key.checked kind.seats ?_
  intro _; obtain ⟨sv, bv, mv, start, means, -, begins, runs, seats⟩ := kind.twins
  refine ⟨sv, bv, means, fun m lay cards paging _ far => (seats m lay).mono fun Q => .imp_right ?_⟩
  rintro ⟨G, T, _, hears, sched, -⟩ hs u v t t' z few a₂ b₂; replace cards := cards.trans eight.symm
  rw [kind.read.1, kind.read.2, met]
  have := proves_stages (own := Direct.named Q) (all := hs) (stack := #[modelFrame.copy.stacked 1 512 t, guardFrame.copy.stacked 8 guardWidth t', z]) sched hears (coherent m) (one m) cards.symm paging far
    few kind.bare
    (fun _ _ _ _ a b => a.lodged kind.bare kind.fit b kind.named) (u := u) (v := v) fun i q h μ Ω x st => by
      obtain ⟨some, a, k, b, c⟩ := kept_at h
      rw [b]; refine serving_plain some ?_ fun _ _ => ?_ <;> split at c <;> rename_i lt <;> rw [st, c.2]; iterate 2 rfl
      · rw [stocked, if_pos lt, c.1, a, cards]; exact (congrFun (a₂ _ t) _).symm
      · rw [stocked, if_neg lt, c.1, a, cards, eight, ← show 2 ^ 23 / 8 = 2 ^ 20 by decide]; exact (congrFun (b₂ _ t') _).symm
  simp only [← servesIf_true] at this; intro _ _ _ _ _ _ _ _ x y z u; obtain ⟨_, _, e⟩ := begins _
  exact (congrArg (fun m => wp m _ _) (runs ..)).mpr (e ▸ wp_state.1 (this _ _ _ _ _ _ _ _ x y z u)) |> wp_state.2
theorem Inputs.Kinded.shown {x : Inputs} {X} (h : x.Kinded L J) (k : x.Keyed passes K N L) (one : ∀ m, ∀ q ∈ J.b.tabs, q.One (J.b.data ++ J.E m) J.b.Format)
    (coherent : ∀ m, Coherent (J.b.data ++ J.E m)) (met : J.met = fun _ => True) : K.listing.Shows N L J X :=
  let ⟨_, _, _, r, _, _, _, h⟩ := h; let ⟨_, b⟩ := (batched k.key r).1; h.shown b k one coherent met
end Readable
