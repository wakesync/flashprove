-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The batch of a class serves all who accept. -/
import Direct.ClassRun
import Direct.ClassStages
import Direct.BatchShown
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Spec Direct Roll Model
variable {C : Menu.Class} {Y recv L} {J : Roll.Job}
theorem Direct.BatchDone.mono [Setting] [Outline] {f g S S' P y} (h : ∀ Q, S Q → S' Q) : BatchDone f g S P y → BatchDone f g S' P y :=
  .imp_right (.imp fun Q => .imp_left (h Q))
theorem Frame.copy_rows [Setting] {f : Frame} {word t n} (e : f.cards = n) : (f.copy.oracle word t).rows = n * f.rows.sum := e ▸ rfl
theorem ClassKind.sound [S : Setting] (kind : ClassKind C Y recv L J) (sets : C.Sets) {m u u₀ g hs file} (member : C.Member Y L J.b.Format u₀)
    (lay : S.layout = J.lay m) (one : ∀ q ∈ J.b.tabs, q.One (J.b.data ++ J.E m) J.b.Format) (coherent : Coherent (J.b.data ++ J.E m)) :
    let _ := C.ends; let f := (C.frame Y).copy; f.Parted 1 ∧ C.guard.copy.Parted 8 → (∀ a t, stackRows (f.stacked 1 a t) = u) →
    (∀ a t, stackRows (C.guard.copy.stacked 8 a t) = g) → (f.Good 1 → u = u₀) → IndexNear S.rows → S.parameters.folds = 1 → Distant →
    hs.length ≤ C.ends.slots * volume C.names * (42 + verdicts) → wp (C.runV Y file) .start fun y _ => BatchDone f C.guard.copy (·.Like C.names C.rows recv)
      (fun Q cs => u = u₀ → ServesBranch { J.b with data := J.b.data ++ J.E m } (weightsAt L u) (guardAt L g)
        (Accepting hs (named Q) fun h => ∀ c ∈ cs, Passes (named Q "verdict") c h)) y := by
  intro _ f parted first second good near folds far few
  obtain ⟨_, lodges, functions⟩ := kind sets; obtain ⟨eight, p, par, cards⟩ := id sets; replace cards : cardCount = 8 := (congrArg (·.cards) par).trans cards
  have share : S.parameters.share = C.share := congrArg (·.share) par
  refine wp_then (wp_stackV parted.1) ?_; rintro a _ ⟨rfl, pa⟩
  refine wp_then (wp_stackV parted.2) ?_; rintro b _ ⟨rfl, pb⟩
  refine wp_then (startsIndex (cards ▸ Matrix.listed_fit) rfl near _ fine_first) fun i s ⟨gains, index⟩ => wp_bind
    ((Menu.Class.gives_plan sets (functions _ member m lay) lodges.shaped _).wp fun x n le ⟨like, keeps, G, T, _, hears, _, r, _, l, P⟩ => ?_)
  unfold V.classOnly; split; swap; · exact wp_bind wp_fail
  have fine := (gains.fine.more le).fine
  refine wp_mono (wp_proveBatch (Seated := (· = x.seating)) (base := n) ⟨by omega, folds ▸ .head _⟩ (wp_pure ⟨rfl, pa⟩) (wp_pure ⟨rfl, pb⟩) gains.pending
    (wp_pure ⟨le_rfl, .refl fine, index⟩) (.pure rfl) ?_ ?_) fun _ _ => .mono fun _ e => e.symm ▸ like
  · rintro _ rfl t t' z; obtain ⟨_, z₀⟩ := P.tensors (u := u₀) (g := g); obtain ⟨θ, z⟩ := P.tensors (u := u) (g := g)
    exact P.proves (θ := θ) hears keeps coherent one ⟨eight, cards⟩ (lodges.sane _ member).2 far (by rwa [requests.V, like.1, like.2.2.1, Nat.div_one])
      (lodges.lodged _ _ _ _ _ _ _ P.filed P.low member z₀) (by rintro rfl; exact ⟨member.1.1, lodges.lodged _ _ _ _ _ _ _ P.filed P.low member z⟩) ⟨rfl, rfl⟩
      (by rwa [← first 512 t, ← second guardWidth t'] at z)
  · rintro _ ⟨⟩ o t ⟨z, k, e, limbs⟩
    refine hasWords (u := u₀) (run := 2 ^ 25) k (limbs ▸ one_pos) (by rw [e, cards]; rfl) (by rw [e, cards, share, Frame.copy_rows (n := 8) eight]; exact P.words)
      (by rw [cards, share]; exact member.2) fun rows l _ => ?_
    rw [← good (e ▸ rows :), ← first 0 t, stackRows, e]; rfl
theorem ClassKind.shown (kind : ClassKind C Y recv L J) {K : Key} {N X passes q file choices} (k : K.OfClass C Y) (w : K.Worded)
    (gives : (C.text Y file q).Gives choices passes K.batch) (f : K.listing.blinded.Formed N L) (laid : K.listing.blinded.batch.Laid)
    (checked : ∀ P, passes P → ∀ c ∈ P.circuit, c.compiles (P.handed c) P.data (N.files c.file))
    (some : ∃ u, J.b.Format (weightsAt L u) ∧ Tidy L.tidy u) (one : ∀ m, ∀ q ∈ J.b.tabs, q.One (J.b.data ++ J.E m) J.b.Format)
    (coherent : ∀ m, Coherent (J.b.data ++ J.E m)) : K.listing.ShowsWorded N L J X := by
  let _ := C.ends; obtain ⟨shape, eq, numbers⟩ := k.numbered
  obtain ⟨d, expands, law⟩ : ∃ direct, let z : Text := { C.text Y file q with parameters.direct := direct }
      z.expand choices = .ok K.batch ∧ ∀ c ∈ K.batch.circuit, direct ∨ c.compiles (K.batch.handed c) K.batch.data (N.files c.file) :=
    gives.elim (fun h => ⟨false, h.1, fun c m => .inr (checked _ h.2 c m)⟩) fun h => ⟨true, h, fun _ _ => .inl rfl⟩
  set z : Text := { C.text Y file q with parameters.direct := d }
  refine ⟨z.parameters, z.future choices, ⟨by erw [← numbered_ids, ← numbers, List.map_map]; rfl, rfl⟩, ?_⟩
  intro B T S G hs m b few lay format
  obtain ⟨⟨first, second⟩, good, near, far⟩ := Key.batch_begun b (f.tidy.apart f.coded).2
  obtain ⟨e, future, shown, words, files, -⟩ := b.given
  obtain ⟨a₁, a₂, a₃⟩ := k.weights.stacked (Nat.two_pow_pos 28) first
  obtain ⟨b₁, b₂, b₃⟩ := k.safeguard.stacked (Nat.two_pow_pos 23) second
  obtain ⟨u, member, same⟩ : ∃ u, (J.b.Format (weightsAt L u) ∧ Tidy L.tidy u) ∧ ((C.frame Y).copy.Good 1 → S.start wts = u) := by
    by_cases g : (C.frame Y).copy.Good 1
    · replace g := a₃ g; rw [b.ground] at g; exact ⟨_, format (good g), fun _ => rfl⟩
    · exact some.imp fun _ h => ⟨h, (absurd · g)⟩
  have near := Program.indexNear laid f.indexed b.rows near; have gen := Key.generates b (congrArg (listedKinds ++ ·) k.kinds)
  refine ⟨C.wordsIn Y u, ?_⟩
  let S' := S.withWords C.share (C.wordsIn Y u)
  replace e : S'.parameters = z.parameters := congrArg ({ · with share := C.share }) e
  refine .mono (Text.enforced (out := fun _ => []) (by rw [e]; exact expands)
    (fun _ _ => by constructor <;> first | rfl | exact List.Subset.refl _) (by constructor <;> first | rfl | exact List.subset_append_right ..)
    (den_app checkedByReaders.den (Menu.Class.den_run (k.starts f.indexed (fun _ i => .inr (shown.ge i)) words))) (fun _ _ _ _ _ _ => .nil) nofun
    (sound_checked (kind.sound ⟨k.cards, z.parameters, e, k.cards⟩ (hs := hs) ⟨member, ?_⟩ lay (one m) (coherent m) ⟨a₁, b₁⟩ a₂ b₂ same near (congrArg (·.folds) e)
      (far ⟨f.listed.1, f.listed.2.1, f.listed.2.2, rfl⟩) (few.trans_eq (by rw [mul_add, ← k.verdicts, ← k.slots]; exact congrArg (_ * · + _) (if_pos f.indexed)))))
    w.2.2.tidy (by unfold Start.worded Key.start; cases K.batch.index <;> (dsimp only [Option.toList, List.map]; decide)) (future.trans (by rw [e]; rfl))
    gen (@b.rows :) (by rw [e]; exact files ▸ law)) ?_
  · exact (if_pos (bne_iff_ne.2 C.share_pos)).trans (Function.update_self ..)
  · rintro _ R ⟨⟨g, g'⟩, Q, cs, ⟨names, rows, parts, -⟩, serves, pass⟩
    have a := a₃ g; replace g' := b₃ g'; rw [b.ground (S := S)] at a g'
    exact ⟨⟨nofun, List.forall_mem_cons.2 ⟨a, List.forall_mem_singleton.2 g'⟩⟩, (serves (same g)).mono fun a h => accepting (S := fun o h => ∀ c ∈ cs, Passes o c h)
      ((ownArrays_eq parts).trans (names ▸ rows ▸ eq)) (show _ ∈ C.terms.keys from k.terms ▸ List.mem_of_getElem? f.told.1) pass
      (by erw [← numbers]; nth_rw 2 [show Outline.terms = _ from k.terms.symm]; exact h)⟩
end Readable
