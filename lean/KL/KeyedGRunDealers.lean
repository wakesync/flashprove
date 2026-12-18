-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunDealers.lean: what the provider as it runs keeps of the single theorem, and dealers that exist. -/
import KL.KeyedGRun
import KL.OnceSchemeEmpty
noncomputable section
namespace KL.Keyed.AsRun.Proof
open KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
theorem hasRoom {Mode} {Admits : Mode → List ClientRequest → Prop} {mode l} (k : Admits mode l) : HasRoom Admits mode l := fun _ m => ⟨l, k, m⟩
section
variable {Mode : Type} (Admits : Mode → List ClientRequest → Prop)
def Sits (mode : Mode) (x : ClientRequest) (slot : ℕ) : Prop := ∃ batch, Admits mode batch ∧ batch[slot]? = some x
/-- A law that names each slot with room, up to a bound on the slots. -/
def reaching (most : Mode → ℕ) : Seating Mode := ⟨fun mode _ => most mode, fun mode x r => if Sits Admits mode x r then r else Classical.epsilon (Sits Admits mode x)⟩
variable {Admits}
theorem reaching_sits {most mode x} (room : HasRoom Admits mode [x]) (r) : Sits Admits mode x ((reaching Admits most).slot mode x r) := by
  obtain ⟨batch, k, m⟩ := room x (List.mem_singleton.2 rfl)
  dsimp only [reaching]; split; · assumption
  exact Classical.epsilon_spec ((List.mem_iff_getElem?.1 m).imp fun _ e => ⟨batch, k, e⟩)
theorem reaching_deals (most) (W S) : Nonempty (Dealer Admits (reaching Admits most) W S) :=
  ⟨⟨fun _ _ mode x r => Classical.epsilon fun batch => Admits mode batch ∧ batch[(reaching Admits most).slot mode x r]? = some x, fun _ _ _ _ room r _ => Classical.epsilon_spec (reaching_sits room r)⟩⟩
theorem reaching_all {most} (short : ∀ mode batch, Admits mode batch → batch.length ≤ most mode) (mode batch slot x) (k : Admits mode batch) (e : batch[slot]? = some x) :
    ∃ r ≤ (reaching Admits most).bound mode x, (reaching Admits most).slot mode x r = slot :=
  ⟨slot, (List.getElem?_eq_some_iff.1 e).1.le.trans (short _ _ k), if_pos ⟨batch, k, e⟩⟩
end
theorem short {files : PublicFiles} {places l} (k : files.Admitted places l) : l.length ≤ files.schedules.slots := by obtain ⟨_, _, _ | _⟩ := files <;> exact k.1
/-- A request may take the place of another at a slot where it has room. -/
theorem admitted_set {files : PublicFiles} {places l batch slot x} (k : files.Admitted places l) (k' : files.Admitted places batch) (e : batch[slot]? = some x) : files.Admitted places (l.set slot x) := by
  have mem := List.mem_of_getElem? e
  obtain ⟨_, _, _ | _⟩ := files
  · exact ⟨by simpa using k.1, fun y m => (List.mem_or_eq_of_mem_set m).elim (k.2 y) (· ▸ k'.2 x mem)⟩
  refine ⟨by simpa using k.1, ?_⟩
  have a := k.2; have b := k'.2
  unfold Says.Further.placed at a b ⊢
  split
  · rename_i z; rw [if_pos z] at a b
    refine ⟨by simpa [System.texts] using a.1, fun t m => ?_⟩
    obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    exact (List.mem_or_eq_of_mem_set my).elim (fun m => a.2 _ (List.mem_map_of_mem m)) (· ▸ b.2 _ (List.mem_map_of_mem mem))
  · rename_i z; rw [if_neg z] at a b
    intro i t m
    by_cases same : slot = i
    · subst same
      refine b slot t ?_
      simp only [System.texts, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at m ⊢
      obtain ⟨y, m, rfl⟩ := m
      rw [List.getElem?_set_self'] at m
      obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 m
      exact ⟨_, e, rfl⟩
    · exact a i t (by simpa only [System.texts, List.getElem?_map, List.getElem?_set_ne same] using m)
theorem fillersDeal (files : PublicFiles) : (∀ {W S} (fill : W → S → files.Places → List ClientRequest), (∀ w s places, files.Admitted places (fill w s places)) → ∀ seating : Seating files.Places,
      (∀ places x, HasRoom files.Admitted places [x] → ∀ r ≤ seating.bound places x, let slot := seating.slot places x r; (∀ w s, slot < (fill w s places).length) ∧ ∃ batch, files.Admitted places batch ∧ batch[slot]? = some x) →
      ∃ dealer : Dealer files.Admitted seating W S, ∀ w s places x r, dealer.batch w s places x r = (fill w s places).set (seating.slot places x r) x) ∧
    (¬files.shared → ∀ places filler, files.Admitted places [filler] → files.Admitted places (List.replicate files.schedules.slots filler) ∧
      ∀ x, HasRoom files.Admitted places [x] → ∀ slot < files.schedules.slots, ∃ batch, files.Admitted places batch ∧ batch[slot]? = some x) := by
  refine ⟨fun fill full seating seats => ⟨⟨fun w s places x r => (fill w s places).set (seating.slot places x r) x, fun w s places x room r le => ?_⟩, fun _ _ _ _ _ => rfl⟩, fun whole places filler k => ?_⟩
  · obtain ⟨lt, batch, k, e⟩ := seats places x room r le
    exact ⟨admitted_set (full w s places) k e, List.getElem?_set_self (lt w s)⟩
  obtain ⟨_, _, _ | _⟩ := files; swap; · exact absurd rfl whole
  have all y (v : _) : PublicFiles.Admitted _ places (List.replicate _ y) := ⟨List.length_replicate.le, fun z m => List.eq_of_mem_replicate m ▸ v⟩
  refine ⟨all _ (k.2 _ (List.mem_singleton.2 rfl)), fun x room slot lt => ?_⟩
  obtain ⟨batch, a, m⟩ := room x (List.mem_singleton.2 rfl)
  exact ⟨_, all x (a.2 x m), by simp [lt]⟩
theorem sameRelation : (∀ pp : Keyed.OneSetup.PublicParameters, (OneSetup.relation pp).holds = pp.relation.holds ∧ ∀ key request, pp.relation.takes key request → (OneSetup.relation pp).takes key request) ∧
    ∀ pp : Keyed.Rooms.PublicParameters, (Rooms.relation pp).holds = pp.relation.holds ∧ ∀ key request, pp.relation.takes key request → (Rooms.relation pp).takes key request :=
  ⟨fun pp => ⟨rfl, fun _ _ => hasRoom (Admits := pp.files.Admitted)⟩, fun pp => ⟨rfl, fun _ _ => hasRoom (Admits := pp.Admitted)⟩⟩
variable [Lifetime]
theorem notEmpty : let Reaches {Mode} (Admits : Mode → List ClientRequest → Prop) (seating : Seating Mode) := ∀ mode batch slot x, Admits mode batch → batch[slot]? = some x → ∃ r ≤ seating.bound mode x, seating.slot mode x r = slot
    (∃ seatings, Nonempty (OneSetup.Runs seatings) ∧ ∀ pp, Reaches pp.files.Admitted (seatings pp)) ∧ ∃ seatings, Nonempty (Rooms.Runs seatings) ∧ ∀ pp, Reaches pp.Admitted (seatings pp) := by
  obtain ⟨rules⟩ := Keyed.Once.OneSetup.notEmpty.1; obtain ⟨rule⟩ := Keyed.Once.Rooms.notEmpty.1
  exact ⟨⟨fun pp => reaching pp.files.Admitted fun _ => pp.files.schedules.slots, ⟨fun pp passes => ⟨0, fun _ => rules pp passes, .sample _ (fun _ => []) fun _ => [], (reaching_deals ..).some⟩⟩, fun _ => reaching_all fun _ _ => short⟩,
    fun pp => reaching pp.Admitted fun m => (pp.room m.1).schedules.slots, ⟨fun pp passes => ⟨0, fun _ => rule pp passes, .sample _ (fun _ => []) fun _ => [], (reaching_deals ..).some⟩⟩, fun _ => reaching_all fun _ _ k => short k.2⟩
end KL.Keyed.AsRun.Proof
