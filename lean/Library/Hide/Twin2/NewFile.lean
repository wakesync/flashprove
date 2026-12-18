-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/NewFile.lean: a file's inputs are new and differ. The inputs are laid out as others, questions at states, inputs of trees without labels, and joints;
the last three are bounded here, the others are left to the file's own page.
About definitions, not programs.
-/
import Hide.Twin2.Fixed

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler Addr FlashProve.Compiler.Twin

variable {V T A : Type} {g : Grove V T A} {p : PMF V} {l : List (T × ℕ)} {S : Finset A} {trees : List T} {pos : Finset (T × ℕ × ℕ)} {N n : ℕ} {δ : ℝ≥0∞}

/-- The labels last. -/
theorem drawn_assoc (E : Set (Drawn V T A)) :
    eventProbability (drawn p l S) E = eventProbability (both (both p (draws (lawOf (drawBytes 32)) l)) (labLaw S)) {z | (z.1.1, z.1.2, z.2) ∈ E} := by
  simp only [event_eq, Twin.drawn, both, tsum_bind, tsum_map]
  rfl

theorem assoc_pos {z : (V × (T × ℕ → Bytes)) × (A → Digest)} (h : both (both p (draws (lawOf (drawBytes 32)) l)) (labLaw S) z ≠ 0) : drawn p l S (z.1.1, z.1.2, z.2) ≠ 0 := by
  obtain ⟨a, b⟩ := both_pos h
  obtain ⟨c, d⟩ := both_pos a
  exact (PMF.mem_support_bind_iff ..).2 ⟨_, c, (PMF.mem_support_map_iff ..).2 ⟨(z.1.2, z.2), (PMF.mem_support_bind_iff ..).2 ⟨_, d, (PMF.mem_support_map_iff ..).2 ⟨_, b, rfl⟩⟩, rfl⟩⟩

/-- An input of a use that no tree has; if it begins with a state, then with 32 zero bytes. -/
def Other (x : BitString) : Prop := ∃ u b, u < 128 ∧ u ∉ [1, 16, 18] ∧ x = bits (tagged u b) ∧ ∀ s ∈ owner x, s = littleEndian 32 0

/-- The letters of a layout: all trees with joints, the addresses of states, the other inputs and the questions at states. -/
structure Layout (g : Grove V T A) where
  wood : V → (g.coins → Digest) → Wood A
  state : V → (g.coins → Digest) → ℕ → A
  others : Drawn V T A → List BitString
  asked : Drawn V T A → List BitString

/-- The inputs are laid out so at z. -/
structure Layout.At (L : Layout g) (trees : List T) (S : Finset A) (N n : ℕ) (inputs : List BitString) (z : Drawn V T A) : Prop where
  kept : g.kept z.1 (coinsIn g.coins z.2.2)
  wood : (L.wood z.1 (coinsIn g.coins z.2.2)).Ok S g.coins N
  few : (g.fixedIn trees z).length ≤ N
  perm : inputs.Perm (L.others z ++ L.asked z ++ g.fixedIn trees z ++ (L.wood z.1 (coinsIn g.coins z.2.2)).joints.map (jointIn z.2.2))
  others : ∀ x ∈ L.others z, Other x
  owned : ∀ x ∈ L.asked z, ∃ k < n, L.state z.1 (coinsIn g.coins z.2.2) k ∈ S ∧ L.state z.1 (coinsIn g.coins z.2.2) k ∉ g.coins ∧
    owner x = some (digestBytes (z.2.2 (L.state z.1 (coinsIn g.coins z.2.2) k)))
  meet : ¬ (L.asked z).Nodup → ∃ k < n, ∃ k' < n, L.state z.1 (coinsIn g.coins z.2.2) k ≠ L.state z.1 (coinsIn g.coins z.2.2) k' ∧ L.state z.1 (coinsIn g.coins z.2.2) k' ∈ S ∧
    L.state z.1 (coinsIn g.coins z.2.2) k' ∉ g.coins ∧ z.2.2 (L.state z.1 (coinsIn g.coins z.2.2) k) = z.2.2 (L.state z.1 (coinsIn g.coins z.2.2) k')

theorem fixedIn_coins {z z' : Drawn V T A} (a : z'.1 = z.1) (b : z'.2.1 = z.2.1) (c : coinsIn g.coins z'.2.2 = coinsIn g.coins z.2.2) : g.fixedIn trees z' = g.fixedIn trees z := by
  simp only [Grove.fixedIn, Grove.fixedOf, a, b, c]

/-- Labels that have the given coins. -/
def withCoins (C : Set A) (c : C → Digest) : A → Digest := fun a => if h : a ∈ C then c ⟨a, h⟩ else default

theorem coins_with (C : Set A) (c : C → Digest) : coinsIn C (withCoins C c) = c := funext fun a => dif_pos a.2

variable (L : Layout g) (inputs : Drawn V T A → List BitString) {E : Set (Drawn V T A)}

/-- **A given string is rarely an input of the file.** -/
theorem file_new (ok : g.Ok p l trees pos N δ) (laid : ∀ z ∈ E, drawn p l S z ≠ 0 → L.At trees S N n (inputs z) z) (x : BitString) :
    eventProbability (drawn p l S) {z | z ∈ E ∧ x ∈ inputs z} ≤
      eventProbability (drawn p l S) {z | z ∈ E ∧ x ∈ L.others z} + (n / 2 ^ 256 + ((trees.length / 2 ^ 256 + pos.card * δ) + N / 2 ^ 512)) := by
  refine (event_or _ (E' := {z | z ∈ E ∧ (x ∈ L.asked z ∨ x ∈ g.fixedIn trees z ∨ x ∈ (L.wood z.1 (coinsIn g.coins z.2.2)).joints.map (jointIn z.2.2))}) fun z h nz => ?_).trans (add_le_add le_rfl ?_)
  · have := (laid z h.1 nz).perm.subset h.2
    simp only [List.mem_append, or_assoc] at this
    exact this.imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)
  refine (event_or _ (E := {z | z ∈ E ∧ x ∈ L.asked z}) (E' := {z | z ∈ E ∧ (x ∈ g.fixedIn trees z ∨ x ∈ (L.wood z.1 (coinsIn g.coins z.2.2)).joints.map (jointIn z.2.2))})
    fun z h _ => h.2.imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)).trans (add_le_add ?_ ?_)
  · rw [drawn_assoc]
    exact labels_new (fun v c => L.state v.1 c) n (fun _ _ => owner x) fun z h nz => (laid _ h.1 (assoc_pos nz)).owned x h.2
  refine (event_or _ (E := {z | g.kept z.1 (coinsIn g.coins z.2.2) ∧ x ∈ g.fixedIn trees z}) (E' := {z | z ∈ E ∧ x ∈ (L.wood z.1 (coinsIn g.coins z.2.2)).joints.map (jointIn z.2.2)})
    fun z h nz => h.2.imp (⟨(laid z h.1 nz).kept, ·⟩) (⟨h.1, ·⟩)).trans (add_le_add (ok.fixed_new x) ?_)
  rw [drawn_assoc]
  refine (joints_new (N := N) (M := 1) (fun v c => L.wood v.1 c) (fun _ _ => [x]) fun z h nz => ⟨(laid _ h.1 (assoc_pos nz)).wood, le_rfl, ?_⟩).trans (by simp)
  obtain ⟨y, a, e⟩ := List.mem_map.1 h.2
  exact ⟨y, a, List.mem_singleton.2 e⟩

theorem fixed_form {z : Drawn V T A} (ok : g.Ok p l trees pos N δ) (nz : drawn p l S z ≠ 0) (k : g.kept z.1 (coinsIn g.coins z.2.2)) {x : BitString} (m : x ∈ g.fixedIn trees z) :
    (∃ b, Even b.length ∧ x = bits b) ∨ ∃ u ∈ [1, 16], ∃ b, x = bits (tagged u b) := by
  obtain ⟨t, -, m⟩ := List.mem_flatMap.1 m
  obtain ⟨e, me, rfl⟩ := List.mem_map.1 m
  obtain ⟨s, hs, q, lt, ⟨_, _, -, rfl⟩ | ⟨j, b, bare, eb, -⟩⟩ := Grove.fixed_cases me
  · exact .inr ⟨1, by simp, _, rfl⟩
  · rcases part_form bare ((ok.form _ _ (both_pos nz).1 k t s hs).2.1 q lt) with ⟨ev, f⟩ | f <;> rw [eb, f]
    exacts [.inl ⟨b, ev, rfl⟩, .inr ⟨16, by simp, b, rfl⟩]

/-- **Two inputs of the file rarely meet.** -/
theorem file_apart (ok : g.Ok p l trees pos N δ) (laid : ∀ z ∈ E, drawn p l S z ≠ 0 → L.At trees S N n (inputs z) z) :
    eventProbability (drawn p l S) {z | z ∈ E ∧ ¬ (inputs z).Nodup} ≤
      eventProbability (drawn p l S) {z | z ∈ E ∧ ¬ (L.others z).Nodup} + (n / 2 ^ 256 + (n * (n / 2 ^ 256) +
        ((N * trees.length / 2 ^ 256 + (pos.card.choose 2 : ℕ) * δ) + (N * (N / 2 ^ 512) + N * (N / 2 ^ 512))))) := by
  let J (z : Drawn V T A) := (L.wood z.1 (coinsIn g.coins z.2.2)).joints.map (jointIn z.2.2)
  have cases : ∀ z ∈ E, drawn p l S z ≠ 0 → ¬ (inputs z).Nodup → ¬ (L.others z).Nodup ∨ (∃ x ∈ L.others z, x ∈ L.asked z) ∨ ¬ (L.asked z).Nodup ∨
      ¬ (g.fixedIn trees z).Nodup ∨ ¬ (J z).Nodup ∨ ∃ x ∈ g.fixedIn trees z, x ∈ J z := fun z m nz dup => by
    have a := laid z m nz
    by_contra no
    simp only [not_or, not_not, not_exists, not_and] at no
    obtain ⟨n1, n2, n3, n4, n5, n6⟩ := no
    have own : ∀ x ∈ L.asked z, owner x ≠ none := fun x h e => by obtain ⟨k, -, -, -, o⟩ := a.owned x h; rw [e] at o; cases o
    have jo : ∀ x ∈ J z, (∃ b, Even b.length ∧ x = bits b) ∨ ∃ b, x = bits (tagged 18 b) := fun x h => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 h
      obtain ⟨b, ev, e | e⟩ := y.2.input_form y.1.1 (tl fun l => z.2.2 (y.1.2 l))
      exacts [.inl ⟨b, ev, e⟩, .inr ⟨b, e⟩]
    refine dup (a.perm.nodup_iff.2 (List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2 ⟨n1, n3, fun x h y h' e => n2 x h (e ▸ h')⟩, n4, fun x h y h' e => ?_⟩, n5, fun x h y h' e => ?_⟩))
    · subst e
      rcases List.mem_append.1 h with h | h
      · obtain ⟨u, b, lt, no, rfl, -⟩ := a.others x h
        rcases fixed_form ok nz a.kept h' with ⟨c, ev, e⟩ | ⟨v, hv, c, e⟩
        · exact tagged_even ev (bits_inj e)
        · obtain rfl := (tagged_use lt (by simp at hv; omega) (bits_inj e)).1
          simp at hv no; omega
      · refine own x h ?_
        rcases fixed_form ok nz a.kept h' with ⟨c, ev, rfl⟩ | ⟨v, hv, c, rfl⟩
        · exact owner_even ev
        · exact owner_other (by simp at hv; omega) (by simp [stateUses] at hv ⊢; omega) _
    · subst e
      rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨u, b, lt, no, rfl, -⟩ := a.others x h
          rcases jo _ h' with ⟨c, ev, e⟩ | ⟨c, e⟩
          · exact tagged_even ev (bits_inj e)
          · obtain rfl := (tagged_use lt (by norm_num) (bits_inj e)).1
            simp at no
        · obtain ⟨y, -, rfl⟩ := List.mem_map.1 h'
          exact own _ h (jointIn_owner y)
      · exact n6 x h h'
  refine (event_or _ (E := {z | z ∈ E ∧ ¬ (L.others z).Nodup}) (E' := {z | z ∈ E ∧ ((∃ x ∈ L.others z, x ∈ L.asked z) ∨ ¬ (L.asked z).Nodup ∨ ¬ (g.fixedIn trees z).Nodup ∨ ¬ (J z).Nodup ∨ ∃ x ∈ g.fixedIn trees z, x ∈ J z)})
    fun z h nz => (cases z h.1 nz h.2).imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)).trans (add_le_add le_rfl ?_)
  refine (event_or _ (E := {z | z ∈ E ∧ ∃ x ∈ L.others z, x ∈ L.asked z}) (E' := {z | z ∈ E ∧ (¬ (L.asked z).Nodup ∨ ¬ (g.fixedIn trees z).Nodup ∨ ¬ (J z).Nodup ∨ ∃ x ∈ g.fixedIn trees z, x ∈ J z)})
    fun z h _ => h.2.imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)).trans (add_le_add ?_ ?_)
  · rw [drawn_assoc]
    refine labels_new (fun v c => L.state v.1 c) n (fun _ _ => some (littleEndian 32 0)) fun z h nz => ?_
    obtain ⟨x, a, b⟩ := h.2
    obtain ⟨k, lt, s, c, o⟩ := (laid _ h.1 (assoc_pos nz)).owned x b
    obtain ⟨_, _, -, -, -, zero⟩ := (laid _ h.1 (assoc_pos nz)).others x a
    exact ⟨k, lt, s, c, congrArg some (zero _ o).symm⟩
  refine (event_or _ (E := {z | z ∈ E ∧ ¬ (L.asked z).Nodup}) (E' := {z | z ∈ E ∧ (¬ (g.fixedIn trees z).Nodup ∨ ¬ (J z).Nodup ∨ ∃ x ∈ g.fixedIn trees z, x ∈ J z)})
    fun z h _ => h.2.imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)).trans (add_le_add ?_ ?_)
  · rw [drawn_assoc]
    exact labels_apart (fun v c => L.state v.1 c) n fun z h nz => (laid _ h.1 (assoc_pos nz)).meet h.2
  refine (event_or _ (E := {z | g.kept z.1 (coinsIn g.coins z.2.2) ∧ ¬ (g.fixedIn trees z).Nodup}) (E' := {z | z ∈ E ∧ (¬ (J z).Nodup ∨ ∃ x ∈ g.fixedIn trees z, x ∈ J z)})
    fun z h nz => h.2.imp (⟨(laid z h.1 nz).kept, ·⟩) (⟨h.1, ·⟩)).trans (add_le_add ok.fixed_apart ?_)
  refine (event_or _ (E := {z | z ∈ E ∧ ¬ (J z).Nodup}) (E' := {z | z ∈ E ∧ ∃ x ∈ g.fixedIn trees z, x ∈ J z}) fun z h _ => h.2.imp (⟨h.1, ·⟩) (⟨h.1, ·⟩)).trans (add_le_add ?_ ?_)
  · rw [drawn_assoc]
    exact joints_apart (fun v c => L.wood v.1 c) fun z h nz => ⟨(laid _ h.1 (assoc_pos nz)).wood, h.2⟩
  · rw [drawn_assoc]
    refine joints_new (fun v c => L.wood v.1 c) (fun v c => g.fixedIn trees (v.1, v.2, withCoins g.coins c)) fun z h nz => ?_
    have e : g.fixedIn trees (z.1.1, z.1.2, withCoins g.coins (coinsIn g.coins z.2)) = g.fixedIn trees (z.1.1, z.1.2, z.2) := fixedIn_coins rfl rfl (coins_with _ _)
    obtain ⟨x, a, b⟩ := h.2
    obtain ⟨y, c, rfl⟩ := List.mem_map.1 b
    exact ⟨(laid _ h.1 (assoc_pos nz)).wood, e ▸ (laid _ h.1 (assoc_pos nz)).few, y, c, e ▸ a⟩

end HashCore.Hide.Twin2
