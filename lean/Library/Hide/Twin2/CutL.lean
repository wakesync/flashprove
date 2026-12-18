-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Cf. VCV-io (Copyright (c) 2024, 2025, 2026 Devon Tuma; Copyright (c) 2025, 2026 Quang Dao; Copyright (c) 2026 Oleksandr Vovkotrub; Copyright (c) 2026 VCVio Contributors; Copyright (c) 2026 James Waters; Copyright (c) 2026 Emile; Apache-2.0) for a part.
Hide/Twin2/CutL.lean: what the start ahead cuts beyond the late start: a link whose first attempt is dropped.
-/
import Hide.Twin2.LinkImage

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

theorem stable_inside {K X : Type} [Inhabited X] {q : PMF X} {res : X → PMF X} (h : Stable q res) {l : List K} {m : K} (mem : m ∈ l) :
    Stable (draws q l) fun σ => (res (σ m)).map (Function.update σ m) := fun f => by
  rw [draws_stable q mem f, draws_stable q mem fun σ => ∑' g', ((res (σ m)).map (Function.update σ m)) g' * f g']
  refine tsum_congr fun σ => congrArg _ ?_
  simp only [redraw, tsum_map, Function.update_self, Function.update_idem]
  exact h fun x => f (Function.update σ m x)

theorem kept_salted_iff {Name : Type} [DecidableEq Name] (keys : List HeldKey) (l : List (Held Name)) (ω : At → Digest) (σ σ' : HeldKey → Bytes)
    (h : ∀ entry ∈ l.zipIdx, (entry.1.play (tossesAt ω (At.proof entry.2 false))).result.2 = true) :
    ∀ entry ∈ (((l.map Held.trim).modify 0 (saltHeld keys σ)).modify 1 (saltHeld keys σ')).zipIdx, (heldPlay ω entry.2 entry.1).result.2 = true := by
  rintro ⟨held, i⟩ mem
  have at_ := List.mem_zipIdx_iff_getElem?.1 mem
  have base := (kept_trim l ω).2 h
  simp only [List.getElem?_modify, Option.map_eq_map, Option.map_map, Option.map_eq_some_iff] at at_
  obtain ⟨one, found, rfl⟩ := at_
  have := base (one, i) (List.mem_zipIdx_iff_getElem?.2 found)
  dsimp only [Function.comp]
  split_ifs with a b b
  · omega
  all_goals first | exact this | (rw [heldPlay, play_saltHeld]; exact this)

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {later : LinkStrategies protocol Secrets Tape} {leak admits bounds} {hides : honest.Hides leak admits bounds} {links opens : ℕ}
  (linked : honest.HidesLinks later hides links opens) {sizes} (formL : honest.FormLinks later links admits sizes) {secrets : Secrets} {string} (starts : honest.Starts secrets string)
  {S : Finset At} (cells : ∀ i < 2, ∀ k < sizes.moves, ∀ j < 2 ^ 97, At.proof i false (.cell k j) ∈ S)

include cells in
theorem fair_link {m : ℕ} (mem : m ∈ List.range' 1 links) : FairAhead (coinFrame honest (labelsLaw links S) fun ω => coinsBy honest ω.1 ω.2 m) sizes.moves := by
  have ne : m ≠ 0 := by have := (List.mem_range'_1.1 mem).1; omega
  refine fairAhead_of honest _ _ fun i two k hk j hj => ⟨fun d ω => (ω.1, Function.update ω.2 m (Function.update (ω.2 m) (At.proof i false (.cell k j)) d)), ?_, fun d ω s => ?_, fun d ω => ?_⟩
  · have := Stable.snd (labLaw S) (stable_inside (labLaw_stable (cells i two k hk j hj)) mem)
    simp only [relabel, PMF.map_comp] at this
    unfold labelsLaw
    convert this
    refine Prod.ext rfl (funext fun n => ?_)
    by_cases e : n = m
    · simp only [e, Function.comp_apply, Function.update_self]
      congr!
    · simp [e]
  · simp only [coinsBy, if_neg ne, coinsAt, coinsOf_join, and_self]
  · simp only [coinsBy, if_neg ne, coinsAt, coinsOf_join, Function.update_self]
    funext k' j'
    simp only [coinsOf]
    by_cases ek : k' = k
    · subst ek
      by_cases ej : j' = j <;> simp [ej]
    · simp [ek]

include linked formL starts cells in
/-- **The cut ahead** (γ). -/
theorem startAS_cut (v S' side keys) : startAS honest later links v secrets string S keys none ≤ (makerSL honest later links v secrets string S S' side keys).start none + links * hides.abort string := by
  have at_ {α β : Type} (p : PMF α) (k : α → PMF β) (y : β) : p.bind k y = avg p fun a => k a y := PMF.bind_apply ..
  have sum {α : Type} (p : PMF α) (f g : α → ℝ≥0∞) : avg p (fun a => f a + g a) = avg p f + avg p g := by simp only [avg, mul_add, ENNReal.tsum_add]
  have sums {α : Type} (p : PMF α) (f : ℕ → α → ℝ≥0∞) (s : Finset ℕ) : avg p (fun a => ∑ m ∈ s, f m a) = ∑ m ∈ s, avg p (f m) := by
    simp only [avg, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  have late : withAhead (makerSL honest later links v secrets string S S' side keys).start (aheadDrawsS later links keys S) none = (makerSL honest later links v secrets string S S' side keys).start none := by
    rw [withAhead, at_]
    simp only [mapFile_none, avg_const]
  let drop (m : ℕ) (ω : (At → Digest) × (ℕ → At → Digest)) (y : T.Randomness × later.Fresh) : ℝ≥0∞ :=
    if (honest.atLink later m).KeptOffline honest.first secrets string (coinsBy honest ω.1 ω.2 m) y then 0 else 1
  have each (m) (mem : m ∈ Finset.Icc 1 links) : avg (labelsLaw links S) (fun ω => avg (aheadLaw honest later links) fun x => drop m ω (x.1, x.2 m)) ≤ hides.abort string := by
    have inside : m ∈ Set.Icc 1 links := Finset.mem_Icc.1 mem
    have listed : m ∈ List.range' 1 links := List.mem_range'_1.2 ⟨inside.1, by have := inside.2; omega⟩
    have := (first_lost (linked.after m inside) (coinFrame (honest.atLink later m) (labelsLaw links S) fun ω => coinsBy honest ω.1 ω.2 m) (formL.after m inside).toSmall
      (by
        intro seals i two k hk j hj
        exact fair_link (honest := honest) cells listed seals i two k hk j hj) (secrets := secrets) (string := string) starts).trans (linked.abort m inside string)
    simp only [keptLaw_none] at this
    refine le_trans (avg_mono _ fun ω _ => le_of_eq ?_) this
    rw [aheadLaw, avg_bind]
    erw [lawOf_atLink, avg_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [avg_map, avg_map]
    exact draws_at _ (fun f => drop m ω (r, f)) listed
  rw [← late, withAheadS_eq, startAS, at_]
  erw [at_]
  refine le_trans (avg_mono _ fun ω _ => ?_) ((sum _ _ fun ω => ∑ m ∈ Finset.Icc 1 links, avg (aheadLaw honest later links) fun x => drop m ω (x.1, x.2 m)).trans_le (add_le_add_right ?_ _))
  · rw [at_]
    erw [at_]
    rw [← sums, ← sum]
    refine avg_mono _ fun x _ => ?_
    rw [at_]
    erw [at_]
    rw [← avg_add_const]
    refine avg_mono _ fun σ₀ _ => ?_
    rw [at_]
    erw [at_]
    rw [← avg_add_const]
    refine avg_mono _ fun σ _ => ?_
    simp only [startV, mapFile_none, fileV]
    by_cases all : ∀ m ∈ List.range' 1 links, (honest.atLink later m).KeptOffline honest.first secrets string (coinsBy honest ω.1 ω.2 m) (x.1, x.2 m)
    · have ok : linksOk honest (dataOf honest ω.1 ω.2 (familySalted honest later secrets string links (coinsBy honest ω.1 ω.2) keys x σ₀ σ).2) := fun m y hy => by
        rw [dataOf_salted] at hy
        simp only [onList] at hy
        split_ifs at hy with mem
        · obtain rfl := Option.some.inj hy
          have kept := all m mem
          rw [coinsBy, if_neg (by have := (List.mem_range'_1.1 mem).1; omega)] at kept
          exact kept_salted_iff keys _ _ _ _ kept
        · cases hy
      refine le_self_add.trans' (le_of_eq (Eq.trans ?_ (mapFile_none _ _).symm))
      exact congrArg (fun o => PMF.pure o none) (@if_congr _ _ _ (_) (_) _ _ _ _ (and_iff_left ok) rfl rfl)
    · obtain ⟨m, mem, no⟩ : ∃ m ∈ List.range' 1 links, ¬ (honest.atLink later m).KeptOffline honest.first secrets string (coinsBy honest ω.1 ω.2 m) (x.1, x.2 m) := by
        by_contra none
        exact all fun m mem => by_contra fun no => none ⟨m, mem, no⟩
      have := List.mem_range'_1.1 mem
      exact (PMF.coe_le_one _ _).trans (le_add_left (le_trans (if_neg no).ge (Finset.single_le_sum (f := fun m => drop m ω (x.1, x.2 m)) (fun _ _ => zero_le) (Finset.mem_Icc.2 ⟨this.1, by omega⟩))))
  · rw [sums]
    exact (Finset.sum_le_card_nsmul _ _ _ each).trans (by simp)

end FlashProve.Compiler.Twin2
