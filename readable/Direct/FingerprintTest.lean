-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 3 of the fingerprint. -/
import Direct.FingerprintSteps
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable
open KL hiding State
open Finset Direct
variable [Setting] {s : State}
local notation "c" => Setting.parameters.cards

theorem Direct.sum_numbered (dvd : c ∣ 128) (f : ℕ → ℕ → ℕ → F) :
    ∑ card ∈ range c, ∑ i ∈ range (128 / c), f (128 / c * card + i) card i = ∑ j ∈ range 128, f j (j / (128 / c)) (j % (128 / c)) := by
  rw [sum_divMod, Nat.mul_div_cancel' dvd]
abbrev Direct.Owed := Table.V × ArrV × LeafV × LeafV × ArrV
/-- A term that the caller owes. -/
def Direct.Owed.value (x : Owed) (θ : Tabs F) : F := x.1.slab.weigh c x.2.1 (x.2.2.1 [·]) (x.2.2.2.1 [·]) (x.2.2.2.2 [·]) θ
namespace Fingerprint.V
variable (f : Fingerprint.V)
/-- There are polynomials enough, and no table is coded unless that is waived. -/
structure Sized (plainly : Prop := True) : Prop where
  b1 : 4096 ≤ f.polynomials.b1.1
  c1 : c ≤ f.polynomials.c1.1
  each : ∀ t ∈ f.slabs, (∀ a < t.A, a / 4096 < f.polynomials.b2.1) ∧ t.rows / 2 ≤ f.polynomials.d.1 ∧ t.first + t.J1 * t.J2 ≤ f.polynomials.c2.1
  plain : plainly → ∀ t ∈ f.tables, t.forms = []
/-- Forms and planes have room in the rows. -/
def Roomy : Prop := ∀ t ∈ f.tables, t.forms ≠ [] → 2 ∣ t.slab.rows ∧ t.toTable.slots * t.toTable.width ≤ t.slab.rows ∧ t.toTable.slots * t.forms.length ≤ t.slab.rows
/-- θ' is what is printed of θ. -/
def Codes (θ θ' : Tabs F) : Prop := ∀ t ∈ f.tables, ∀ card < c, ∀ j1 < t.slab.J1, ∀ a < t.slab.A, ∀ j2 < t.slab.J2, ∀ row < t.slab.rows, ∀ lane < 32,
  t.slab.entry θ' card j1 a j2 row lane = t.code (t.slab.entry θ card j1 a j2 · lane) row
def Reads : Prop := f.N.Reads ∧ f.parities.Squared (128 / c) 1 ∧ f.halves.Reads
/-- What step 3 tests. -/
def Tested (μ : Meanings) (θ : Tabs F) : Prop := gridAt 6 384 (f.N.at μ) f.point = printAt f.slabs c f.coins θ (f.point [0]) (f.point [1]) ∧
  ∀ j < 128, reduced 6 384 (f.N.at μ 1 [·, ·]) j = f.parities.numbered μ 0 j + 2 * f.halves.numbered μ 0 j
def width : ℕ := reducedWidth 6 384 (128 ^ 5 * 32 * c * (f.slabs.map fun t => t.J1 * t.A * t.J2 * t.rows).sum)
/-- What an honest prover lays. -/
def Laid (μ : Meanings) (θ : Tabs F) : Prop := let N := trueN f.slabs c f.coins θ
  (∀ h < 6, ∀ i < 384, f.N.at μ 1 [h, i] = N.co h i) ∧
  ∀ j < 128, f.parities.numbered μ 0 j = digitOfReduced 6 384 N j 0 ∧ f.halves.numbered μ 0 j = halfOfReduced 6 384 N j
variable {f} {μ : Meanings} {θ : Tabs F}
section
variable (coins : f.coins.All fun b => ∀ l, IsBit (b l)) (bits : ∀ t ∈ f.slabs, t.Bits c θ)
include coins bits
theorem Tested.spell (h : f.Tested μ θ) (narrow : f.width ≤ 126)
    (tells : PointTells 6 384 (f.N.at μ 1 [·, ·]) (trueN f.slabs c f.coins θ) (f.point [0]) (f.point [1])) (odd : ∀ j < 128, IsBit (f.parities.numbered μ 0 j))
    (small : ∀ j < 128, ∃ n : ℤ, |n| ≤ 2 ^ (f.width - 1) ∧ f.halves.numbered μ 0 j = n) :
    spell 128 (f.parities.numbered μ 0) = printE f.slabs c f.coins θ := parities_spell coins bits rfl narrow tells h.1 odd small h.2
theorem Laid.tested (h : f.Laid μ θ) : f.Tested μ θ := by
  refine ⟨?_, fun j hj => by rw [reduced_congr h.1, honest_split, (h.2 j hj).1, (h.2 j hj).2]⟩
  rw [← trueN_at coins bits, (trueN_fits ..).value (show 5 < 6 by decide) (show 378 < 384 by decide)]
  exact sum_congr rfl fun a ha => sum_congr rfl fun b hb => by rw [h.1 a (mem_range.1 ha) b (mem_range.1 hb)]
theorem Laid.spell (h : f.Laid μ θ) (narrow : f.width ≤ 126) : spell 128 (f.parities.numbered μ 0) = printE f.slabs c f.coins θ := by
  rw [spell_congr fun j hj => (h.2 j hj).1, honest_spell (trueN_fits ..) (by decide) (by decide) (trueN_count ..) reduces_N narrow, trueN_E coins bits]
end
theorem half_lt (j) : halfOfReduced 6 384 (trueN f.slabs c f.coins θ) j < 2 ^ (f.width - 1) :=
  honest_half (trueN_fits ..) (by decide) (by decide) (trueN_count ..) j

theorem Sized.roomy (h : f.Sized) : f.Roomy := fun t m no => absurd (h.plain trivial t m) no
theorem Sized.codes (h : f.Sized) (θ) : f.Codes θ θ := fun t m _ _ _ _ _ _ _ _ _ _ _ _ => by rw [Printed.V.code, h.plain trivial t m]; rfl
theorem Sized.shown (h : f.Sized) (θ) : f.shown θ = θ := funext fun id => by
  rw [V.shown, List.find?_eq_none.2 fun t m => by simp [h.plain trivial t m]]; rfl
theorem codes_shown (apart : (f.tables.map (·.toTable.id)).Nodup) (θ) : f.Codes θ (f.shown θ) := fun t m card _ j1 _ a _ j2 _ row h lane _ => by
  rw [Slab.entry, V.shown]
  cases e : f.tables.find? _ with
  | none => have := List.find?_eq_none.1 e t m; simp [Printed.V.slab, Table.V.slab] at this; rw [Printed.V.code, this]; rfl
  | some u =>
    obtain rfl := List.inj_on_of_nodup_map apart (List.mem_of_find?_eq_some e) m (have := List.find?_some e; (of_decide_eq_true this).1)
    simp [Nat.mul_add_div (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
theorem dense_at {α : Type} [Inhabited α] (g : α → ℕ → ℤ) {w b : ℕ} (hb : b < w) : ∀ (l : List α) a, a < l.length →
    (l.flatMap fun x => (List.range w).map (g x)).toArray.getD (w * a + b) 0 = g l[a]! b
  | x :: l, 0, _ => by simp [List.getElem?_append_left, hb]
  | x :: l, a + 1, h => by
    have := dense_at g hb l a (Nat.lt_of_succ_lt_succ h)
    simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.flatMap_cons, List.getElem!_cons_succ] at this ⊢
    rw [List.getElem?_append_right (by simp; nlinarith), ← this]; congr 2; simp [mul_add]; omega

variable [Judge] (fine : s.Fine)
section
variable {plainly} (sized : f.Sized plainly) (roomy : f.Roomy) (reads : f.Reads) (μ) {θ'} (codes : f.Codes θ θ') (r : F)
include fine sized roomy reads codes
theorem wp_testCoded (order) : wp (Fingerprint.test.V f order) s fun out s' => c ∣ 128 ∧ out.map (·.1) = f.tables.map (·.toTable) ∧
    (∀ x ∈ out, x.2.1.shape = [c, x.1.J1, x.1.J2]) ∧ ∃ δ, Gains s s' δ ∧
    (Strictly → s.worth μ + r + δ μ + (out.map (Owed.value · θ)).sum = 0 → s.worth μ + r = 0 ∧ f.Tested μ θ') ∧
    ∀ ν η η', f.Codes η η' → f.Tested ν η' → δ ν + (out.map (Owed.value · η)).sum = 0 := by
  delta Fingerprint.test.V Factors.mapV; simp only [Direct.V.define, pure_bind, minusReduction_eq, List.forIn_pure_yield_eq_foldl]
  let A (μ θ) := printAt f.slabs c f.coins θ (f.point [0]) (f.point [1]) - gridAt 6 384 (f.N.at μ) f.point
  let B (μ j) := f.parities.numbered μ 0 j + 2 * f.halves.numbered μ 0 j - reduced 6 384 (f.N.at μ 1 [·, ·]) j
  refine wp_bind (wp_require fun dvd => wp_bind (wp_minusPolynomial fine reads.1 _ (s.worth μ + r) (A μ θ') fun k m s₁ g₁ mono luck =>
    wp_bind (wp_luckyBatch (fun _ : Unit => s.worth μ + r + k.val 0 * A μ θ') (fun _ => B μ) fun w u o _ luck' =>
    wp_bind (wp_claims (g₁.fine.at u o) reads.1 (reduced_linear _) fun s₂ g₂ => wp_bind (wp_claims g₂.fine reads.2.1.1 (by linear_sum) fun s₃ g₃ =>
    wp_bind (wp_claims g₃.fine reads.2.2 (by linear_sum) fun s₄ g₄ => ?_))))))
  have dvd := of_decide_eq_true dvd
  generalize hk : Factors.mk (α := LeafV) _ _ _ _ _ = K
  let K' : Factors (ℕ → F) := K.map fun b n => b [n]
  refine wp_mono (wp_mapM_each (· = s₄) (fun t x => x.1 = t.toTable ∧ x.2.1.shape = [c, x.1.J1, x.1.J2] ∧ ∀ η η', f.Codes η η' → Owed.value x η = k.val 0 * t.slab.print c K'
    fun card j1 a j2 q => ∑ j ∈ range 64, t.slab.pair η' card j1 a j2 q j * (f.point [0] ^ (j / 64) * f.point [1] ^ (j % 64))) rfl fun t ht _ e => ?_) ?_
  · let on (rows r : ℕ) := ∑ q ∈ range (rows / 2), ∑ half ∈ range 2, (if r = 2 * q + half then 1 else 0) * (k.val 0 * K'.d q * f.point [1] ^ (32 * half))
    have print η : t.slab.weigh c _ _ _ _ η = _ := t.slab.weigh_print
      (onChunk := onFirst fun card => onFirst fun j1 => onFirst fun j2 => onNone (Factors.onChunk.V K t card j1 j2))
      (onRow := on t.slab.rows) (onA := (clip (tops [t.toTable.A]) (Factors.onPlace.V K t.toTable.A).entry [·])) (onLane := (m [0, ·])) η K'
      (k.val 0) (f.point [0]) (f.point [1]) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun a ha => (clip_at ha _).trans (onPlace_eq ha K'.b1 K'.b2))
      fun l hl => (mono 0 (by decide) l (by omega)).trans (by simp)
    rw [show (t.queried.head?.elim t.toTable (·.1.table.toTable)).coded = t.forms from rfl]
    generalize hu : LeafV.mk ⟨[Table.rows.V _], _⟩ _ = u
    replace hu r (hr : r < Table.rows.V (Table.words.V t.toTable t.forms)) : u [r] = on (Table.rows.V (Table.words.V t.toTable t.forms)) r := by
      subst hu; refine (clip_at hr _).trans ?_
      simp only [onFirst, onNone]
      refine sum_congr rfl fun q _ => sum_congr rfl fun h hh => ?_
      rw [mono 0 (by decide) _ (by have := mem_range.1 hh; omega), show K'.d q = K.d [q] from rfl, ← hk]; ring
    delta Table.words.V at hu
    refine wp_ite (fun none => wp_pure ⟨⟨rfl, rfl, fun η η' is => Eq.trans ?_ (print η')⟩, e⟩) fun some => ?_
    · rw [if_pos none] at hu
      exact t.slab.weigh_congr hu fun _ h0 _ h1 _ h2 _ h3 _ h4 _ h5 => (is t ht _ h0 _ h1 _ h2 _ h3 _ h4 _ h5).trans (congrFun (if_pos none) _)
    rw [if_neg some] at hu
    obtain ⟨even, planes, forms⟩ := roomy t ht (mt List.isEmpty_iff.2 some)
    delta Table.onPlanes.V
    refine wp_bind (wp_bind (wp_given fun y _ coef => wp_define fun v _ row => wp_pure ⟨⟨rfl, rfl, fun η η' is => Eq.trans (t.slab.weigh_forms planes forms
      (u := (u [·])) (fun r hr => ?_) (fun r hr => (row [r] (.cons hr .nil)).trans ?_) fun _ h0 _ h1 _ h2 _ h3 _ h4 _ h5 =>
        (is t ht _ h0 _ h1 _ h2 _ h3 _ h4 _ h5).trans (congrFun (if_neg some) _)) (print η')⟩, e⟩))
    · delta Table.rows.V roundUp ceilDiv at hu; dsimp only at hu
      simp only [hu r (by omega), on, pick_digits]
      rw [if_pos (by omega), if_pos (by omega)]
    · simp only [onFirst, onNone]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun a ha => sum_congr rfl fun b hb => congrArg _ ?_
      rw [mem_range] at ha hb
      rw [coef, ← dense_at (fun x i => (x.coef i).num) hb _ _ ha, show t.toTable.width * a + b = KL.flat (tops [t.forms.length, t.toTable.width]) [a, b] by
        simp [KL.flat, KL.volume, tops, Nat.sub_add_cancel (Nat.zero_lt_of_lt hb), mul_comm]]
      exact congrArg _ (if_pos (.cons (Nat.le_sub_one_of_lt ha) (.cons (Nat.le_sub_one_of_lt hb) .nil)))
  rintro out _ ⟨all, rfl⟩
  have owed (η η') (is : f.Codes η η') : (out.map (Owed.value · η)).sum = k.val 0 * printAt f.slabs c f.coins η' (f.point [0]) (f.point [1]) := by
    have one (x : ℕ × LeafV) {j} (hj : j < x.1) : clip (tops [x.1]) (onFirst fun j => onNone (∑ h ∈ range 2, ∑ i ∈ range 64, x.2 [64 * h + i, j] * m [h, i])) [j] =
        ∑ b ∈ range 128, x.2 [b, j] * (f.point [0] ^ (b / 64) * f.point [1] ^ (b % 64)) :=
      (clip_at hj _).trans ((sum_divMod 2 64 fun b h i => x.2 [b, j] * m [h, i]).trans
        (sum_congr rfl fun b hb => by have := mem_range.1 hb; rw [mono _ (by omega) _ (by omega)]))
    rw [printAt, ← print_factors (k := K') (by subst hk; exact fun i hi => one _ (hi.trans_le sized.b1)) (by subst hk; exact fun i hi => one _ (hi.trans_le sized.c1))
      (by subst hk; exact fun t ht => have a := sized.each t ht
          ⟨fun _ h => one _ (a.1 _ h), fun _ h => one _ (h.trans_le a.2.1), fun _ h => one _ (h.trans_le a.2.2)⟩),
      print, slabs, List.map_map, ← List.sum_map_mul_left]
    exact congrArg _ (List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (all.flip.imp fun _ _ h => h.2.2 η η' is)))
  refine ⟨dvd, List.forall₂_eq_eq_eq ▸ List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (all.flip.imp fun _ _ h => h.1)), fun x hx => ?_, _,
    (((g₁.trans g₂.at).trans g₃).trans g₄).congr (δ' := fun μ => ∑ j ∈ range 128, w j * B μ j - k.val 0 * gridAt 6 384 (f.N.at μ) f.point) fun ν => ?_,
    fun l e => ?_, fun ν η η' is h => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ((List.forall₂_iff_get.1 all).2 i (all.length_eq ▸ hi) hi).2.1
  · simp only [Pi.add_apply, B, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, SecretV.numbered, Nat.cast_ofNat]
    rw [sum_numbered dvd fun j card i => w j * f.parities.at ν 1 [card, i, 0], sum_numbered dvd fun j card i => 2 * w j * f.halves.at ν 1 [card, i, 0]]
    simp only [mul_assoc, mul_left_comm (2 : F)]; ring
  · obtain ⟨a, b⟩ := luck' l (fun _ => by rw [← e, owed _ _ codes]; ring) ()
    exact (luck l a).imp_right fun a => ⟨(sub_eq_zero.1 a).symm, fun j hj => (sub_eq_zero.1 (b j hj)).symm⟩
  · rw [owed _ _ is, h.1, sub_add_cancel]
    exact sum_eq_zero fun j hj => by rw [show B ν j = 0 from sub_eq_zero.2 (h.2 j (mem_range.1 hj)).symm, mul_zero]

/-- New row values of the table, and their meaning. -/
def _root_.Readable.RowValues.V.New (z : RowValues.V) (t : Table.V) (s s' : State) : Prop := z.table = t ∧ z.late = false ∧ z.z.entry = id ∧
  z.z.shape = [c, t.J1, t.J2, Table.rows.V t] ∧ z.z.key % 2 = 1 ∧ ¬s.Fixed z.z.key ∧ z.z.key ∉ s.pending ∧ s'.Fixed z.z.key
def _root_.Readable.RowValues.V.Read (z : RowValues.V) (μ : Meanings) (θ : Tabs F) : Prop := μ z.z.key = z.table.slab.read c z.weight θ
theorem wp_rowClaimsCoded : wp (Fingerprint.rowClaims.V f) s fun out s' => c ∣ 128 ∧ out.map (·.1) = f.tables.map (·.toTable) ∧
    (∀ x ∈ out, x.2.New x.1 s s') ∧ (out.map (·.2.z.key)).Nodup ∧ (∃ δ, Gains s s' δ) ∧
    (∃ μ', Keeps μ s μ' s' ∧ (∀ key, Even key → μ' key = μ key) ∧ (∀ x ∈ out, x.2.Read μ' θ) ∧
      (Strictly → s'.worth μ' + r = 0 → s.worth μ + r = 0 ∧ f.Tested μ θ')) ∧
    ∀ ν η η', (∀ x ∈ out, x.2.Read ν η) → f.Codes η η' → f.Tested ν η' → s'.worth ν = s.worth ν := by
  delta Fingerprint.rowClaims.V
  refine wp_then (wp_testCoded μ fine sized roomy reads codes r _) ?_
  rintro owed s₁ ⟨dvd, tables, shape, δ, g, sound, honest⟩
  refine wp_mono (wp_mapM (fun done out s' => out.map (·.1) = done.map (·.1) ∧ (∀ x ∈ out, x.2.New x.1 s s') ∧ (out.map (·.2.z.key)).Nodup ∧
    (∃ δ', Gains s₁ s' δ' ∧ ∀ ν η, (∀ x ∈ out, x.2.Read ν η) → δ' ν = (done.map (Owed.value · η)).sum) ∧
    ∃ μ', Keeps μ s₁ μ' s' ∧ (∀ key, Even key → μ' key = μ key) ∧ ∀ x ∈ out, x.2.Read μ' θ)
    ⟨rfl, nofun, .nil, ⟨_, .refl g.fine, fun _ _ _ => rfl⟩, μ, .refl, fun _ _ => rfl, nofun⟩ ?_) ?_
  · rintro done x rest out s₂ e ⟨same, new, apart, ⟨δ', g', is⟩, μ', keeps, even, read⟩
    delta Table.newRowValues.V; simp only [pure_bind, bind_assoc, shape x (by simp [e]), overAll]
    refine wp_then (wp_newSecret g'.fine) fun z s₃ ⟨g₃, sh, plain, odd, fresh, _⟩ => wp_bind (wp_mono (wp_claim g₃.fine
      (by simp only [plain, id]; linear_sum)) fun _ s₄ ⟨g₄, fixed⟩ => wp_pure ?_)
    have g₂ := g₃.trans g₄
    have no : ¬s₂.Fixed z.key := fun h => by have := h.1; omega
    have old : ∀ y ∈ out, y.2.z.key ≠ z.key := fun y hy e => no (e ▸ (new y hy).2.2.2.2.2.2.2)
    simp only [List.map_append, List.map_singleton, List.forall_mem_append, List.forall_mem_singleton, List.sum_append, List.sum_singleton]
    refine ⟨by rw [same], ⟨fun y hy => let ⟨a, b, d, e, f, g, h, i⟩ := new y hy; ⟨a, b, d, e, f, g, h, g₂.keeps _ i⟩,
      rfl, rfl, plain, sh, odd, fun h => no (g'.keeps _ (g.keeps _ h)), ((g.trans g').trans g₂).pending ▸ fixed.2, fixed⟩,
      List.nodup_append.2 ⟨apart, List.nodup_singleton _, List.forall_mem_map.2 fun y hy => List.forall_mem_singleton.2 (old y hy)⟩, ⟨_, g'.trans g₂, fun ν η h => ?_⟩,
      _, (keeps.trans (g₂.toKeeps _)).update (fun h => no (g'.keeps _ h)) _, fun key h => ?_, fun y hy => ?_, Function.update_self ..⟩
    · simp only [Pi.add_apply, zero_add, is ν η h.1, SecretV.at, plain, id, pow_one, show ν z.key = _ from h.2, Owed.value, Slab.weigh]
      refine congrArg _ (sum_congr rfl fun _ a => sum_congr rfl fun _ b => sum_congr rfl fun _ d => sum_congr rfl fun _ e => congrArg _ (if_pos ?_))
      simp only [mem_range] at a b d e
      exact .cons (Nat.le_sub_one_of_lt a) (.cons (Nat.le_sub_one_of_lt b) (.cons (Nat.le_sub_one_of_lt d) (.cons (Nat.le_sub_one_of_lt e) .nil)))
    · rw [Function.update_of_ne (by rintro rfl; rw [Nat.even_iff] at h; omega), even key h]
    · exact (Function.update_of_ne (old y hy) ..).trans (read y hy)
  rintro out s₂ ⟨same, new, apart, ⟨δ', g', is⟩, μ', keeps, even, read⟩
  exact ⟨dvd, same.trans tables, new, apart, ⟨_, g.trans g'⟩, ⟨μ', (g.toKeeps μ).trans keeps, even, read, fun l e => sound l (by
      rw [← e, g'.worth, is _ _ read, g.fine.worth keeps, g.worth]; ring)⟩,
    fun ν η η' a d b => by rw [g'.worth, g.worth, is _ _ a, add_assoc, honest ν η η' d b, add_zero]⟩
end
variable (sized : f.Sized) (reads : f.Reads) (μ θ) (r : F)
include fine sized reads
theorem wp_test (order) : wp (Fingerprint.test.V f order) s fun out s' => c ∣ 128 ∧ out.map (·.1) = f.tables.map (·.toTable) ∧
    (∀ x ∈ out, x.2.1.shape = [c, x.1.J1, x.1.J2]) ∧ ∃ δ, Gains s s' δ ∧
    (Strictly → s.worth μ + r + δ μ + (out.map (Owed.value · θ)).sum = 0 → s.worth μ + r = 0 ∧ f.Tested μ θ) ∧
    ∀ ν η, f.Tested ν η → δ ν + (out.map (Owed.value · η)).sum = 0 :=
  wp_mono (wp_testCoded μ fine sized sized.roomy reads (sized.codes θ) r order) fun _ _ ⟨a, b, d, δ, g, e, h⟩ => ⟨a, b, d, δ, g, e, fun ν η => h ν η η (sized.codes η)⟩
theorem wp_rowClaims : wp (Fingerprint.rowClaims.V f) s fun out s' => c ∣ 128 ∧ out.map (·.1) = f.tables.map (·.toTable) ∧
    (∀ x ∈ out, x.2.New x.1 s s') ∧ (out.map (·.2.z.key)).Nodup ∧ (∃ δ, Gains s s' δ) ∧
    (∃ μ', Keeps μ s μ' s' ∧ (∀ key, Even key → μ' key = μ key) ∧ (∀ x ∈ out, x.2.Read μ' θ) ∧
      (Strictly → s'.worth μ' + r = 0 → s.worth μ + r = 0 ∧ f.Tested μ θ)) ∧
    ∀ ν η, (∀ x ∈ out, x.2.Read ν η) → f.Tested ν η → s'.worth ν = s.worth ν :=
  wp_mono (wp_rowClaimsCoded μ fine sized sized.roomy reads (sized.codes θ) r) fun _ _ ⟨a, b, d, e, g, u, h⟩ =>
    ⟨a, b, d, e, g, u, fun ν η v => h ν η η v (sized.codes η)⟩
end Fingerprint.V
end Readable
