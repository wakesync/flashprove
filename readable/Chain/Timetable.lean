-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch of long requests declare the rules of the function with its ends. -/
import Chain.Names
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec List Bfloat Readable.Bfloat Readable.Chain Chain
open Readable.Model (layers channels)
open Bf16 (normRules streamEx Frame normedEx normWords)
twinD Readable.Chain.schedule
attribute [local instance] books
variable [Setting] [M : Readable.Far] [S : Lengthy] (numbers : List ℕ) (x : Both)
local notation "K" => Readable.Far.setting
local notation "Z" => Bfloat.frame
def Before : Prop := Ahead x.W ∧ ∀ i < layers, Spelt i (wholeAt (x.θ numbers[i]!)) x.W
def PartFar (i : ℕ) : Prop := let z := streamEx Z batch i
  ((normRules Z batch i "norm1" "numbers1" z).Hold x.W ∧ (whole.probeExact i).Hold x.W) ∧ Attended i z x ∧
      Blocked i (Far.mixes Z slotted i).value z x
def Bounded : Prop := ∀ i < layers, ∀ z ∈ (heldRules K Z slotted i).zero, x.Zero z
def Regions (steps : List Step.V) : Prop := ∀ i, ∀ q ∈ (pairing steps)[i]?,
  q.2.1.Is i x ∧ Titled x ((Far.values Z slotted i).name "value") sourceGroups 133 q.2.2
def StatedFar : Prop := ((OpenedFar x ∧ ∀ i < layers, PartFar x i) ∧ HeadedFar x) ∧ Bounded x
/-- The log up to the bounds, theirs, and all. -/
structure Timetable (steps late : List Step.V) (l b u : Log) : Prop where
  (kinds : Mannered ∧ Pieced ∧ 0 < ends.patterns) (none : pairing late = [] ∧ outputs (plansOf late) = [])
  paired : (pairing steps).map (·.2.1.number) = numbers ∧ ∀ q ∈ pairing steps, q.2.1.Laid ∧ q.2.1.Paired q.2.2
  (early : Logged l (plansOf steps)) (bound : Clamps b [] ∧ Says (Regions · steps) b [] Bounded [])
  all : ∃ ρ, Sofar Vacant when (Before numbers) u ρ StatedFar (fun x => Regions x steps ∧ Spoken x (outputs (plansOf steps)))
    (plansOf steps ++ plansOf late)
variable {numbers x}
theorem Declares.bounds {α} {l : List (Dy.Chain.Region.V × α)} (k) (h : ∀ q ∈ l, q.1.Laid) :
    Declares (l.forM fun q => StateT.lift (Region.bound.V q.1)) fun _ b => Clamps b [] ∧ Tells (fun x => ∀ i,
        ∀ r ∈ (l.map (·.1))[i]?,
      Chain.Region.V.Is r (k + i) x) b [] (fun x => ∀ i < l.length, ∀ z ∈ (heldRules K Z slotted (k + i)).zero,
          x.Zero z) [] fun _ => True := by
  induction l generalizing k with
  | nil => exact .pure ⟨rfl, (Tells.nil fun _ _ => trivial).mono (fun _ => id) .rfl (by simp) fun _ => id⟩
  | cons q l ih =>
    refine (Declares.lift (Does.mono (proves_bound (i := k) (h q (.head _))) fun _ _ u => ⟨u.2, (u.2.1.inside · · |>.2)⟩)).bind
        fun _ _ u =>
      (ih (k + 1) fun q m => h q (.tail _ m)).mono fun _ _ v => ⟨u.1.append v.1, (u.2.append (fun x a => a 0 _ rfl) (fun _ =>
          id) (v.2.mono
        (fun x a i => Nat.add_right_comm .. ▸ a.1 (i + 1)) .rfl (fun _ _ => .rfl) fun _ => id)).mono (fun _ =>
            id) .rfl (fun x _ => ?_) fun _ => id⟩
    simp only [length_cons, Nat.forall_lt_succ_left, Nat.add_right_comm k 1]; rfl
section
variable {α β γ : Type} {l : Log} {T : β → Log → Sites.V → Relation.V → Prop} {N time H ρ R J ps}
theorem After.longer {m : XV β} (h : After l m fun y u s r => (∃ c, u = l ++ c) → T y u s r) : After l m T :=
  fun s r n a b => (h s r n a b).mono fun _ _ _ ⟨c, p, q⟩ => ⟨c, p, q ⟨c, rfl⟩⟩
theorem Sofar.plans {qs} (h : Sofar N time H l ρ R J ps) (e : qs = ps) : Sofar N time H l ρ R J qs := e ▸ h
theorem After.now {y} {k : α → XV β} (h : After l (k y) T) : After l (Pure.pure y >>= k) T := h
theorem After.both {m : XV α} {j : α → XV γ} {k : α → γ → XV β} (h : After l ((m >>= fun y => j y >>= fun z => Pure.pure (y,
    z)) >>=
    fun y => k y.1 y.2) T) : After l (m >>= fun y => j y >>= k y) T := h
theorem Sofar.steps {f : α → Closing.V} {xs : List α} {k : _ → XV β} (h : Sofar N time H l ρ R J ps) (go : ∀ late l,
    pairing late = [] ∧ outputs (plansOf late) = [] → Sofar N time H l ρ R J (ps ++ plansOf late) → After l (k late) T) :
    After l (xs.mapM (fun x => step.V #[] (f x) (fun _ => true) [] [] false) >>= k) T := by
  induction xs generalizing l ps k with
  | nil => exact go [] l ⟨rfl, rfl⟩ (by simpa using h)
  | cons x xs ih =>
    rw [mapM_cons]; exact .assoc (h.step fun p l a b h => .assoc (ih h fun late l c h => go (p :: late) l (by simpa [a,
        b] using c) (by simpa using h)))
end
attribute [local irreducible] Chain.attention.V layer.V norm.V probed.V head.V step.V closeAfter.V Region.bound.V
set_option maxHeartbeats 800000 in
/-- **The schedule** declares all this, and leaves nothing open. -/
theorem After.scheduleFar {Q} (P : Chunked Q) (all : M.unshown = []) (count : numbers.length = layers) :
    After [] (Chain.schedule.V Q numbers) fun y u s r => (∃ l b c, u = l ++ (b ++ c) ∧ Timetable numbers y.2.1 y.2.2 l b u) ∧
      s.exact = #[] ∧ s.unchecked = [] ∧ r.tables = [] ∧ r.rules = #[] ∧ r.unhashed = [] := by
  unfold Chain.schedule.V; obtain ⟨bE, -⟩ := trunk_books
  refine .quiet (.lift (Does.common.mono fun _ _ q => ⟨q, by simp [q.1]⟩)) fun C hC => (Sofar.nil (H := Before numbers)).tell
    (.lift (proves_markRows P)) (fun x a _ => a.1.chunks) (map_map (l := markKeys) ▸ timed_far (i :=
        0) (markKeys.map (.cell, ·)) 0 :) le_rfl
    fun Y l ⟨_, hY⟩ h => h.hash fun marks l h => h.weight bE fun w l G ax h => .assoc <| h.tell (.lines "token0" "token1"
        "token2" "token3"
      (D := [(Frame.d Z, channels)]) .embedding ⟨.long, 0, "embedded"⟩ _ G ax (Dict.valid _) (.one (.head _) .nil))
      (fun x _ k => ⟨k.1.2.1.hot, k.2⟩) (timed_far [(.long, "embedded")] 1) le_rfl fun a l _ h => .now ?_
  have long x (a : Before numbers x) : Based whole.late.longData x.W ∧ Based (Far.longData K Z slotted) x.W :=
    ⟨⟨fun q m => a.1.long q (near_rules.2.2.2 m)⟩, ⟨fun q m => a.1.long q (mem_append_left _ (by rwa [← S.seats] at m))⟩⟩
  have short (x : Both) a : Based (Bf16.longData Z batch) x.W := (long x a).1.mono (subset_append_left ..)
  dsimp only
  refine .bind (.forIn (fun i (y : _ × _ × _ × List (_ × _) × _) l => let ps := pairing y.2.2.2.2; ((Summing i y.2.2.1 ∧
      outputs (plansOf y.2.2.2.2) = []) ∧
      y.2.2.2.1.map (·.1) = ps.map (·.2.1) ∧ ps.map (·.2.1.number) = numbers.take i ∧ ∀ q ∈ ps, q.2.1.Laid ∧ q.2.1.Paired q.2.2) ∧
    Sofar Vacant when (Before numbers) l (3 * i + 2) (fun x => OpenedFar x ∧ ∀ j < i, PartFar x j) (fun x => ((Y.Is ends x ∧
        Finds Y x) ∧
      Equals x streamDict y.1 ((streamEx Z batch i).val x.W) ∧ ∀ t ∈ y.2.2.1, x.RowWords (whole.sums (i - 1)) t) ∧
          Regions x y.2.2.2.2)
      (plansOf y.2.2.2.2)) ⟨⟨⟨⟨by simp, nofun⟩, rfl⟩, rfl, rfl, by simp⟩, h.congr le_rfl (fun x _ => by
        simp only [true_and, Nat.not_lt_zero, false_imp_iff, implies_true, and_true]; rfl)
      fun x _ k => ⟨⟨k.1.1.2, k.2.equals (spells_tok (by amid) (.one (.head _) .nil)), nofun⟩, by simp [Regions]⟩⟩ ?_) ?_
  · rintro i _ hi ⟨a, made, sums, held, steps⟩ l ⟨⟨⟨sm, o⟩, e₁, e₂, e₃⟩, h⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi; simp only [length_zipIdx, getElem_zipIdx, zero_add] at lt ⊢
    have lt' := count ▸ lt; have b := weighed_books lt'; have p : (streamEx Z batch i).point = 133 := by cases i <;> rfl
    have len : (pairing steps).length = i := by simpa [lt.le] using congrArg length e₂
    refine .look fun _ => h.tell (.first b) (fun x a k => ⟨short x a, k.1.2.1⟩)
      (timed_far (keysOf (wordNames (normWords ⟨0, 0, 0, false⟩ 0 "norm1"))) 2) le_rfl
      fun n l _ h => .quiet (Declares.closeAfter.mono fun _ _ e => ⟨e, trivial⟩) fun _ _ => .assoc <| h.tell (.probed lt'.le sm)
      (fun x a k => ⟨⟨(long x a).1, a.1.chunks.rowed, k.1.1.1.1, (show whole.probedEx i = _ from if_pos lt') ▸ k.2.tensor⟩,
          k.1.1.2.2⟩)
      (timed_far [(.cell, "safeguard/sums")] 3) le_rfl fun t l ht h => .now <| .both <| h.tell (K' := fun x =>
          Before numbers x ∧ n.Is i _ _ _ x)
      (C := fun y => y.1.2.2.1.number = numbers[i] ∧ y.1.2.2.1.Laid ∧ y.1.2.2.1.Paired y.1.2.1)
      (R' := fun x => Attended i (streamEx Z batch i) x ∧ Blocked i (Far.mixes Z slotted i).value (streamEx Z batch i) x ∧
          True) (P := fun y x => 
        (Titled x ((Far.values Z slotted i).name "value") sourceGroups 133 y.1.2.1 ∧ y.1.2.2.1.Is i x) ∧
            Equals x streamDict y.2.1 ((streamEx Z batch (i + 1)).val x.W)) ?_
      (fun x a k => ⟨a, k.1.2⟩) (timed_layer i) le_rfl fun y l c h => h.step fun q l e _ h => .pure fun _ _ =>
        ⟨_, rfl, ⟨⟨⟨by simp, by simpa using ht⟩, by simpa [e] using o⟩, by simp [e₁], ?_, ?_⟩, (h.plans map_append).congr le_rfl
          (fun x _ => by simp only [Nat.forall_lt_succ_right, PartFar, and_assoc, and_true]) fun x _ k =>
          ⟨⟨k.1.1.1.1.1, k.2.2, by simpa using k.1.2⟩, fun j q m => ?_⟩⟩
    · exact .bind (.attend p b) (fun x a => ⟨⟨(long x a.1).2, a.1.1.shorts i lt', getElem!_pos numbers i lt ▸ a.1.2 i lt'⟩,
        hC x a.1.1.known, a.2⟩)
        fun y c => .bind (.layer b ⟨le_rfl, p.le.trans (by decide)⟩) (fun x a => ⟨short x a.1.1, a.1.2.stream, a.2.1⟩) fun z _ =>
        .pure c fun x a => ⟨a.1.2.2, a.2⟩
    · rw [take_succ_eq_append_getElem lt, ← e₂, ← c.1]; simp
    · rw [pairing, filterMap_append]; exact forall_mem_append.2 ⟨e₃, forall_mem_singleton.2 c.2⟩
    · rw [pairing, filterMap_append, getElem?_append] at m; split at m; · exact k.1.1.1.2 j q m
      obtain ⟨u, rfl⟩ := List.getElem?_eq_some_iff.1 m; obtain rfl : j = i := by
        have : j - (pairing steps).length < 1 := u; have : ¬j < (pairing steps).length := ‹_›; omega
      simpa using k.2.1.symm
  rintro ⟨a, made, sums, held, steps⟩ l ⟨⟨⟨sm, o⟩, e₁, e₂, e₃⟩, h⟩; simp only [length_zipIdx, take_length] at *; rw [count]
      at sm h
  refine h.head all P hY sm (fun x a k => ⟨a.1, k.1⟩) fun more l ρ pc none h =>
    .quiet (P := fun _ => True) (fun _ _ _ c _ => .pure ⟨[], ⟨.nil le_rfl, .nil ⟨rfl, rfl, rfl, rfl⟩, c⟩, rfl, trivial⟩) fun _ _
        =>
    .quiet (P := fun _ => True) (fun _ _ _ c _ => .pure ⟨[], ⟨.nil le_rfl, .same nofun, c⟩, rfl, trivial⟩) fun _ _ =>
    h.step fun p₁ l o₁ n₁ h => h.step fun p₂ l o₂ n₂ h => h.step fun p₃ l o₃ n₃ h => .then' (.bounds 0 fun q m =>
        ?_) fun _ b ⟨k, t⟩ => ?_
  · obtain ⟨z, u, e⟩ := mem_map.1 (e₁ ▸ mem_map_of_mem m :); exact e ▸ (e₃ z u).1
  have e : pairing (steps ++ more ++ [p₁, p₂, p₃]) = pairing steps := by simp only [pairing, filterMap_append, none]; simp [n₁,
      n₂, n₃]
  have f : plansOf steps ++ plansOf more ++ [p₁.toPlan] ++ [p₂.toPlan] ++ [p₃.toPlan] = plansOf (steps ++ more ++ [p₁, p₂,
      p₃]) := by simp
  have g : outputs (plansOf (steps ++ more ++ [p₁, p₂, p₃])) = outputs (plansOf more) := by
    simp only [← f, outputs, flatMap_append, o]; simp [o₁, o₂, o₃]
  replace t : Tells (Regions · steps) b [] Bounded [] fun _ => True := t.mono (fun x a i r m => by
    rw [e₁, getElem?_map] at m; obtain ⟨q, u, rfl⟩ := Option.mem_map.1 m; exact (zero_add i).symm ▸ (a i q u).1) .rfl (fun x _
        => by
    rw [← length_map (·.1), e₁]; simp only [zero_add, Bounded, ← count, ← e₂, length_map]) fun _ => id
  rw [f] at h
  have h' := h.add t (fun _ _ k => k.1.2) ⟨.nil, nofun⟩ le_rfl (h.2.append fun v u => by
    have := (k.inside v u).1; cases v <;> first | exact this.elim | exact ⟨rfl, rfl, rfl⟩)
  refine .longer ?_
  refine h'.steps fun late u q g' s r n a c => ?_
  refine Gives.require.bind fun _ _ le z => .pure ⟨[], ⟨.nil le, .same nofun, a⟩, ?_⟩
  rintro ⟨d, y⟩; refine ⟨⟨l, b, d, y.trans (append_assoc ..), ?_⟩, by
    have z := of_decide_eq_true z; simp only [Array.isEmpty_iff, List.isEmpty_iff, append_eq_nil_iff] at z; exact ⟨z.1,
        z.2.2.2.2, z.2.2.1, z.2.1, z.2.2.2.1⟩⟩
  have same x : Regions x (steps ++ more ++ [p₁, p₂, p₃]) = Regions x steps := by rw [Regions, e]; rfl
  refine ⟨⟨inferInstance, pc, hY.1⟩, q, by rw [e]; exact ⟨e₂, e₃⟩, h.2, ⟨k, by simpa only [same] using t.1⟩, ρ + 1, ?_⟩
  simp only [append_nil, same, g]; exact g'.congr le_rfl (fun _ _ => .rfl) fun x _ k => ⟨k.1.1.2, k.1.2⟩
end Readable.Direct.Dy
