-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedManySlot.lean: if bit checks open the first slots alone, the simulator of KL/KeysLinked needs no other report. After KL/KeyedKitsSlot. -/
import KL.KeyedKitsSlot
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Keys
open VerifiableInference Prob Later Star OwnSlot
open Function (comp_def)
local notation "RA" => RandomizedOracleAlgorithm
variable {V Report : Type} {K : Keys V Report} (k : ℕ) {most : ℕ}
variable (K) in
/-- Keys.opening, which opens the first slots alone and reads no other report. -/
def openingSome (σ : K.Drafts) (batch : ℕ) (reports : List Report) : RA (Option K.face.Part × K.Drafts) := match σ.2[batch]? with
  | none => .done (none, σ)
  | some (d, some files) => .done (some (d.files, files, reports), σ)
  | some (d, none) => (K.core.salts d).bind fun z =>
    let opened := (List.range (min k (K.core.bitChecked d.outcome))).map fun slot => K.core.open d (z.1 slot) slot (reports[slot]?.bind K.verdictOf)
    .done (some (d.files, opened.map (·.1), reports), programAll σ.1 (opened.map (·.2) ++ z.2), σ.2.set batch (d, some (opened.map (·.1))))
def Links.programSome (R : K.Links) (budget : LinkBudget) (z : K.Secrets) : Program K.linked (Option (List Bool × List ℕ)) (Option (List Report)) :=
  { R.program budget z with part σ t _ told := match batchAt σ.1 t, told with
    | some i, some told => (K.openingSome k σ.2.2.2 i told).bind fun u => .done (u.1, σ.1, σ.2.1, σ.2.2.1, u.2)
    | _, _ => .done (none, σ) }
instance : Inhabited K.linked.Package := ⟨none⟩
/-- **The simulator with links, which opens the first slots alone.** -/
def Links.firstSlotsSimulator (R : K.Links) (budget : LinkBudget) := (R.programSome k budget K.blank).simulator.extend (same K.linked).remembering
theorem salts_law (d T) : (K.core.salts d).answeredBy Table.answer T = let n := (K.protocol d.outcome.1).slots; (lawOf (drawList n 32)).bind fun b => (draws (List.replicate n (lawOf (drawBytes 32)))).map fun a =>
    ((fun i => a.getD i [], (List.range n).map fun slot => (tagged 26 (b slot ++ littleEndian 32 0), (d.slot slot).nameSeal)), T) := by
  simp only [core, answeredBy_bind, Twin2.answeredBy_quiet _ (fun _ _ => false) _ _ (Twin2.drawList_quiet ..), PMF.bind_map, comp_def]
  refine (PMF.bind_comm ..).trans (congrArg _ (funext fun b => ?_))
  exact (congrArg (PMF.bind · _) (drawList_law ..)).trans (PMF.bind_map ..)
variable (small : ∀ m, (K.protocol m).slots ≤ most)
include small in
theorem opening_over {z L L'} (u : Agree z L L') (a : List (Draft K.Outcome × Option (List Bytes))) (i reports T) : let cut := Prod.map id (Option.map (List.take k))
    Over (lazily (K.opening (L, a) i reports) T) ((lazily (K.openingSome k (L', a.map cut) i (reports.take k)) T).bind fun b => (draws (List.replicate
      ((a.map cut)[i]?.elim 0 fun d => if d.2.isNone then (K.protocol d.1.outcome.1).slots - min k (K.protocol d.1.outcome.1).slots else 0) (lawOf (drawBytes 32)))).map (b, ·)) fun x y =>
      x.1.1.map (firstSlots k) = y.1.1.1 ∧ x.2 = y.1.2 ∧ y.1.1.2.2 = x.1.2.2.map cut ∧ Agree (z ++ y.2) x.1.2.1 y.1.1.2.1 ∧ y.2.length + x.1.2.2.countP (·.2.isNone) * most ≤ a.countP (·.2.isNone) * most := by
  intro cut
  simp only [opening, openingSome, List.getElem?_map, cut]
  rcases e : a[i]? with _ | ⟨d, _ | files⟩
  on_goal 2 =>
    let n := (K.protocol d.outcome.1).slots
    simp only [Option.map, Option.elim, Prod.map, id, Option.isNone_none, if_true, lazily, answeredBy_map']
    erw [salts_law d T]
    simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
    refine .both fun names => ?_
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (min_le_right k n)
    rw [show (K.protocol d.outcome.1).slots - min k (K.protocol d.outcome.1).slots = j by omega]
    refine anew _ hj fun c c' z' lc lz => ?_
    let f (s : List Bytes) (told : List Report) slot := K.core.open d (s.getD slot []) slot (told[slot]?.bind K.verdictOf)
    have same : (List.range (min k n)).map (f (c ++ c') (reports.take k)) = (List.range (min k n)).map (f (c ++ z') reports) := List.map_congr_left fun slot m => by
      have := List.mem_range.1 m
      simp only [f, List.getD_eq_getElem?_getD, List.getElem?_append_left (lc ▸ this), List.getElem?_take_of_lt (this.trans_le (min_le_left ..))]
    have cuts : (((List.range n).map (f (c ++ z') reports)).map (·.1)).take k = ((List.range (min k n)).map (f (c ++ c') (reports.take k))).map (·.1) := by
      rw [same, ← List.map_take, ← List.map_take, List.take_range]
    refine ⟨congrArg (fun x => some (d.files, x, reports.take k)) cuts, rfl, .trans ?_ List.map_set.symm, ?_, ?_⟩
    · exact congrArg (fun x => List.set _ i (d, some x)) cuts.symm
    · have app T p q : programAll T (p ++ q) = programAll (programAll T p) q := List.foldl_append
      show Agree (z ++ z') (programAll L (((List.range n).map (f (c ++ z') reports)).map (·.2) ++ _)) (programAll L' (((List.range (min k n)).map (f (c ++ c') (reports.take k))).map (·.2) ++ _))
      rw [same, app, app]
      conv => enter [2, 1, 2]; rw [hj, List.range_add, List.map_append, List.map_append]
      rw [app]
      refine ((u.both _).left ?_).both _
      simp only [ins, List.forall_mem_map, List.mem_range]
      refine fun slot lt => ⟨_, ?_, ⟨24, .head _, _, rfl⟩, 24, _, rfl⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_eq_getElem (by omega)]
      exact List.getElem_mem _
    · obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
      have pos : 0 < a.countP (·.2.isNone) := List.countP_pos_iff.2 ⟨_, List.getElem_mem lt, by rw [e]; rfl⟩
      have : ((K.desk d.outcome.1.1).Q d.outcome.1.2).slots ≤ most := small d.outcome.1
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
      simp only [List.countP_set lt, e, hw, lz, Option.isNone_none, Option.isNone_some, if_true, Nat.add_sub_cancel, add_mul, n] at hj ⊢
      simp; omega
  all_goals exact idle ⟨rfl, rfl, rfl, by simpa using u, by simp⟩
def trim (R : K.Links) (budget z) : Trim (R.program budget z) (R.programSome k budget z).part (firstSlots k) (Option.map (·.take k)) most where
  Ahead s σ τ := σ.1 = τ.1 ∧ σ.2.1 = τ.2.1 ∧ σ.2.2.1 = τ.2.2.1 ∧ Agree s σ.2.2.2.1 τ.2.2.2.1 ∧ τ.2.2.2.2 = σ.2.2.2.2.map (Prod.map id (Option.map (List.take k)))
  shut σ := σ.2.2.2.2.countP (·.2.isNone)
  more _ _ _ _ r := ⟨r.1, r.2.1, r.2.2.1, fun y n => r.2.2.2.1 y fun x m => n x (List.mem_append_left _ m), r.2.2.2.2⟩
  laid _ _ _ y r u := r.2.2.2.1 y u
  batch := by
    rintro s ⟨t, y₀, y, L, a⟩ ⟨_, _, _, L', _⟩ move l told T ⟨⟨⟩, ⟨⟩, ⟨⟩, u, ⟨⟩⟩
    simp only [Links.program]
    split; swap; · exact .pure ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, u, rfl⟩, Nat.le_succ _⟩
    obtain _ | m := move <;> obtain _ | told := told <;> simp only [program, Ride.assoc] <;> refine .of ((Over.refl _).map ?_) (answeredBy_map' ..) (answeredBy_map' ..) <;> rintro d _ rfl
    iterate 3 exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, u, rfl⟩, Nat.le_succ _⟩
    exact ⟨rfl, rfl, rfl, ⟨rfl, rfl, rfl, u.both _, by simp [fitting]⟩, by simp [fitting]⟩
  part := by
    rintro ⟨t, y₀, y, L', a'⟩ j _ b'
    refine ⟨b'.elim 0 fun _ => (batchAt t j).elim 0 fun i => a'[i]?.elim 0 fun d => if d.2.isNone then (K.protocol d.1.outcome.1).slots - min k (K.protocol d.1.outcome.1).slots else 0, ?_⟩
    rintro s ⟨_, _, _, L, a⟩ b T rfl ⟨⟨⟩, ⟨⟩, ⟨⟩, u, ⟨⟩⟩
    simp only [Links.program, Links.programSome, program]
    obtain _ | i := batchAt t j <;> obtain _ | b := b
    iterate 3 exact idle ⟨rfl, rfl, ⟨rfl, rfl, rfl, by simpa using u, rfl⟩, by simp⟩
    simp only [Option.map, Option.elim, lazily, answeredBy_map', PMF.map_comp]
    exact drawn_map (opening_over k small u a i b T) fun x y w => ⟨w.1, w.2.1, ⟨rfl, rfl, rfl, w.2.2.2.1, w.2.2.1⟩, w.2.2.2.2⟩
include small in
/-- **A bit check of the first slots tells their reports alone.** -/
theorem Links.hidesFirst (R : K.Links) (budget) {s leak limits ε} (zk : ZeroKnowledgeBy ((R.simulator budget).extend (same K.linked).remembering) s leak limits ε) :
    ZeroKnowledgeBy (R.firstSlotsSimulator k budget) (s.trimming (firstSlots k)) (trimmedLeak (Option.map (·.take k)) leak) limits (ε + limits.queries * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) := by
  let g := trim k small R budget K.blank
  refine trimmed hit_rare _ zk (fun n le => g.world ?_ leak n _ (Nat.mul_le_mul_right _ le)) (remembering_consistent _ _ _ _)
  exact (((OwnSlot.Ends.any _).bind fun _ _ => .done ⟨⟨rfl, rfl, rfl, fun _ _ => rfl, rfl⟩, rfl⟩ : OwnSlot.Ends (R.program budget K.blank).start fun y => g.Ahead [] y.2.2 y.2.2 ∧ g.shut y.2.2 = 0) _)
end FlashProve.Compiler.Keys
