-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/IopHidesPlay.lean: laws under maps, and the play of a prover in a layout against the play of the prover itself.
-/
import Face.IopStrip

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical

namespace FlashProve.Iop.Proof
open VerifiableInference Compiler

/-! ## Laws -/

theorem mean_range {Label : Type} {names : List Label} (nd : names.Nodup) (value : List Bytes → ℝ≥0∞) :
    mean names value = mean (List.range names.length) value := by
  let e : {i // i ∈ List.range names.length} ≃ {name // name ∈ names} :=
    (Equiv.subtypeEquivRight (fun _ => List.mem_range)).trans (Fin.equivSubtype.symm.trans (List.Nodup.getEquiv names nd))
  unfold mean
  rw [← (Equiv.arrowCongr e (Equiv.refl Digest)).tsum_eq]
  refine tsum_congr fun digests => ?_
  congr 1
  · simp only [PMF.uniformOfFintype_apply]
    congr 2
    exact (@Fintype.card_congr _ _ (_) (_) (Equiv.arrowCongr e (Equiv.refl Digest))).symm
  · congr 1
    refine List.ext_getElem (by simp) fun i h _ => ?_
    simp only [List.getElem_map, List.getElem_attach, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp, id, List.getElem_range]
    congr 2
    rw [Equiv.symm_apply_eq]
    rfl

theorem mean_cells {cell : ℕ → Cell} (inj : Function.Injective cell) (count : ℕ) (value : List Bytes → ℝ≥0∞) :
    mean ((List.range count).map cell) value = mean (List.range count) value := by
  rw [mean_range (List.nodup_range.map inj)]; simp

section
variable {Ω View View' Position : Type} {law law' : PMF Ω} {kept kept' : Ω → Prop} {view : Ω → View} {view' : Ω → View'}

theorem event_mono {s t : Set Ω} (h : ∀ ω ∈ law.support, ω ∈ s → ω ∈ t) : eventProbability law s ≤ eventProbability law t :=
  PMF.toOuterMeasure_mono _ fun ω m => h ω m.2 m.1

theorem dominated_map {simulated : PMF View} (g : View → View') (h : Dominated law kept view simulated) (k : ∀ ω, kept' ω → kept ω)
    (v : ∀ ω, view' ω = g (view ω)) : Dominated law kept' view' (simulated.map g) := fun seen => by
  rw [PMF.map_apply]
  calc eventProbability law {ω | kept' ω ∧ view' ω = seen}
      ≤ ∑' one, if seen = g one then eventProbability law {ω | kept ω ∧ view ω = one} else 0 := by
        have : ∀ one, (if seen = g one then eventProbability law {ω | kept ω ∧ view ω = one} else 0) =
            ∑' ω, if seen = g one then {ω | kept ω ∧ view ω = one}.indicator law ω else 0 := fun one => by
          split <;> simp only [eventProbability, PMF.toOuterMeasure_apply, tsum_zero]
        simp only [this]
        rw [ENNReal.tsum_comm, eventProbability, PMF.toOuterMeasure_apply]
        refine ENNReal.tsum_le_tsum fun ω => Set.indicator_apply_le' (fun m => ?_) fun _ => zero_le
        refine le_trans ?_ (ENNReal.le_tsum (view ω))
        rw [if_pos (m.2.symm.trans (v ω)), Set.indicator_of_mem (show ω ∈ {x | kept x ∧ view x = view ω} from ⟨k ω m.1, rfl⟩)]
    _ ≤ _ := ENNReal.tsum_le_tsum fun one => by split; exacts [h one, le_rfl]

theorem unguessable_of {part part' : Ω → Position → Option Bytes} {Opens Opens' : Ω → Position → Prop} {error} (g : View → View')
    (h : Unguessable law kept view part Opens error) (k : ∀ ω, kept' ω → kept ω) (v : ∀ ω, view' ω = g (view ω)) (p : ∀ ω, part' ω = part ω)
    (o : ∀ ω ∈ law.support, ∀ position, Opens ω position → Opens' ω position) : Unguessable law kept' view' part' Opens' error where
  new position string := by
    refine le_trans (event_mono fun ω _ m => ?_) (h.new position string)
    exact ⟨k ω m.1, p ω ▸ m.2⟩
  apart position other ne := by
    refine le_trans (event_mono fun ω _ m => ?_) (h.apart position other ne)
    exact ⟨k ω m.1, p ω ▸ m.2⟩
  shut position guess := by
    refine le_trans (event_mono fun ω s m => ?_) (h.shut position (guess ∘ g))
    exact ⟨k ω m.1, fun y => m.2.1 (o ω s _ y), by have := m.2.2; rwa [p, v] at this⟩

theorem dominated_at {simulated : PMF View} (e : law' = law) (h : Dominated law kept view simulated) : Dominated law' kept view simulated := e ▸ h

theorem unguessable_at {part : Ω → Position → Option Bytes} {Opens error} (e : law' = law) (h : Unguessable law kept view part Opens error) :
    Unguessable law' kept view part Opens error := e ▸ h

theorem tsum_at {f g : Ω → ℝ≥0∞} {bound} (e : law' = law) (same : ∀ ω, f ω = g ω) (h : ∑' ω, law ω * g ω ≤ bound) : ∑' ω, law' ω * f ω ≤ bound :=
  e ▸ funext same ▸ h
end

/-! ## Moves in a layout -/

variable {Name α : Type}

def dressMoves (layout : Layout) : List (Move Name) → ℕ → ℕ → ℕ → List (Compiler.Move Name)
  | [], _, _, _ => []
  | .message bytes :: rest, i, j, k => .message bytes :: dressMoves layout rest i j k
  | .oracle name size :: rest, i, j, k => .oracle name (size.tree (layout.tree i)) :: dressMoves layout rest (i + 1) j k
  | .toss count :: rest, i, j, k => (if layout.work j = 0 then [] else [.work (layout.work j)]) ++
    (layout.cells j).elim (.coins count) (fun cell => .draw ((List.range count).map cell)) :: dressMoves layout rest i (j + 1) k
  | .answer names places found :: rest, i, j, k => .answer names places (layout.marked k) found :: dressMoves layout rest i j (k + 1)

def dressSent (layout : Layout) : Words Name → ℕ → Oracles Name
  | [], _ => []
  | (name, size, symbols) :: rest, i => (name, size.tree (layout.tree i), fun place => ([], symbols place)) :: dressSent layout rest (i + 1)

theorem getElem?_dressSent (layout : Layout) : ∀ (words : Words Name) (i n : ℕ), (dressSent layout words i)[n]? =
    words[n]?.map fun word => (word.1, word.2.1.tree (layout.tree (i + n)), fun place => ([], word.2.2 place))
  | [], _, _ => rfl
  | _ :: _, _, 0 => rfl
  | _ :: rest, i, n + 1 => by
    simp only [dressSent, List.getElem?_cons_succ, getElem?_dressSent layout rest, Nat.add_assoc, Nat.add_comm 1 n]

abbrev tossed (moves : List (Move Name)) : ℕ := moves.countP fun | .toss _ => true | _ => false
abbrev tossed' (moves : List (Compiler.Move Name)) : ℕ := moves.countP fun | .coins _ | .draw _ => true | _ => false

variable [DecidableEq Name]

def look (words : Words Name) (name : Name) : Option (ℕ → Bytes) := (words.lookup name).map (·.2)
def look' (oracles : Oracles Name) (name : Name) : Option (ℕ → Bytes) := (oracles.lookup name).map fun oracle place => (oracle.2 place).2

theorem found_eq {words : Words Name} {oracles : Oracles Name} {names : List Name} (h : ∀ name ∈ names, look' oracles name = look words name)
    (places : List ℕ) : ((names.filterMap (oracles.lookup ·)).map fun oracle => places.map fun place => (oracle.2 place).2) =
      (names.filterMap (words.lookup ·)).map (places.map ·.2) := by
  have a : ((names.filterMap (oracles.lookup ·)).map fun oracle => places.map fun place => (oracle.2 place).2) =
      (names.filterMap (look' oracles)).map (places.map ·) := by
    unfold look'; simp only [← List.map_filterMap, List.map_map]; rfl
  have b : (names.filterMap (words.lookup ·)).map (places.map ·.2) = (names.filterMap (look words)).map (places.map ·) := by
    unfold look; simp only [← List.map_filterMap, List.map_map]; rfl
  rw [a, b, List.filterMap_congr h]

/-- The two lists agree at the names that the prover answers for. -/
def Agree (prover : Prover Name α) (words : Words Name) (oracles : Oracles Name) : Prop :=
  (∃ hidden, prover.Avoids hidden ∧ ∀ name ≠ hidden, look' oracles name = look words name) ∨ ∀ name, look' oracles name = look words name

theorem look_cons {words : Words Name} {oracles : Oracles Name} {name other : Name} {size shape symbols} {leaves : Leaves}
    (same : (fun place => (leaves place).2) = symbols) (h : other ≠ name → look' oracles other = look words other) :
    look' ((name, shape, leaves) :: oracles) other = look ((name, size, symbols) :: words) other := by
  simp only [look, look', List.lookup_cons] at h ⊢
  by_cases e : other = name
  · simp [e, same]
  · simpa [beq_false_of_ne e] using h e

theorem Agree.oracle {name : Name} {size shape symbols} {leaves : Leaves} {next : Prover Name α} {words oracles}
    (same : (fun place => (leaves place).2) = symbols) (h : Agree (.oracle name size symbols next) words oracles) :
    Agree next ((name, size, symbols) :: words) ((name, shape, leaves) :: oracles) :=
  h.imp (fun ⟨_, w, h⟩ => ⟨_, w.2, fun _ m => look_cons same fun _ => h _ m⟩) fun h _ => look_cons same fun _ => h _

theorem play_dress (layout : Layout) (tosses : Tosses) (given : Words Name) (given' : Oracles Name) :
    ∀ (prover : Prover Name α) i j k found moves moves' sent sent', tossed' moves' = tossed moves →
      Agree prover (sent.reverse ++ given) (sent'.reverse ++ given') → ∃ new more,
        (prover.play tosses given moves sent).moves = moves ++ new ∧ (prover.play tosses given moves sent).sent = sent ++ more ∧
        (prover.dress layout i j k found).play tosses given' moves' sent' = ⟨moves' ++ dressMoves layout new i j k,
          ((prover.play tosses given moves sent).result, (prover.play tosses given moves sent).kept && found), sent' ++ dressSent layout more i⟩
  | .done _ _, _, _, _, _, _, _, _, _, _, _ => ⟨[], [], by simp [Prover.play, Prover.dress, Strategy.play, dressMoves, dressSent]⟩
  | .message bytes next, i, j, k, found, moves, moves', sent, sent', c, h => by
    obtain ⟨new, more, a, b, e⟩ := play_dress layout tosses given given' next i j k found (moves ++ [.message bytes]) (moves' ++ [.message bytes])
      sent sent' (by simpa using c) h
    exact ⟨.message bytes :: new, more, a.trans (by simp), b, e.trans (by simp [dressMoves, Prover.play])⟩
  | .oracle name size symbols next, i, j, k, found, moves, moves', sent, sent', c, h => by
    obtain ⟨new, more, a, b, e⟩ := play_dress layout tosses given given' next (i + 1) j k found (moves ++ [.oracle name size])
      (moves' ++ [.oracle name (size.tree (layout.tree i))]) (sent ++ [(name, size, symbols)])
      (sent' ++ [(name, size.tree (layout.tree i), fun place => ([], symbols place))]) (by simpa using c) (by simpa using h.oracle rfl)
    exact ⟨.oracle name size :: new, (name, size, symbols) :: more, a.trans (by simp), b.trans (by simp), e.trans (by simp [dressMoves, dressSent, Prover.play])⟩
  | .toss count next, i, j, k, found, moves, moves', sent, sent', c, h => by
    obtain ⟨new, more, a, b, e⟩ := play_dress layout tosses given given' (next ((List.range count).map fun n => digestBytes (tosses (tossed moves) n)))
      i (j + 1) k found (moves ++ [.toss count]) (moves' ++ dressMoves layout [.toss count] i j k) sent sent'
      (by simp only [dressMoves]; split <;> cases layout.cells j <;> simpa using c) (h.imp (fun ⟨_, w, h⟩ => ⟨_, w _, h⟩) id)
    refine ⟨.toss count :: new, more, a.trans (by simp), b, .trans ?_ (e.trans (by simp only [dressMoves, List.append_assoc, List.cons_append]; rfl))⟩
    simp only [Prover.dress, dressMoves]
    split <;> cases layout.cells j <;>
      simp only [Option.elim, Strategy.play, Strategy.play.values, Bool.and_true, List.length_map, List.length_range, List.countP_append,
        List.append_assoc, List.nil_append, List.cons_append, ← c] <;> rfl
  | .answer names places next, i, j, k, found, moves, moves', sent, sent', c, h => by
    have same := found_eq (h.elim (fun ⟨_, w, h⟩ _ m => h _ fun e => w.1 (e ▸ m)) fun h _ _ => h _) places
    obtain ⟨new, more, a, b, e⟩ := play_dress layout tosses given given' next i j (k + 1) found (moves ++ [.answer names places _])
      (moves' ++ [.answer names places (layout.marked k) _]) sent sent' (by simpa using c) (h.imp (fun ⟨_, w, h⟩ => ⟨_, w.2, h⟩) id)
    refine ⟨.answer names places _ :: new, more, a.trans (List.append_assoc _ _ _), b, ?_⟩
    simp only [Prover.dress, Strategy.play, same]
    exact e.trans (by simp only [dressMoves, List.append_assoc, List.cons_append]; rfl)

omit [DecidableEq Name] in
theorem dropped_dress {layout : Layout} (distinct : layout.Distinct) :
    ∀ (prover : Prover Name α) i j k, (prover.dress layout i j k true).dropped = prover.dropped
  | .done _ _, _, _, _ => by simp [Prover.dress, Strategy.dropped, Prover.dropped]
  | .message _ next, _, _, _ | .oracle _ _ _ next, _, _, _ | .answer _ _ next, _, _, _ => dropped_dress distinct next _ _ _
  | .toss count next, i, j, k => by
    have ih := fun coins => dropped_dress distinct (next coins) i (j + 1) k
    have inj := distinct j
    simp only [Prover.dress, Prover.dropped]
    split <;> cases e : layout.cells j <;> simp only [Option.elim, Strategy.dropped, Bool.and_self, ih] <;> exact mean_cells (inj _ e) _ _

theorem mem_opened {moves : List (Compiler.Move Name)} {name : Name} {place : ℕ} :
    place ∈ opened moves name ↔ ∃ names places marked found, .answer names places marked found ∈ moves ∧ name ∈ names ∧ place ∈ places := by
  simp only [opened, List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨move, m, h⟩
    cases move <;> simp at h
    exact ⟨_, _, _, _, m, h⟩
  · rintro ⟨_, _, _, _, m, a, b⟩
    exact ⟨_, m, by simp [a, b]⟩

omit [DecidableEq Name] in
theorem answer_dressMoves (layout : Layout) {names : List Name} {places found} : ∀ {moves : List (Move Name)} {i j k}, .answer names places found ∈ moves →
    ∃ marked, .answer names places marked found ∈ dressMoves layout moves i j k
  | move :: rest, i, j, k, m => by
    rcases List.mem_cons.1 m with rfl | later
    · exact ⟨_, List.mem_cons_self⟩
    · have ih := fun i j k => answer_dressMoves layout (i := i) (j := j) (k := k) later
      cases move <;> simp only [dressMoves]
      exacts [(ih _ _ _).imp fun _ => .tail _, (ih _ _ _).imp fun _ => .tail _, (ih _ _ _).imp fun _ h => List.mem_append_right _ (.tail _ h),
        (ih _ _ _).imp fun _ => .tail _]

omit [DecidableEq Name] in
theorem part_dress {layout : Layout} {play : Play Name α} {play' : Compiler.Play Name (α × Bool)} (sent : play'.sent = dressSent layout play.sent 0) :
    play'.part = play.part layout := by
  funext ⟨oracle, place, part⟩
  simp only [Compiler.Play.part, Play.part, sent, getElem?_dressSent, Nat.zero_add]
  cases play.sent[oracle]? <;> rfl

theorem opens_dress {layout : Layout} {play : Play Name α} {play' : Compiler.Play Name (α × Bool)} (sent : play'.sent = dressSent layout play.sent 0)
    {first} (moves : play'.moves = first ++ dressMoves layout play.moves 0 0 0) (position) : play.Opens position → play'.Opens position := by
  rintro ⟨word, m, names, places, found, a, b, c⟩
  obtain ⟨marked, h⟩ := answer_dressMoves layout (i := 0) (j := 0) (k := 0) a
  refine ⟨_, by rw [sent, getElem?_dressSent]; exact Option.mem_map_of_mem _ m, mem_opened.2 ⟨_, _, marked, found, ?_, b, c⟩⟩
  rw [moves]; exact List.mem_append_right _ h

end FlashProve.Iop.Proof
