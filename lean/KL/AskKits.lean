-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AskKits.lean: KL/SlotAsk for services on common masters, also where the start shows more files. -/
import KL.AskPrograms
import KL.SlotAskHand
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Prob Later Star Function
local notation "RA" => RandomizedOracleAlgorithm
variable {Report Tail : Type}
namespace Star.Node
variable (A : Node Report)
/-- After a batch the seals of the names are laid. -/
def naming (file : A.face.BatchFile) (σ : A.program.State) : RA A.program.State := match file, σ.2.2.2.getLast? with
  | some (.inl _), some (draft, _) => (A.core.salts draft).bind fun z => .done (programAll σ.1 z.2, σ.2)
  | _, _ => .done σ
/-- Each slot is opened at its first ask, and its file is kept. -/
def bySlot (σ : A.program.State) (files : ℕ → ℕ → Option Bytes) (turn : ℕ) (ask : Option ℕ) (told : Option (List Report)) : RA (Option A.face.Part × A.program.State × (ℕ → ℕ → Option Bytes)) :=
  match (batchAt σ.2.1 turn).bind (σ.2.2.2[·]?), told with
  | some (draft, _), some reports => (A.core.salts draft).bind fun z =>
    let slots := cutTo ask (List.range (A.protocol draft.outcome.1).slots); let opened slot := A.core.open draft (z.1 slot) slot (reports[ask.elim slot fun _ => 0]?.bind A.honest.verdictOf)
    let file slot := (files turn slot).getD (opened slot).1
    .done (some (draft.files, slots.map file, reports), (programAll σ.1 ((slots.filter (files turn · = none)).map (opened · |>.2)), σ.2), update files turn fun slot => if slot ∈ slots then some (file slot) else files turn slot)
  | _, _ => .done (none, σ, files)
end Star.Node
/-- Life.program, which opens slots by the ask and reads only what the ask shows. -/
def Kits.Life.slotsProgram (A : Kits.Life Report Tail) (y : A.Begun) : Program (A.node.face.asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List Report)) where
  State := (A.program y).State × (ℕ → ℕ → Option Bytes)
  laid σ := σ.1.2.1
  start := (A.program y).start.bind fun s => .done (s.1, s.2.1, s.2.2, fun _ _ => none)
  batch σ move requests told := ((A.program y).batch σ.1 move requests told).bind fun made => (A.node.naming made.1 made.2.2.2).bind fun u => .done (made.1, made.2.1, (made.2.2.1, u), σ.2)
  part σ t ask told := (A.node.bySlot σ.1.2 σ.2 t ask told).bind fun u => .done (u.1, (σ.1.1, u.2.1), u.2.2)
section
variable [Fintype Tail] [Nonempty Tail] (S : Kits.Sites Report Tail)
/-- The copies by the ask, which start as these. -/
def Kits.Sites.slotsCopies {X : Type} (start : RA (Commitment × X × S.toKits.program.State)) : Program (({ S.face with Published := X } : Interface).asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List Report)) :=
  { Program.all (I := (Ride.Linked Unit Report).asking (Option ℕ)) fun e => (S.life e).slotsProgram (S.life e).any with start := start.bind fun s => .done (s.1, s.2.1, fun e => (s.2.2.1 e, fun _ _ => none), s.2.2.2) }
/-- **Sites.simulator, which opens each slot at its first ask.** -/
def Kits.Sites.slotsProgram : Program ((nodes S.node).asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List Report)) := Kits.before (S.turns.asking _) (S.slotsCopies S.toKits.program.start)
variable {X : Type} (first : ∀ e, (S.life e).types.Randomness → (S.node (S.site e)).T.Randomness) (more : (∀ i, (S.node i).T.Randomness) → RA X)
def Joint.slotsProgram : Program (((nodes S.node).also X).asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List Report)) :=
  Kits.before ((Joint.turns S X).asking _) (S.slotsCopies (Joint.copies (more ∘ Joint.draws S first)).start)
/-- The same for Joint.program. -/
def Joint.slotsSimulator : ServiceSimulator (((nodes S.node).also X).asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List Report)) := (Joint.slotsProgram S first more).simulator.extend (same _).remembering
end
def Star.Program.perAsk {I : Interface} {A B : Type} (Q : Program I A B) : Program I A (I.Ask → B) := { Q with part σ i a told := Q.part σ i a (told a) }
namespace OwnSlot
variable {most : ℕ} {B : Type}
theorem flat_get {s} (lt : s < most) : ∀ {H : List (List Bytes × B)} {i}, (∀ h ∈ H, h.1.length = most) → (H.flatMap (·.1)).getD (i * most + s) [] = H[i]?.elim [] (·.1.getD s [])
  | [], _, _ => rfl
  | h :: _, 0, k => by rw [List.flatMap_cons, zero_mul, zero_add, List.getD_append _ _ _ _ (k h (.head _) ▸ lt)]; rfl
  | h :: _, i + 1, k => by
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by rw [k h (.head _), add_one_mul]; omega), k h (.head _), show (i + 1) * most + s - most = i * most + s by rw [add_one_mul]; omega, flat_get lt fun x m => k x (.tail _ m)]; rfl
theorem flat_length : ∀ {H : List (List Bytes × B)}, (∀ h ∈ H, h.1.length = most) → (H.flatMap (·.1)).length = H.length * most
  | [], _ => by simp
  | h :: _, k => by rw [List.flatMap_cons, List.length_append, flat_length fun x m => k x (.tail _ m), k h (.head _), List.length_cons, add_one_mul, add_comm]
section
variable (A : Node Report) (small : ∀ m, (A.protocol m).slots ≤ most)
def Holds (most : ℕ) (H : List (List Bytes × Option (List Report))) (σ τ : A.program.State) (files : ℕ → ℕ → Option Bytes) : Prop := (σ.2.1 = τ.2.1 ∧ σ.2.2.1 = τ.2.2.1) ∧ (∀ h ∈ H, h.1.length = most) ∧
  Behind A.honest most σ.2.1.length 0 (H.flatMap (·.1)) σ.2.1 (H.map (·.2)) σ.2.2.2 τ.2.2.2 files σ.1 τ.1
theorem Behind.room {count n z t kept a b files L L'} (k : Behind A.honest most count n z t kept a b files L L') (n') : Behind A.honest most (t.length + n') n' z t kept a b files L L' := ⟨⟨k.1.1, k.1.2.1, k.1.2.2.1, k.1.2.2.2.1, rfl⟩, k.2⟩
variable {A} {H σ τ files}
include small
theorem Holds.laid (k : Holds A most H σ τ files) {y} (u : ∀ h ∈ H, ∀ x ∈ h.1, x ∉ Hit y) : σ.1 y = τ.1 y := by
  obtain ⟨c, live, g, lies, seen, none', some'⟩ := k.2.2
  refine lies.off y fun x m e => ?_
  obtain ⟨-, s, a, -, b⟩ := Behind.hidden small c.2.2.2.1 none' some' x m; obtain ⟨h, m, a⟩ := List.mem_flatMap.1 a
  exact u h m s a (e ▸ b)
theorem Holds.idle (k : Holds A most H σ τ files) {x} (no : x ≠ .batch) (r b) {y : List Bytes} (l : y.length = most) : Holds A most (H ++ [(y, b)]) (σ.1, σ.2.1 ++ [x], r, σ.2.2.2) (τ.1, τ.2.1 ++ [x], r, τ.2.2.2) files :=
  ⟨⟨congrArg (· ++ _) k.1.1, rfl⟩, List.forall_mem_append.2 ⟨k.2.1, List.forall_mem_singleton.2 l⟩, by simpa using ((k.2.2.room A 1).idle no b l small).room A 0⟩
/-- A batch, whose part is made at once or by the ask. -/
theorem Holds.batch (k : Holds A most H σ τ files) {q} (own : ∀ y ∈ ins q, HasUse [6, 23] y) (d f reports T) :
    Over (lazily (A.program.part (programAll σ.1 q, σ.2.1 ++ [.batch], σ.2.2.1, σ.2.2.2 ++ [(d, none)]) H.length () (some reports)) T)
      ((lazily (A.naming (some (.inl f)) (programAll τ.1 q, τ.2.1 ++ [.batch], τ.2.2.1, τ.2.2.2 ++ [(d, none)])) T).bind fun y => (draws (List.replicate most (lawOf (drawBytes 32)))).map (y, ·))
      fun p y => y.2.length = most ∧ ((y.2.Nodup ∧ ∀ h ∈ H, ∀ s ∈ y.2, s ∉ h.1) → p.2 = y.1.2 ∧ Holds A most (H ++ [(y.2, some reports)]) p.1.2 y.1.1 files) := by
  obtain ⟨L, t, r, a⟩ := σ; obtain ⟨L', _, _, b⟩ := τ; obtain ⟨⟨⟨⟩, ⟨⟩⟩, long, u⟩ := k
  have c : H.length = t.length := by simpa using u.1.1
  have at' : batchAt (t ++ [.batch]) t.length = some a.length := by simp [batchAt, show a.length = _ from u.1.2.1]
  simp only [lazily, Node.program, Node.bitCheck, Node.naming, c, at', List.getLast?_concat, List.getElem?_concat_length, Ride.assoc, RandomizedOracleAlgorithm.bind, answeredBy_map']
  erw [salts_law A.honest d T]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
  refine .both fun names => ?_
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (small d.outcome.1)
  refine unused fun _ => ?_
  conv => enter [2]; rw [hj, List.replicate_add, draws_append, PMF.map_bind]
  refine (supported _).bind ?_
  rintro x _ ⟨rfl, mx⟩
  rw [PMF.map_comp]
  refine .of ((supported _).bind fun y _ ⟨e, my⟩ => e ▸ .pure ?_) (PMF.bind_const ..).symm rfl
  have lx := draws_length mx; have ly := draws_length my; rw [List.length_replicate] at lx ly
  have l : (x ++ y).length = most := by rw [List.length_append, lx, ly, hj]
  refine ⟨l, fun new => ⟨rfl, ⟨rfl, rfl⟩, List.forall_mem_append.2 ⟨long, List.forall_mem_singleton.2 l⟩, ?_⟩⟩
  have v := ((u.room A 1).tables (fun _ _ k _ => k.other (l := [6, 23]) own) small).batch small d reports none l ⟨new.1, fun s m k => let ⟨h, a, c⟩ := List.mem_flatMap.1 k; new.2 h a s m c⟩
    (List.forall_mem_append.2 ⟨fun s m => Twin.drawBytes_length (draws_mem mx s m), fun s m => Twin.drawBytes_length (draws_mem my s m)⟩)
  have e {β} (f : Bytes × Bytes × Digest → β) : (List.range (A.protocol d.outcome.1).slots).map (fun slot => f (A.honest.drafter.open d ((x ++ y).getD slot []) slot (reports[slot]?.bind A.honest.verdictOf))) =
      ((List.range (A.protocol d.outcome.1).slots).map fun slot => A.honest.drafter.open d (x.getD slot []) slot (reports[slot]?.bind A.honest.verdictOf)).map f :=
    (List.map_congr_left fun s m => by rw [List.getD_append _ _ _ _ (lx ▸ List.mem_range.1 m)]; rfl).trans List.map_map.symm
  dsimp only at v; rw [e (·.1), e (·.2)] at v
  have app T p q : programAll T (p ++ q) = programAll (programAll T p) q := List.foldl_append
  dsimp only [comp]; rw [app, List.set_append_right _ _ le_rfl, Nat.sub_self, List.flatMap_append, List.map_append, List.flatMap_singleton]
  exact (v.tables (fun _ _ l _ => l.other (l := [26]) (by simp only [ins, List.forall_mem_map]; exact fun _ _ => ⟨26, .head _, _, rfl⟩)) small).room A 0
/-- An ask. -/
theorem Holds.part (pos : 0 < most) (τ : A.program.State) (files i ask told) : ∃ (R : ℕ → Prop) (K : List Bytes → Option A.face.Part × A.program.State × (ℕ → ℕ → Option Bytes)),
    (∀ T, lazily (A.bySlot τ files i ask told) T = (draws (List.replicate most (lawOf (drawBytes 32)))).map (K ·, T)) ∧
    ∀ H σ y w s b, Holds A most H σ τ files → H[i]? = some (s, b) → b.map (cutTo ask) = told → w.length = most → (∀ j < most, s.getD j [] = if R j then y.getD j [] else w.getD j []) →
      ∃ p, A.program.part σ i () b = .done (p, σ) ∧ p.map (slotPart ask) = (K y).1 ∧ Holds A most (H.set i (w, b)) σ (K y).2.1 (K y).2.2 := by
  obtain ⟨L', t, r, b'⟩ := τ
  have lens {H : List (List Bytes × Option (List Report))} {w b} (long : ∀ h ∈ H, h.1.length = most) (lw : List.length w = most) : ∀ h ∈ H.set i (w, b), h.1.length = most := fun h m => (List.mem_or_eq_of_mem_set m).elim (long h) (· ▸ lw)
  have told' {H : List (List Bytes × Option (List Report))} {s w b} (e : H[i]? = some (s, b)) : (H.set i (w, b)).map (·.2) = H.map (·.2) := by
    obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
    rw [List.map_set, show b = (H.map (·.2))[i]'(by simpa using lt) by simp [e], List.set_getElem_self]
  by_cases yes : ∃ j d x r', batchAt t i = some j ∧ b'[j]? = some (d, x) ∧ told = some r'
  · obtain ⟨j, d, x, r', e, e₁, rfl⟩ := yes
    let n := (A.protocol d.outcome.1).slots; let slots := cutTo ask (List.range n)
    let opened (y : List Bytes) slot := A.honest.drafter.open d (y.getD slot []) slot (r'[ask.elim slot fun _ => 0]?.bind A.honest.verdictOf); let file y slot := (files i slot).getD (opened y slot).1
    let K (y : List Bytes) : Option A.face.Part × A.program.State × (ℕ → ℕ → Option Bytes) := (some (d.files, slots.map (file y), r'), (programAll L' ((slots.filter (files i · = none)).map (opened y · |>.2)), t, r, b'), update files i fun slot => if slot ∈ slots then some (file y slot) else files i slot)
    obtain ⟨rest, room⟩ := Nat.exists_eq_add_of_le (small d.outcome.1)
    refine ⟨fun s => s ∈ slots ∧ files i s = none, fun y => K (y.take n), fun T => .trans ?_ (draws_block _ (room.trans (zero_add _).symm) (K ·, T)), ?_⟩
    · simp only [lazily, Node.bySlot, e, e₁, Option.bind_some, answeredBy_map']
      erw [salts_law A.honest d T]
      simp only [PMF.map_bind, PMF.map_comp, comp_def, PMF.bind_const]; rfl
    rintro H ⟨L, _, _, a⟩ y w s b ⟨⟨⟨⟩, ⟨⟩⟩, long, u⟩ at' cut lw mix
    obtain ⟨d', reports, whole, x', f₁, f₂, f₃, k⟩ := u.part small (ask := ask) (y := List.replicate (i * most) [] ++ y) (w := (H.set i (w, b)).flatMap (·.1)) e (by rw [flat_length (lens long lw), flat_length long, List.length_set])
    cases e₁.symm.trans f₂
    obtain rfl : b = some reports := by simpa [at'] using f₃
    obtain rfl : cutTo ask reports = r' := Option.some.inj cut
    simp only [List.drop_left' List.length_replicate] at k
    obtain ⟨cuts, k⟩ := k fun p => by
      obtain ⟨q, c, lt, rfl⟩ : ∃ q c, c < most ∧ p = q * most + c := ⟨p / most, p % most, Nat.mod_lt _ pos, (Nat.div_add_mod' ..).symm⟩
      have same {s'} (m : s' ∈ slots) : q * most + c = i * most + s' ↔ q = i ∧ c = s' := by
        have l := (mem_cutTo.1 m).1.trans_le (small _)
        exact ⟨fun e => by have := congrArg (· / most) e; simp [Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt lt, Nat.div_eq_of_lt l] at this; subst this; exact ⟨rfl, Nat.add_left_cancel e⟩, fun e => e.1 ▸ e.2 ▸ rfl⟩
      rw [flat_get lt long, flat_get lt (lens long lw)]
      by_cases z : q = i
      · subst z; rw [at', List.getElem?_set_self (List.getElem?_eq_some_iff.1 at').1, List.getD_append_right _ _ _ _ (by simp), List.length_replicate, Nat.add_sub_cancel_left]
        refine (mix c lt).trans ?_
        by_cases m : c ∈ slots ∧ files q c = none
        · rw [if_pos m, if_pos ⟨c, m.1, m.2, rfl⟩]
        · rw [if_neg m, if_neg fun ⟨_, a, f, g⟩ => m (((same a).1 g).2 ▸ ⟨a, f⟩)]; rfl
      · rw [if_neg fun ⟨_, m, _, g⟩ => z ((same m).1 g).1, List.getElem?_set_ne (Ne.symm z)]
    refine ⟨some (d.files, whole, reports), by simp only [Node.program, Node.bitCheck, e, show a[j]? = _ from f₁]; rfl, congrArg (fun l => some (d.files, l, _)) cuts, ⟨rfl, rfl⟩, lens long lw, ?_⟩
    rw [told' at']; exact k
  refine ⟨fun _ => False, fun _ => (none, (L', t, r, b'), files), fun T => .trans ?_ (undrawn' ..), ?_⟩
  · simp only [lazily, Node.bySlot]
    split; swap; · rfl
    obtain ⟨j, e, e'⟩ := Option.bind_eq_some_iff.1 ‹Option.bind _ _ = _›
    exact absurd ⟨j, _, _, _, e, e', rfl⟩ yes
  rintro H ⟨L, _, _, a⟩ y w s b ⟨⟨⟨⟩, ⟨⟩⟩, long, u⟩ at' cut lw mix
  obtain ⟨lt, at''⟩ := List.getElem?_eq_some_iff.1 at'
  obtain rfl : s = w := have := long _ (List.mem_of_getElem? at'); List.ext_getElem (this.trans lw.symm) fun j p q => by simpa [p, q] using mix j (lw ▸ q)
  rw [← at'', List.set_getElem_self]
  cases e : batchAt t i
  · exact ⟨none, by simp only [Node.program, Node.bitCheck, e]; rfl, rfl, ⟨rfl, rfl⟩, long, u⟩
  obtain ⟨d', reports, whole, x', f₁, f₂, f₃, -⟩ := u.part small (ask := ask) (y := y) e rfl
  obtain rfl : b = some reports := by simpa [at'] using f₃
  exact absurd ⟨_, _, _, _, e, f₂, cut.symm⟩ yes
omit small in
theorem fitted_points {m d l told} : ∀ y ∈ ins ((List.range (A.protocol m).slots).flatMap fun slot => (((A.fitted m d l told).lookup slot).join.map (·.2)).getD []), HasUse [6, 23] y := fun y m' => by
  obtain ⟨_, m'', rfl⟩ := List.mem_map.1 m'; clear m'; rename' m'' => m'; obtain ⟨slot, -, m'⟩ := List.mem_flatMap.1 m'
  generalize e : List.lookup slot _ = o at m'
  obtain _ | _ | o := o; iterate 2 cases m'
  obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e
  obtain ⟨⟨⟨q, p⟩, s⟩, -, e⟩ := List.mem_map.1 (e ▸ List.mem_append_right _ (.head _) :)
  have k := (seat_points A.core.toDrafter m (s.1 + 1) d s (q, p)).2
  simp only [seatAt, if_pos (Nat.lt_succ_self _), (Prod.mk.inj e).2] at k
  exact (k _ (List.mem_map_of_mem m')).1
end
/-- One copy. -/
def lifeLazy (A : Kits.Life Report Tail) (y : A.Begun) (small : ∀ m, (A.Q m).slots ≤ most) (pos : 0 < most) :
    Lazy (A.program y) (A.slotsProgram y).perAsk () slotPart (fun told ask => told.map (cutTo ask)) (fun now later => now.isSome → later.isSome) most where
  Ahead H σ τ := σ.1 = τ.1.1 ∧ Holds A.node most H σ.2 τ.1.2 τ.2
  laid _ _ _ y r u := r.2.laid small u
  turns := by
    rintro H ⟨kept, L, t, r, a⟩ ⟨⟨_, L', t', r', a'⟩, files⟩ move l told later T fine ⟨⟨⟩, k⟩
    obtain ⟨⟨⟩, ⟨⟩⟩ := k.1
    have c : H.length = t.length := by simpa using k.2.2.1.1
    have none' : batchAt (t ++ [.refused]) t.length = none := by simp [batchAt]
    obtain _ | m := move <;> obtain _ | told := told <;> simp only [Program.perAsk, Kits.Life.slotsProgram, Kits.Life.program]
    on_goal 4 => split
    on_goal 4 =>
      obtain _ | reports := later; · cases fine rfl
      simp only [lazily, Ride.assoc, answeredBy_bind, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_bind, PMF.pure_bind, pure]
      refine .both fun d => ?_
      let P i : A.node.face.Package := some (((A.node.fitted m d.1 l told).getD i default).map id (·.map (·.1)))
      exact .of ((k.batch small fitted_points d.1 _ reports d.2).map (f := fun p => (_, P, (kept, p.1.2), p.2)) (g := fun y => (((_, P, (kept, y.1.1), files), y.1.2), y.2)) fun p y u => ⟨u.1, fun new => ⟨rfl, rfl, (u.2 new).1, rfl, (u.2 new).2⟩⟩)
        (PMF.map_comp ..) (by simp only [PMF.map_bind, PMF.map_comp, comp_def]; rfl)
    all_goals
      simp only [lazily, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.pure_bind, pure, Node.program, Node.bitCheck, Node.naming, c, none', PMF.pure_map]
      exact spare fun y e => ⟨e, fun _ => ⟨rfl, rfl, rfl, rfl, k.idle small (x := .refused) nofun r _ e⟩⟩
  part := by
    rintro ⟨⟨kept, τ⟩, files⟩ i ask told
    obtain ⟨R, K, law, lies⟩ := Holds.part small pos τ files i ask (told ask)
    refine ⟨R, fun y => ((K y).1, (kept, (K y).2.1), (K y).2.2), fun T => by simp only [Program.perAsk, Kits.Life.slotsProgram, lazily, answeredBy_map', law T, PMF.map_comp]; rfl, ?_⟩
    rintro H ⟨_, σ⟩ y w s b ⟨⟨⟩, k⟩ at' rfl lw mix
    obtain ⟨p, e, u, v⟩ := lies H σ y w s b k at' rfl lw mix
    exact ⟨p, by simp only [Kits.Life.program, e]; rfl, u, rfl, v⟩
section
variable {I : Interface} [Inhabited I.Package] {A B : Type}
def steady (S : ServiceSimulator I A B) : Consistent (S.extend (same I).remembering) := by
  have asked σ x r (u : r ∈ ((S.extend (same I).remembering).query σ x).support) : (σ.1.1.lookup x = some r.1 ∧ r.2 = σ) ∨ σ.1.1.lookup x = none ∧ r.2.1.1 = (x, r.1) :: σ.1.1 := by
    obtain ⟨⟨log, _⟩, σ⟩ := σ
    cases e : log.lookup x <;> simp only [ServiceSimulator.extend, Extension.remembering, same, e, Option.elim, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.bind_bind, PMF.pure_bind] at u
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact .inr ⟨rfl, rfl⟩
    · cases (PMF.mem_support_pure_iff ..).1 u; exact .inl ⟨rfl, rfl⟩
  refine ⟨fun σ y => σ.1.1.lookup y, ?_, fun σ x r u => ?_, fun σ x r u y d e => ?_, ?_, ?_⟩
  · rintro ⟨⟨log, _⟩, σ⟩ x d e
    simp only [ServiceSimulator.extend, Extension.remembering, show log.lookup x = some d from e, Option.elim, RandomizedOracleAlgorithm.answeredBy, bind, pure, PMF.pure_bind]
  · obtain ⟨a, b⟩ | ⟨-, b⟩ := asked σ x r u; exacts [b ▸ a, by simp [b]]
  · obtain ⟨-, b⟩ | ⟨a, b⟩ := asked σ x r u; · exact b ▸ e
    have : y ≠ x := by rintro rfl; cases a.symm.trans e
    simpa [b, List.lookup_cons, beq_false_of_ne this] using e
  · rintro ⟨⟨log, _⟩, σ⟩ m l now r u
    simp only [ServiceSimulator.extend, Extension.remembering, same, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.pure_bind] at u
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact .refl _
  · rintro ⟨⟨log, _⟩, σ⟩ i a b r u
    simp only [ServiceSimulator.extend, Extension.remembering, same, bind, pure, RandomizedOracleAlgorithm.bind, RandomizedOracleAlgorithm.answeredBy, PMF.pure_bind, Option.elim] at u
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact .refl _
omit [Inhabited I.Package] in
theorem stillAll {n} {M : Fin n → Type} {s : ∀ i, Service (I.moded (M i))} (k : ∀ i, (s i).Still) : (Service.all s).Still := by
  rintro ⟨σ, who⟩ t a
  simp only [Service.all]; obtain _ | i := who[t]?; · exact ⟨_, rfl⟩
  obtain ⟨p, e⟩ := k i (σ i) ((who.take t).count i) a
  exact ⟨p, by simp only [Option.elim_some, e, RandomizedOracleAlgorithm.bind, update_eq_self]⟩
end
section
variable {M P F : Type}
/-- From a lazy pair to asks by the slot, on any first table. -/
theorem Lazy.askedFrom {Y : Program (bitChecked M P F Report) (Option (List Bool × List ℕ)) (Option (List Report))} {Q : Program ((bitChecked M P F Report).asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List Report))} (g : Lazy Y Q.perAsk () slotPart (fun told ask => told.map (cutTo ask)) (fun now later => now.isSome → later.isSome) most)
    (fresh : g.Starts) {values T₀ s leak parts ε} {limits : Limits M} (still : Service.Still s) (paired : Paired leak)
    (zk : ZeroKnowledgeAtValuesBy values ((Y.simulatorFrom T₀).extend (same _).remembering) s leak { limits with parts := parts + limits.batches } ε) :
    ZeroKnowledgeAtValuesBy values ((Q.simulatorFrom T₀).extend (same _).remembering).perAsk (s.asking () slotPart) (slotLeak leak) { limits with parts } (ε + (limits.queries + limits.batches * most : ℕ) * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) :=
  OwnSlot.asked hit_rare (fun a => Twin.drawBytes_le fun s u s' v _ _ => u.trans v.symm) _ _ still zk (fun n _ => g.world (fresh _) leak paired n) (steady (Q.perAsk.simulatorFrom T₀))
theorem Lazy.asked {Y : Program (bitChecked M P F Report) (Option (List Bool × List ℕ)) (Option (List Report))} {Q : Program ((bitChecked M P F Report).asking (Option ℕ)) (Option (List Bool × List ℕ)) (Option (List Report))} (g : Lazy Y Q.perAsk () slotPart (fun told ask => told.map (cutTo ask)) (fun now later => now.isSome → later.isSome) most)
    (fresh : g.Starts) {s leak parts ε} {limits : Limits M} (still : Service.Still s) (paired : Paired leak)
    (zk : ZeroKnowledgeBy (Y.simulator.extend (same _).remembering) s leak { limits with parts := parts + limits.batches } ε) :
    ZeroKnowledgeBy (Q.simulator.extend (same _).remembering).perAsk (s.asking () slotPart) (slotLeak leak) { limits with parts } (ε + (limits.queries + limits.batches * most : ℕ) * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) :=
  atNoValues.1 (g.askedFrom fresh (T₀ := fun _ => none) still paired (atNoValues.2 zk))
end
def turnLogs [Fintype Tail] [Nonempty Tail] (S : Kits.Sites Report Tail) : Logs S.turns := ⟨(·.2.2), fun _ => rfl, fun _ _ => rfl⟩
variable [Fintype Tail] [Nonempty Tail] (S : Kits.Sites Report Tail) (small : ∀ e m, ((S.life e).Q m).slots ≤ most) (pos : 0 < most)
def copiesLazy {X} (start) : Lazy (I := { S.face with Published := X }) { S.toKits.program with start } (S.slotsCopies start).perAsk () slotPart (fun told ask => told.map (cutTo ask)) (fun now later => now.isSome → later.isSome) most :=
  let g := Lazy.all (I := Ride.Linked Unit Report) (fun e => lifeLazy (S.life e) (S.life e).any (small e) pos) S.toKits.program.start (Program.all (B := Option ℕ → Option (List Report)) (I := (Ride.Linked Unit Report).asking (Option ℕ)) fun e => ((S.life e).slotsProgram (S.life e).any).perAsk).start
  ⟨g.Ahead, g.laid, g.turns, g.part⟩
theorem behindFresh {X Z} {start} {w : Wrap ({ S.face with Published := X } : Interface) (Σ i, Option (S.node i).T.Mode) Z} (c : Logs w) (new : ∀ s, c.log (w.fresh s) = []) (plain : ∀ c p, ∃ y, w.start c p none = .done y)
    (empty : Ends start fun s => s.2.2.2 = [] ∧ ∀ e, (s.2.2.1 e).2.2.1 = [] ∧ (s.2.2.1 e).2.2.2.2 = []) :
    (Lazy.before c (copiesLazy S small pos start)).Starts := fun T => by
  simp only [Program.perAsk, Kits.before, Kits.Sites.slotsCopies, Wrap.asking, lazily, Ride.assoc, RandomizedOracleAlgorithm.bind, answeredBy_bind]
  refine (supported _).bind ?_
  rintro x _ ⟨rfl, m⟩
  obtain ⟨y, e⟩ := plain x.1.1 x.1.2.1; obtain ⟨u, v⟩ := empty _ x m
  simp only [e, RandomizedOracleAlgorithm.withValues, RandomizedOracleAlgorithm.answeredBy, pure, PMF.pure_bind]
  refine .pure ⟨rfl, rfl, rfl, rfl, (congrArg List.length (new _)).symm, rfl, ?_, fun e => ⟨rfl, ⟨rfl, rfl⟩, ?_⟩⟩ <;> simp only [new, only, u, (v _).1, (v _).2]
  exacts [rfl, ⟨nofun, ⟨rfl, rfl, rfl, (Nat.zero_mul _).symm, rfl⟩, fun _ => 0, fun _ => ([], [], default), ⟨fun _ _ => rfl, nofun, nofun⟩, nofun, fun _ _ => rfl, nofun⟩]
include small pos
def sitesLazy : Lazy S.program S.slotsProgram.perAsk () slotPart (fun told ask => told.map (cutTo ask)) (fun now later => now.isSome → later.isSome) most := Lazy.before (turnLogs S) (copiesLazy S small pos _)
theorem sitesStart : (sitesLazy S small pos).Starts := behindFresh S small pos (turnLogs S) (fun _ => rfl) (fun _ _ => ⟨_, rfl⟩)
  ((Ends.any _).bind fun μ _ => (Ends.each (Q := fun e y => y.2.2.2.2.1 = [] ∧ y.2.2.2.2.2.2 = []) fun e => (Ends.any _).bind fun _ _ => .done ⟨rfl, rfl⟩).bind fun _ u => .done ⟨rfl, u⟩)
variable {X : Type} (first : ∀ e, (S.life e).types.Randomness → (S.node (S.site e)).T.Randomness) (more : (∀ i, (S.node i).T.Randomness) → RA X)
omit small pos in
def jointLogs : Logs (Joint.turns S X) := ⟨(·.2.2), fun _ => rfl, fun _ _ => rfl⟩
def jointLazy : Lazy (Joint.program S first more) (Joint.slotsProgram S first more).perAsk () slotPart (fun told ask => told.map (cutTo ask)) (fun now later => now.isSome → later.isSome) most := Lazy.before (jointLogs S) (copiesLazy S small pos _)
theorem jointStarts : (jointLazy S small pos first more).Starts :=
  behindFresh S small pos (jointLogs S) (fun _ => rfl) (fun _ _ => ⟨_, rfl⟩) ((Ends.any _).bind fun _ _ => (Ends.any _).bind fun _ _ => .done ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩)
/-- **The same, whatever files the start adds.** -/
theorem askedJoint {s leak parts ε} {limits : Limits ((nodes S.node).also X).Mode} (still : Service.Still s) (paired : Paired leak) (zk : ZeroKnowledgeBy ((Joint.program S first more).simulator.extend (same _).remembering) s leak { limits with parts := parts + limits.batches } ε) :
    ZeroKnowledgeBy (Joint.slotsSimulator S first more).perAsk (s.asking () slotPart) (slotLeak leak) { limits with parts } (ε + (limits.queries + limits.batches * most : ℕ) * ((limits.batches * most : ℕ) * (1 / 256 ^ 32))) :=
  Lazy.asked (jointLazy S small pos first more) (jointStarts S small pos first more) still paired zk
end OwnSlot
end FlashProve.Compiler
