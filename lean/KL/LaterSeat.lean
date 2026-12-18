-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LaterSeat.lean: a client's file in a draft, with salts that are drawn late; tables with values that are set late. -/
import KL.LaterStep
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Later
open VerifiableInference Prob Function Star
open Ride (expect_swap event_map' event_mono union_le)
open HashCore (bitsOfBytes bitsOfBytes_injective)
local notation "RA" => RandomizedOracleAlgorithm
local notation "Table" => VerifiableInference.Table
variable {α β γ X Y Out : Type}
theorem Over.trans {a : PMF α} {b : PMF β} {c : PMF γ} {R Q} (s : Over a b R) (t : Over b c Q) : Over a c fun x z => ∃ y, R x y ∧ Q y z := fun F G le =>
  (s F (fun y => ⨅ z, ⨅ _ : Q y z, G z) fun x y r => le_iInf₂ fun z q => le x z ⟨y, r, q⟩).trans (t _ G fun y z q => iInf₂_le z q)
theorem answered {q : X → BitString → PMF (Digest × X)} {R : X → X → Prop} {ok} (k : ∀ σ τ y, R σ τ → ok y → Over (q σ y) (q τ y) fun a b => a.1 = b.1 ∧ R a.2 b.2) :
    ∀ (a : RA α) σ τ, a.AsksOnly ok → R σ τ → Over (a.answeredBy q σ) (a.answeredBy q τ) fun a b => a.1 = b.1 ∧ R a.2 b.2
  | .done _, _, _, _, r => .pure ⟨rfl, r⟩
  | .sample _ next, _, _, u, r => .both fun i => answered k (next i) _ _ (u i) r
  | .query y next, _, _, u, r => (k _ _ y r u.1).bind fun ⟨d, _⟩ ⟨_, _⟩ ⟨e, r⟩ => by cases e; exact answered k (next d) _ _ (u.2 d) r

/-! ## Tables -/
def ins (m : Points) : List BitString := m.map (bitsOfBytes ·.1)
theorem program_top (T : Table) : ∀ (p : Points) L, programAll (onTop T L) p = onTop T (programAll L p)
  | [], _ => rfl
  | z :: p, L => (congrArg (programAll · p) (funext fun _ => Option.or_assoc)).trans (program_top T p _)
theorem program_eq (T : Table) (p) : programAll T p = onTop T (programAll (fun _ => none) p) := (congrArg (programAll · p) (funext fun _ => Option.or_none.symm)).trans (program_top T p _)
theorem program_none {p y} (n : y ∉ ins p) : programAll (fun _ => none) p y = none := by_contra fun c => (program_some _ _ _ c).elim (· rfl) n
theorem top_comm (T : Table) {p} {L : Table} (k : ∀ y ∈ ins p, L y = none) : onTop (programAll T p) L = programAll (onTop T L) p := funext fun y => by
  rw [program_eq, program_eq (onTop T L)]
  by_cases m : y ∈ ins p <;> simp [onTop, k, program_none, m]
theorem program_comm (T : Table) {p q} (k : ∀ y ∈ ins p, y ∉ ins q) : programAll (programAll T p) q = programAll (programAll T q) p := by
  rw [program_eq _ q, top_comm T fun y m => program_none (k y m), ← program_eq]
theorem uses {l l' y} (a : HasUse l y) (b : HasUse l' y) (k : ∀ u ∈ l, ∀ v ∈ l', u < 128 ∧ v < 128 ∧ u ≠ v := by decide) : False :=
  let ⟨u, m, _, e⟩ := a; let ⟨v, m', _, e'⟩ := b; let k := k u m v m'; k.2.2 (HashCore.Hide.Twin2.tagged_use k.1 k.2.1 (bitsOfBytes_injective (e.symm.trans e'))).1
def Above (l : List Points) (T T' : Table) : Prop := T = programAll T' l.flatten ∧ ∀ m ∈ l, ∀ y ∈ ins m, HasUse [6, 23] y
theorem ins_flatten {l : List Points} {y} : y ∈ ins l.flatten ↔ ∃ m ∈ l, y ∈ ins m := by simp only [ins, List.map_flatten, List.mem_flatten, List.mem_map (b := _) (l := l), exists_exists_and_eq_and]
namespace Above
variable {l l' : List Points} {T T' : Table} (k : Above l T T')
include k
theorem at' {y} (n : ∀ m ∈ l, y ∉ ins m) : T y = T' y := by rw [k.1, program_eq, onTop, program_none fun c => let ⟨m, a, b⟩ := ins_flatten.1 c; n m a b, Option.or_none]
theorem answer {y} (n : ∀ m ∈ l, y ∉ ins m) : Over (T.answer y) (T'.answer y) fun a b => a.1 = b.1 ∧ Above l a.2 b.2 := (Over.refl _).map fun d _ e => by
  refine e ▸ ⟨by rw [k.at' n], ?_, k.2⟩
  rw [k.1]; exact top_comm T' fun z c => if_neg fun e : z = y => let ⟨m, a, b⟩ := ins_flatten.1 c; n m a (e ▸ b)
theorem blind {a : RA α} (u : a.AsksOnly (¬ HasUse [6, 23, 24, 26] ·)) : Over (a.answeredBy Table.answer T) (a.answeredBy Table.answer T') fun a b => a.1 = b.1 ∧ Above l a.2 b.2 :=
  answered (fun _ _ y r n => r.answer fun m a b => let ⟨u, c, d⟩ := r.2 m a y b; n ⟨u, List.mem_append_left [24, 26] c, d⟩) a _ _ u k
theorem other {q} (u : ∀ y ∈ ins q, HasUse [24, 26] y) : Above l (programAll T q) (programAll T' q) :=
  ⟨by rw [k.1]; exact program_comm _ fun y c d => let ⟨m, a, b⟩ := ins_flatten.1 c; uses (k.2 m a y b) (u y d), k.2⟩
theorem more (u : ∀ m ∈ l', ∀ y ∈ ins m, HasUse [6, 23] y) : Above (l ++ l') (programAll T l'.flatten) T' :=
  ⟨by rw [k.1, List.flatten_append]; exact List.foldl_append.symm, List.forall_mem_append.2 ⟨k.2, u⟩⟩
omit k
theorem lay {m} (k : Above (l ++ m :: l') T T') (u : ∀ m' ∈ l, ∀ y ∈ ins m, y ∉ ins m') : Above (l ++ l') T (programAll T' m) := by
  have app T p q : programAll T (p ++ q) = programAll (programAll T p) q := List.foldl_append
  refine ⟨?_, fun x a => k.2 x (by simp only [List.mem_append, List.mem_cons] at a ⊢; tauto)⟩
  rw [k.1, List.flatten_append, List.flatten_cons, List.flatten_append, app, app, app, program_comm T' fun y a b => let ⟨x, c, d⟩ := ins_flatten.1 b; u x c y a d]
end Above

/-! ## Seats -/
def salted (d : Draft Out) (s : Bytes × Bytes) : Draft Out := { d with slot j := { d.slot j with salt := s.1, replySalt := s.2 } }
def salts : PMF (Bytes × Bytes) := (lawOf (drawBytes 40)).bind fun a => (lawOf (drawBytes 40)).map (a, ·)
variable {Mode P V Report : Type} {verdictOf : Report → Option V} (D : Drafter Mode P Out V Report verdictOf) (mode : Mode) (slots : ℕ)
/-- The slot, the file if the request passes, and the values to set. -/
def seatAt (d : Draft Out) (i : ℕ) (u : ClientRequest × Bool) : (ℕ × Option Bytes) × Points :=
  if i < slots then let f := if u.2 then D.fit mode d i u.1.prompt u.1.output else none; ((i, f.map (·.1)), (f.map (·.2)).getD []) else (default, [])
def seat (d : Draft Out) (i : ℕ) (u : ClientRequest × Bool) := salts.map fun s => seatAt D mode slots (salted d s) i u
theorem seat_points (d i u) : let l := ins (seatAt D mode slots d i u).2; l.length ≤ 2 ∧ ∀ y ∈ l, HasUse [6, 23] y ∧ (Heads y (d.slot i).salt ∨ Heads y (d.slot i).replySalt) := by
  unfold seatAt; split; swap; · exact ⟨Nat.zero_le _, nofun⟩
  dsimp only; split; swap; · exact ⟨Nat.zero_le _, nofun⟩
  unfold Drafter.fit
  cases D.masks mode d.outcome i u.1.prompt u.1.output; · exact ⟨Nat.zero_le _, nofun⟩
  refine ⟨le_rfl, ?_⟩
  rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩)
  exacts [⟨⟨23, by decide, _, rfl⟩, .inr ⟨_, _, rfl⟩⟩, ⟨⟨6, by decide, _, rfl⟩, .inl ⟨6, _, by simp only [List.append_assoc]; rfl⟩⟩]
set_option exponentiation.threshold 400 in
theorem seat_rare (d i u) : Rare (fun x => ins x.2) (seat D mode slots d i u) := .map ⟨fun y => by
  have one := Twin.drawBytes_le (n := 40) (E := {s | Heads y s}) fun s a s' b u v => Heads.one a b (u.trans v.symm)
  refine le_trans (event_mono _ fun s _ m => ?_) ((union_le salts [Prod.fst, Prod.snd] (fun f => {s | Heads y (f s)}) (ε := 1 / 256 ^ 40) ?_).trans ?_)
  · simpa [salted] using ((seat_points D mode slots _ i u).2 y m).2
  · rintro _ (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩)
    exacts [(HashCore.Hide.Twin2.kernel_fst _ _ {s | Heads y s}).trans_le one, HashCore.Hide.Twin2.bind_le fun _ => (event_map' ..).trans_le one]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]; norm_num, fun _ _ => (seat_points ..).1⟩
def saltAt (d : Draft Out) (i : ℕ) (s : Bytes × Bytes) : Draft Out := { d with slot := update d.slot i ((salted d s).slot i) }
def Fresh (μ : PMF (Draft Out × X)) : Prop := ∀ i < slots, μ = μ.bind fun z => salts.map fun s => (saltAt z.1 i s, z.2)
abbrev bare (d : Draft Out) := salted d ([], [])
theorem spread {μ : PMF (Draft Out × X)} (fresh : Fresh slots μ) : ∀ L : List ((ClientRequest × Bool) × ℕ), (L.map (·.2)).Nodup →
    Over μ (μ.bind fun z => (draws (L.map fun u => seat D mode slots z.1 u.2 u.1)).map (z, ·)) fun a b => bare a.1 = bare b.1.1 ∧ a.2 = b.1.2 ∧ b.2 = L.map fun u => seatAt D mode slots a.1 u.2 u.1
  | [], _ => .of (.both fun z => .of (.pure ⟨rfl, rfl, rfl⟩) rfl (PMF.pure_map ..)) (PMF.bind_pure _).symm rfl
  | (u, i) :: L, nd => by
    have same d d' j (v) (a : d.outcome = d'.outcome) (b : d.slot j = d'.slot j) : seatAt D mode slots d j v = seatAt D mode slots d' j v := by simp only [seatAt, Drafter.fit, a, b]
    obtain ⟨r, law, hr⟩ : ∃ r : Draft Out → Bytes × Bytes → Draft Out, (μ = μ.bind fun z => salts.map fun s => (r z.1 s, z.2)) ∧ ∀ d s, bare (r d s) = bare d ∧
        seatAt D mode slots (salted d s) i u = seatAt D mode slots (r d s) i u ∧ ∀ j ≠ i, (r d s).slot j = d.slot j := by
      by_cases lt : i < slots
      · refine ⟨(saltAt · i), fresh i lt, fun d s => ⟨congrArg (Draft.mk _ _ _) (funext fun j => ?_), same _ _ _ _ rfl (Eq.symm (update_self ..)), fun j ne => update_of_ne ne ..⟩⟩
        by_cases e : j = i <;> simp [saltAt, salted, e]
      · exact ⟨fun d _ => d, (PMF.bind_pure _).symm.trans (congrArg _ (funext fun z => (PMF.map_const ..).symm)), fun _ _ => ⟨rfl, by simp only [seatAt, if_neg lt], fun _ _ => rfl⟩⟩
    refine .of (Over.bind (k := fun z => salts.map fun s => (r z.1 s, z.2)) (k' := fun b => salts.map fun s => (b.1, seatAt D mode slots (salted b.1.1 s) i u :: b.2)) (spread fresh L (List.nodup_cons.1 nd).2)
      fun a b ⟨x, y, z⟩ => (Over.refl _).map fun s _ e => e ▸ ⟨(hr ..).1.trans x, y, congrArg₂ _ ((congrArg (seatAt D mode slots <| salted · s) x.symm ▸ rfl : _ = _).trans (hr a.1 s).2.1) (z.trans (List.map_congr_left fun v m => ?_))⟩) law ?_
    · exact same _ _ _ _ (congrArg (·.outcome) (hr ..).1.symm :) ((hr ..).2.2 _ fun c => (List.nodup_cons.1 nd).1 (List.mem_map.2 ⟨v, m, c⟩)).symm
    rw [PMF.bind_bind]
    refine congrArg _ (funext fun z => ?_)
    rw [List.map_cons, draws, seat, PMF.bind_map, PMF.bind_map, PMF.map_bind]
    simp only [comp_def, PMF.map_comp]
    exact PMF.bind_comm ..
theorem flat_range {f : ℕ → List α} {m} (k : ∀ i ≥ m, f i = []) : ∀ n ≥ m, (List.range n).flatMap f = (List.range m).flatMap f := fun n le => by
  induction le with
  | refl => rfl
  | step le ih => rw [List.range_succ, List.flatMap_append, ih]; simp [k _ le]
/-- What the simulator makes if all collude. -/
theorem fitted_eq (d : Draft Out) (x : List (ClientRequest × Bool)) :
    let fitted := (((x.map (·.1)).zip (x.map (·.2))).zip ((List.range (x.map (·.2)).length).filterMap fun slot => if lt : slot < slots then some (⟨slot, lt⟩ : Fin _) else none)).map fun ((request, passes), slot) =>
      (slot.val, if passes then D.fit mode d slot request.prompt request.output else none)
    let made := x.zipIdx.map fun u => seatAt D mode slots d u.2 u.1
    (List.range x.length).map (fun i => (fitted.getD i default).map id (·.map (·.1))) = made.map (·.1) ∧
    ((List.range slots).flatMap fun slot => ((fitted.lookup slot).join.map (·.2)).getD []) = (made.map (·.2)).flatten := by
  intro fitted made
  have seats n : ((List.range n).filterMap fun slot => if lt : slot < slots then some (⟨slot, lt⟩ : Fin _) else none).map Fin.val = List.range (min n slots) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filterMap_append, List.map_append, ih]
      by_cases lt : n < slots
      · simp [lt, min_eq_left lt.le, List.range_succ]
      · simp [lt, min_eq_right (Nat.le_of_not_lt lt), min_eq_right (Nat.le_succ_of_le (Nat.le_of_not_lt lt))]
  let G i := x[i]?.bind fun u : ClientRequest × Bool => if u.2 then D.fit mode d i u.1.prompt u.1.output else none
  have e : fitted = (List.range (min x.length slots)).map fun i => (i, G i) := by
    refine Eq.trans (b := (x.zip (List.range (min x.length slots))).map fun u => (u.2, if u.1.2 then D.fit mode d u.2 u.1.1.prompt u.1.1.output else none)) ?_ (List.ext_getElem (by simp) fun i a b => ?_)
    · simp only [fitted, List.zip_map', List.map_id', List.length_map]; rw [← seats, List.zip_map_right, List.map_map]; rfl
    · simp only [List.length_map, List.length_range, lt_min_iff] at b; simp [G, b]
  have look (n i) : ((List.range n).map fun i => (i, G i)).lookup i = if i < n then some (G i) else none := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.lookup_append, ih]
      rcases lt_trichotomy i n with c | rfl | c
      exacts [by simp [c, c.le], by simp, by simp [c.not_gt, c.not_ge, List.lookup, beq_false_of_ne c.ne']]
  rw [e]
  refine ⟨List.ext_getElem (by simp [made]) fun i a b => ?_, ?_⟩
  · simp only [List.length_map, List.length_range] at a
    by_cases lt : i < slots <;> simp [made, seatAt, G, a, lt]; rfl
  simp only [look]
  rw [flat_range (m := min x.length slots) (fun i le => by rw [if_neg le.not_gt]; rfl) _ (min_le_right ..), ← flat_range (fun i le => by rw [if_neg le.not_gt]; rfl) _ (min_le_left ..), List.flatMap]
  refine congrArg _ (List.ext_getElem (by simp [made]) fun i a b => ?_)
  simp only [List.length_map, List.length_range] at a
  by_cases lt : i < slots <;> simp [made, seatAt, G, a, lt]
theorem made_sealed (d) (L : List ((ClientRequest × Bool) × ℕ)) : ∀ m ∈ (L.map fun u => seatAt D mode slots d u.2 u.1).map (·.2), ∀ y ∈ ins m, HasUse [6, 23] y :=
  List.forall_mem_map.2 (List.forall_mem_map.2 fun _ _ y m => ((seat_points ..).2 y m).1)
variable {W G : Type} {p : Protocol W G V}
def reseat (q : p.Prover) (i : ℕ) (f : Seat → Seat) : p.Prover := { q with seat := update q.seat i (f (q.seat i)) }
/-- The tape asks nothing, and the two salts of a client's file are uniform beside all else. -/
def Seated (tape : RA X) (prover : X → p.Prover) : Prop := tape.QueryBound 0 ∧ ∀ i < p.slots,
  FreshIn (lawOf tape) prover 40 (fun salt q => reseat q i ({ · with salt })) ∧ FreshIn (lawOf tape) prover 40 fun replySalt q => reseat q i ({ · with replySalt })
theorem Seated.fresh {tape : RA X} {prover : X → p.Prover} (h : Seated tape prover) (k : p.Prover → RA (Draft Out))
    (hk : ∀ q i s, k (reseat q i ({ · with salt := s.1, replySalt := s.2 })) = (k q).bind fun d => .done (saltAt d i s)) (T) : Fresh p.slots ((tape.bind fun t => k (prover t)).answeredBy Table.answer T) := fun i lt => by
  obtain ⟨a, b⟩ := h.2 i lt
  have e : (tape.bind fun t => k (prover t)).answeredBy Table.answer T = ((lawOf tape).map prover).bind fun q => (k q).answeredBy Table.answer T := by
    rw [answeredBy_bind, Twin2.answeredBy_quiet _ (fun _ _ => false) _ _ h.1, PMF.bind_map, PMF.bind_map]; rfl
  have law : (lawOf tape).map prover = ((lawOf tape).map prover).bind fun q => salts.map fun s => reseat q i ({ · with salt := s.1, replySalt := s.2 }) := by
    refine b.trans ((PMF.bind_map _ prover fun q => (lawOf (drawBytes 40)).map fun replySalt => reseat q i ({ · with replySalt })).symm.trans ?_)
    conv_lhs => rw [a]
    simp only [salts, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def, reseat, update_self, update_idem]
  rw [e]
  conv_lhs => rw [law]
  simp only [PMF.bind_bind, PMF.bind_map, comp_def, hk, answeredBy_map']
  exact congrArg _ (funext fun q => PMF.bind_comm ..)
theorem seated_salted {tape : RA X} (quiet : tape.QueryBound 0) (prover : X → p.Prover) {trees leaves} (few : p.slots ≤ trees) (two : 2 ≤ leaves) :
    Seated (withSalts tape trees leaves 40) fun t => (prover t.1).salted t.2 := by
  refine ⟨withSalts_noQuery quiet .., fun i lt => ⟨freshIn_withSalts fun t => .inl ⟨0, by omega, i, lt.trans_le few, 0, by omega, rfl, fun σ s => ?_⟩, freshIn_withSalts fun t => .inl ⟨0, by omega, i, lt.trans_le few, 1, by omega, rfl, fun σ s => ?_⟩⟩⟩
  all_goals
    simp only [reseat, Protocol.Prover.salted, Attempts.salted_other _ _ _ _ _ Nat.two_pos, Protocol.Prover.mk.injEq, true_and, and_true]
    funext other
    by_cases same : other = i <;> simp [same]
end FlashProve.Compiler.Later
