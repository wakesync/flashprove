-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Blind.Benches
import Proofs.Blind.Stages
import Proofs.JointSource.Picked

/-! Halls, simulated from the same seats under other tables. -/

set_option backward.do.legacy true
set_option backward.defeqAttrib.useBackward true
set_option backward.inferInstanceAs.wrap false
set_option linter.auxLemma false
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped Proofs.Blind.Kernel
open scoped ENNReal Classical
attribute [local irreducible] FlashProve.Compiler.withSalts

namespace HallBy
variable {G : FloorBy} (J : HallBy G)

/-- Other tables for the seats, with ties on the same equality files and plans. -/
structure Other where
  tables : ∀ i, (J.seat i).Tables
  tie : ∀ e, (J.seat (J.memberOf e)).TieBy (tables _) (J.guard e)
  same : ∀ e, J.guard e = J.guard (J.maker (J.rootOf e)) ∧ (tie e).joined.told = (tie (J.maker (J.rootOf e))).joined.told
  kin : ∀ e, (tie e).joined.root = (J.joined e).root ∧ (tie e).joined.plans = (J.joined e).plans ∧ (tie e).joined.request = (J.joined e).request ∧ (tie e).joined.labels = (J.joined e).labels

abbrev redo (O : J.Other) : HallBy G := { J with tables := O.tables, tie := O.tie, same := O.same }

theorem _root_.KL.Final.Chair.TieBy.matches {s : Chair} {T₀ T g} (t₀ : s.TieBy T₀ g) (t : s.TieBy T g) (same : t.joined.root = t₀.joined.root) {x y}
    (k : t₀.joined.Matches (t₀.own x) y) : t.joined.Matches (t.own x) y := by
  cases t₀; cases t
  unfold JoinedBy.Matches at k ⊢
  rw [same]; exact k

variable {J} in
/-- The same secrets beside other tables. -/
abbrev Secrets.redo (y : J.Secrets) (O : J.Other) : (J.redo O).Secrets := ⟨y.own, y.rows, fun e => (J.tie e).matches _ (O.kin e).1 (y.tied e)⟩

variable {J} {O : J.Other} {standIn : J.Secrets} {x : (J.redo O).Secrets} (Note : Type) {n r} {K : Fin r → Star.Stock}

open _root_.KL.Final.JoinedBy in
set_option maxHeartbeats 1000000 in
theorem star_ready (y : J.Secrets) : J.star.Ready y.hands (1 / 2 ^ 180) := fun e h r drawn b made => by
  let any e : _ × (J.tie e).site.member.base.kernel.Both ((J.tie e).site.member.footing (J.tie e).tables).planned := ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0)
  let i := J.memberOf e
  obtain ⟨w, k⟩ := (ready.steady i).1.1.shown (L := J.fleet.L i) (first := J.fleet.first i) (blank := (J.seat i).hold _ _ ((J.seat i).blank (J.tables i))) (trees := 2 ^ 26)
    (budget := J.fleet.budget i) (y.held i) h r drawn (J.guard e)
  have made := Ridden.madeBy (each (J.joined (J.maker (J.rootOf e)))) _ _ h b made
  have tied := y.tied e; rw [← J.makes (J.rootOf e)] at tied
  have same : (J.joined e).secret tied = (J.joined e).secret (y.tied e) := by congr 1; rw [J.makes]
  exact Ridden.ready (w := w) (each (J.joined e)) (any e) _ _ _ _ (same ▸ JoinedBy.carried _ _ (J.same e).2 tied (y.tied _) _ made)
    (by rw [(freeFacts (J.joined e)).1]; exact k.imp_left ((J.tie e).shares _))

open _root_.KL.Final.JoinedBy in
set_option maxHeartbeats 6000000 in
theorem staged [Lifetime] (room : J.HasRoom) (quiet : standIn.Quiet) (stands : Tied standIn)
    (room' : (J.redo O).HasRoom) (k : Tied x) :
    Proofs.Blind.Staged (Mode := J.seated.Mode) (Files := J.seated.Published) (seats (J := J.redo O) x) (seatsProgram standIn) (tells (J := J.redo O) x) (HallBy.takes (J := J.redo O) x) J.copies := by
  choose places shows wide most fit using room.members
  have f i := (J.seat i).factsStamped (J.tables i) (standIn.own i) (J.marks i) (J.formed i) (room.renews i)
  have f' (y : (J.redo O).Secrets) i := (J.seat i).factsStamped (O.tables i) (y.own i) (J.marks i) (J.formed i) (room.renews i)
  obtain ⟨size, work, only, -, tails⟩ := measures room
  let any e : _ × (J.tie e).site.member.base.kernel.Both ((J.tie e).site.member.footing (J.tie e).tables).planned := ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0)
  have few e τ c : ((J.star.bond e).lists τ c).flatten.toFinset.card ≤ (J.joined e).places :=
    le_of_le_of_eq (Ridden.few_lists (each (J.joined e)) (any e) τ c) (freeFacts _).2.2.2.2.2.1
  have m : J.m ≤ 32 := ((Fintype.card_fin _).ge.trans ((Fintype.card_le_of_injective _ (Function.LeftInverse.injective J.makes)).trans (Fintype.card_fin _).le)).trans room.few.1.2
  let some := standIn.redo O
  have quiet' : some.Quiet := quiet
  obtain ⟨nodes, files⟩ := loose (x := x) room' quiet'
  have key := Fleet.staged (F := J.fleet) (fun i => let C := (J.seat i).stampedTroupe (O.tables i) (J.marks i); ⟨C.W, C.tables, C.verdict⟩)
    (plans := fun i => ((J.seat i).stampedTroupe (O.tables i) (J.marks i)).plans) (funext fun i => (J.seat i).samePlans (O.tables i) (J.tables i) _)
    (blank := standIn.held) (blank' := same% some.held) (x := same% x.held) (admits := fun i => (J.seat i).FitsTagged (O.tables i) (x.own i))
    ready (ready (J := J.redo O)) (tied stands) (tied (J := J.redo O) k) size tails
    (fun i => (f i).2.1 (quiet i)) (fun i m l => ⟨(f' x i).1 m l, (f' some i).2.1 (quiet' i) m⟩)
    work
    (fun i => ⟨(f i).2.2.2.1.1, (room.few.2.2 i).1⟩) only wide (fun i => (most i).1)
    ⟨room.few.1.1, room.few.2.1, m, room.few.1.2⟩ (nodeOf := J.memberOf) (stockOf := J.rootOf) (maker := J.maker)
    (a₀ := fun e => (J.tie e).rig (standIn.tied e)) (a := fun e => (O.tie e).rig (x.tied e)) (fun e => Chair.TieBy.kin _ _ (O.kin e) _ _) (fun e => (most _).2 e rfl)
    ⟨fun j => Ridden.stockGoodBy (each (J.joined (J.maker j))) (forest_le _) _, fun e => Ridden.bondGoodBy (each (J.joined e)) (forest_le _) (any e) (freeFacts _).2.1 (freeFacts _).2.2.1,
      fun e c => (shapes _ _ (J.same e).2 (any e) c).trans (congrArg (Star.Bond.order _ _ · c) ((J.tie e).shape _ (standIn.held _)).symm),
      fun τ j => (card_lists _ _ _ fun e => few e _ _).trans ((room.roots j).trans_eq (freeFacts _).2.2.2.2.2.2.symm), apart room, Compiler.Joint.First.form⟩
    (fun i g τ => (card_lists _ _ _ fun e => few e _ g).trans
      (le_of_eq_of_le (Finset.sum_congr (Finset.filter_congr fun e _ => and_congr_right' (Eq.congr_left (freeFacts (J.joined e)).1)) fun _ _ => rfl) (fit i g)))
    (star_ready (J := J.redo O) x) (star_ready standIn) nodes (files x) ((loose (x := standIn) room quiet).2 standIn)
  rw [seats_eq x some, HallBy.tells, ← tells_eq x some]
  exact same% key

set_option maxHeartbeats 1000000 in
theorem seats_cross [Lifetime] {asked : ℕ} (fewer : asked ≤ Lifetime.turns * 2 ^ 50) (room : J.HasRoom) (quiet : standIn.Quiet) (stands : Tied standIn)
    (room' : (J.redo O).HasRoom) (k : Tied x) :
    ZeroKnowledgeBy (I := J.seated) (seatsSimulator standIn) (seats (J := J.redo O) x) (fun b => PMF.pure (tells (J := J.redo O) x b))
      ⟨HallBy.takes (J := J.redo O) x, Lifetime.turns, asked, 2 ^ 64⟩ (J.copies * Lifetime.turns / 2 ^ 156 + Lifetime.turns / 2 ^ 157) := by
  have near := (staged room quiet stands room' k).near asked (fewer.trans (Nat.mul_le_mul_left _ (by norm_num)))
  rw [if_pos fewer] at near
  exact same% (hides_of_below near)

set_option maxHeartbeats 2000000 in
theorem court_cross [Lifetime] {asked : ℕ} (fewer : asked ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) (room : J.HasRoom) (quiet : standIn.Quiet) (stands : Tied standIn)
    (room' : (J.redo O).HasRoom) (searches : Searches K) (other : Fin n → Chair) (T₀ T : ∀ j, (other j).Tables) (u : Fin n → Stamps) (most : n ≤ 16)
    (renews : ∀ j, (other j).Formed ∧ (other j).Renews ∧ ∀ y, (other j).Quiet y) (lines y) (k : Tied x) :
    ZeroKnowledgeBy (courtSimulator Note K standIn other T₀ u) (court (J := J.redo O) x Note K lines other T y u)
      (fun b => PMF.pure (courtTells (J := J.redo O) x Note other T y u b))
      (.all (courtTakes (J := J.redo O) x Note other T y) Lifetime.turns asked (2 ^ 64))
      (J.copies * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + (n * Lifetime.square / 2 ^ 172 + Lifetime.turns / 2 ^ 167)) := by
  have near := (staged room quiet stands room' k).bench fewer Note searches other T₀ T u most renews lines y
  have := hides_of_below near
  exact same% this

open Compiler.Joint hiding Seat court in
set_option maxHeartbeats 800000 in
theorem program_moves (room : J.HasRoom) (quiet : standIn.Quiet) (stands : Tied standIn) (searches : Searches K) (told σ h h') (t : Turned σ h h') :
    let φ := movedCourt σ (Prod.map (movedOwn σ ∘ ·) (Prod.map (movedPost σ ∘ ·) _root_.id))
    ∃ m, Compiler.Joint.Follows h h' ((wholeProgram standIn Note K).layer told) (movedBatch (Report := ℕ) σ) (movedPart σ) (Prod.map m _root_.id) ∧
      ∀ ω, ((programOn standIn Note K ω).run h' = ((programOn standIn Note K ω).run h).map fun y => (y.1, φ y.2.1, m y.2.2)) ∧
        ∀ y ∈ ((programOn standIn Note K ω).run h).support, (wholeProgram standIn Note K).laid y.2.2 = fun _ => none := by
  obtain ⟨_, ⟨good⟩⟩ := raw (x := standIn) room quiet stands
  have nodes := (loose (x := standIn) room quiet).1
  let T := sites standIn standIn; let S := onSites T J.star J.memberOf
  have shaped i : Shaped (T.node i) := let ⟨_, _, ⟨g⟩⟩ := nodes i; Troupe.shaped g
  have made := t.files (T := S) shaped (fun j => (Ridden.formed (JoinedBy.each (J.joined (J.maker j)))).1 (J.joined (J.maker j)).blank)
    (fun e => (Ridden.formed (JoinedBy.each (J.joined e))).2 ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0)) ⟨standIn.held, standIn.hands.y, standIn.hands.data⟩
  obtain ⟨m, b⟩ := Halls.Proof.unnarrowed (S := J.fleet.sites standIn.held) (fun P u => ∃ m, Moves h h' P (movedBatch (Report := ℕ) σ) (movedPart σ) m ∧
      ∀ μ, (u μ).run h' = ((u μ).run h).map (Prod.map _root_.id (Prod.map _ m)) ∧ ∀ y ∈ ((u μ).run h).support, P.laid y.2.2 = fun _ => none)
    ⟨_, Turned.program (S := T) (more := J.star.files standIn.hands) (J.fleet.firsts standIn.held) t made good fun e => Troupe.laid _ (good.life e)⟩
  exact ⟨_, courtProgram_follows (P := seatsProgram standIn) _ b.1 _, fun ω =>
    ⟨t.startFrom (Z := fun w => (memberProgram _ (seatsProgram standIn) noNode w).State) searches.alone (fun μ => (b.2 μ).1) _ _ _,
      courtProgram_bare (P := seatsProgram standIn) _ (b.2 _).2⟩⟩

open Compiler.Joint hiding Seat court in
set_option maxHeartbeats 800000 in
theorem service_moves {x : J.Secrets} (room : J.HasRoom) (quiet : standIn.Quiet) (searches : Searches K) (lines)
    {z : Halls.Proof.Started J.seated G.Drawn} (bare : z = ⟨bareSeats x standIn, serviceFrom (sites x standIn) (J.star.files x.hands) x.held⟩) :
    let φ σ := movedCourt σ (Prod.map (movedOwn σ ∘ ·) (Prod.map (movedPost σ ∘ ·) _root_.id)); let o j := (noNode j).service j.elim0
    let s := Compiler.Joint.court Note K (member Note z.1 o) lines; let start := courtFrom Note K z.1 o z.2 lines
    ∀ σ h h', Turned σ h h' → ∃ m, Compiler.Joint.Follows h h' (Star.plainly s) (movedBatch (Report := ℕ) σ) (movedPart σ) m ∧
      ∀ ω, (start ω).run h' = ((start ω).run h).map fun y => (y.1, φ σ y.2.1, m y.2.2) := by
  subst bare
  have nodes := (loose (x := x) room quiet).1
  let T := sites x standIn; let S := onSites T J.star J.memberOf
  have shaped i : Shaped (T.node i) := let ⟨_, _, ⟨g⟩⟩ := nodes i; Troupe.shaped g
  intro φ o s start σ h h' t
  have made := t.files (T := S) shaped (fun j => (Ridden.formed (JoinedBy.each (J.joined (J.maker j)))).1 (J.joined (J.maker j)).blank)
    (fun e => (Ridden.formed (JoinedBy.each (J.joined e))).2 ((J.joined e).blank, fun _ _ => 0, fun _ _ => 0)) ⟨x.held, x.hands.y, x.hands.data⟩
  have a := Turned.service (S := T) (more := J.star.files x.hands) x.held t made shaped
  exact ⟨_, court_follows _ a.1 _, t.startFrom searches.alone a.2 _ _⟩
end HallBy

namespace HallsBy
variable {G : FloorBy} {r} (J : HallsBy G r)
abbrev redo (O : ∀ d, (J.hall d).Other) : HallsBy G r := { J with hall d := (J.hall d).redo (O d) }

variable {J} (Note : Type)
open Compiler.Joint hiding Seat court
open HallBy hiding Secrets HasRoom id tells takes redo

abbrev simulator (B : Shelf r) (u : J.Ids → Fin r → Bytes) (standIn : J.Secrets) : ServiceSimulator (J.face Note) (Option (List Bool × List ℕ)) (Option (List ℕ)) :=
  (chosenProgram (fun d => wholeProgram (standIn d) Note (B.at (u d))) (picking _ (firstDraw B.base G.draw) (ids standIn B.base fun j => (B.base j).blank) J.pick fun d => programOn (standIn d) Note (B.at (u d)))).simulator.extend (Star.same _).remembering

set_option maxHeartbeats 4000000 in
theorem picked_cross [Lifetime] {asked : ℕ} (fewer : asked ≤ 2 ^ 64 + Lifetime.turns * (5 * 2 ^ 47 + 4) + 2 ^ 62) (room : J.HasRoom) {B : Shelf r} {u : J.Ids → Fin r → Bytes} (base : Searches B.base) (searches : ∀ d, Searches (B.at (u d)))
    (kept : ∀ d j y ω, (B.at (u d) j).id y ω = (B.base j).id y ω) {standIn : J.Secrets} (quiet : ∀ d, (standIn d).Quiet) (held : SameHeld standIn) :
    ∀ (O : ∀ d, (J.hall d).Other) (x : (J.redo O).Secrets) lines, (J.redo O).HasRoom →
    SameHeld x → SameLines (J := J.redo O) B.base lines →
    ZeroKnowledgeBy (I := J.face Note) (simulator Note B u standIn) (HallsBy.service (J := J.redo O) x Note B u lines) (fun b => PMF.pure (tells (J := J.redo O) x Note b))
      ⟨takes (J := J.redo O) x Note, Lifetime.turns, asked, 2 ^ 64⟩ (2 * (J.most * Lifetime.turns / 2 ^ 154 + Lifetime.turns / 2 ^ 157 + Lifetime.turns / 2 ^ 167)) := by
  let P := chosenProgram (fun d => wholeProgram (standIn d) Note (B.at (u d))) (picking _ (firstDraw B.base G.draw) (ids standIn B.base fun j => (B.base j).blank) J.pick fun d => programOn (standIn d) Note (B.at (u d)))
  refine fun O x lines room' k same => hides_of_below (P := P) ?_
  have stock := base.alone
  have m d := service_moves Note (standIn := (standIn d).redo (O d)) (room'.2 d).1 (quiet d) (searches d) (lines d) (both_eq (x d) _)
  have m₀ d := program_moves Note (room.2 d).1 (quiet d) (held d).1 (searches d) (wholeTells (x d) Note)
  have b d := (HallBy.staged (O := O d) (room.2 d).1 (quiet d) (held d).1 (room'.2 d).1 (k d).1).court fewer Note (searches d) (lines d)
    (node := noNode) (y := fun j => j.elim0) (fun j => j.elim0) (Nat.zero_le _) fun j => j.elim0
  have free : (firstDraw B.base G.draw).QueryBound 0 := firstDraw_quiet stock (masters (standIn J.usual).held ▸ Kits.Sites.quiet)
  refine picked_below (s := fun d => whole (x d) Note (B.at (u d)) (lines d)) (P := fun d => wholeProgram (standIn d) Note (B.at (u d))) (a := fun d => wholeFrom (x d) Note (B.at (u d)) (lines d))
    (a' := fun d => programOn (standIn d) Note (B.at (u d))) (told := fun d => wholeTells (x d) Note) (admits := fun d m => wholeTakes (x d) Note m.1 m.2)
    (read := fun d y => HallBy.shownId (J := J.hall d) (Note := Note) y ∘ J.named)
    (files := fun _ σ => movedCourt σ (Prod.map (movedOwn σ ∘ ·) (Prod.map (movedPost σ ∘ ·) id))) free (fun _ => (if_neg ·)) (fun d h => ?_)
    (fun σ h h' t => ⟨fun ω => ?_, fun d => ?_⟩) (fun h d ω _ => ⟨fun y v => ?_, fun y v => ⟨?_, ?_⟩⟩) fun d run E => ?_
  · exact ⟨(starts_eq (x d) Note (searches d).alone _ h).1, (starts_eq (standIn d) Note (searches d).alone (lines d) h).2⟩
  · have turned {J : HallsBy G r} (x : J.Secrets) (lines) : (ids x B.base lines ω).evaluate h' = σ ∘ (ids x B.base lines ω).evaluate h := by
      simp only [ids_eq, id_turned _ stock _ _ t]; rfl
    exact ⟨turned x _, turned standIn _⟩
  · exact ⟨(m d σ h h' t).imp fun _ => .imp_right fun v ω _ => v ω, (m₀ d σ h h' t).imp fun _ => .imp_right fun v ω _ => (v ω).1⟩
  · exact shows (J := J.redo O) Note (kept d) k same d h ω y v
  · exact shown Note (kept d) held (fun _ _ _ => rfl) (Z := fun w => (memberProgram Note (seatsProgram (standIn d)) noNode w).State) v (Halls.Proof.named ready (tied (held d).1) _ _ _ _)
  · exact congrFun (((m₀ d id h h ⟨fun _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩).choose_spec.2 ω).2 y v)
  refine (b d run E).trans (add_le_add le_rfl ?_)
  rw [Nat.cast_zero, zero_mul, ENNReal.zero_div, zero_add (Lifetime.turns / 2 ^ 167 : ℝ≥0∞)]; gcongr; exact (room.2 d).2
end HallsBy
end KL.Final
