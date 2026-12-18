-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BitsCourt.lean: programs beside roots and judges can open slot by slot. -/
import KL.BitsCores
import KL.JointChosen
import KL.RootShownLaid
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Bits
open VerifiableInference Prob Later OwnSlot Function Star Joint
local notation "RA" => RandomizedOracleAlgorithm
namespace Laid
variable {I : Interface} {A B X C Y : Type} {ask : I.Ask} {piece : I.Part → ℕ → Option X} {seat : I.Package → Option ℕ} {ok : A → Prop} {served : A → List ℕ} {bit : B → ℕ → C} {most : ℕ}
  {P : Program I A B} (g : Laid P ask piece seat ok served bit most)
def showing (f : I.Published → Y) : Laid (Joint.showing f P) ask piece seat ok served bit most := g.begun _
theorem showing_starts (f : I.Published → Y) (k : g.Starts) : (g.showing f).Starts := always_bind (fun _ k => by exact k) k
def also (more : P.State → RA Y) : Laid (P.also more) ask piece seat ok served bit most := g.begun _
theorem also_starts (more : P.State → RA Y) (k : g.Starts) : (g.also more).Starts := always_bind (fun _ k => always_then _ fun _ => by exact k) k
/-- Under answers that the start lays. -/
def under (start) : Laid (P.under (X := Y) start) ask piece seat ok served bit most :=
  let up (m : P.State → P.State) (σ : (P.under start).State) : (P.under start).State := (σ.1, m σ.2)
  { opens τ k s c := raise up (g.opens τ.2 k s c)
    Ahead K Z H σ τ := σ.1 = τ.1 ∧ ∃ H₀, Above up H H₀ ∧ g.Ahead K Z H₀ σ.2 τ.2
    mono := fun ⟨a, H₀, v, r⟩ x y z => ⟨a, H₀, fun e m => v e (z m), g.mono r x y .rfl⟩
    laid := fun y ⟨a, _, _, r⟩ n => congrArg₂ Option.or (congrArg (List.lookup y) a) (g.laid y r n)
    batch := by
      rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ m l a T ⟨⟨⟩, H₀, v, r⟩
      simp only [Program.under, lazily, answeredBy_map']
      exact (g.batch m l a T r).map fun _ _ k => ⟨k.1, k.2.1, k.2.2.1, rfl, H₀, v, k.2.2.2⟩
    seats τ m l a fine := always_bind (fun _ k => by exact k) (g.seats _ _ _ _ fine)
    part := by
      rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ k b T ⟨⟨⟩, H₀, v, r⟩ n
      simp only [Program.under, lazily, answeredBy_map']
      refine .of ((g.part k b T r n).map (g := id) fun _ x k => ⟨k.1, fun a => ?_⟩) rfl (PMF.map_id _).symm
      exact ⟨fun s => ((k.2 a).1 s).trans (raise_fst ..).symm, rfl, _, v.more fun _ => .inl rfl, (k.2 a).2⟩
    few τ k s c v := g.few τ.2 k s c (by simpa using v)
    lay := by rintro K Z H ⟨s, σ⟩ ⟨_, τ⟩ x m ⟨⟨⟩, H₀, v, r⟩ e; obtain ⟨m₀, w, ⟨⟩⟩ := v _ e; exact ⟨rfl, H₀, v, g.lay r w⟩ }
end Laid
variable {Report : Type} {most : ℕ}
/-- Laid, for turns with links. -/
abbrev InTurns {Mode Files : Type} (P : Program (ownFace Mode Files Report) (Option (List Bool × List ℕ)) (Option (List Report))) (most : ℕ) := Laid P () openingAt seatInTurn InOrder servedSlots bitsInTurn most
section
variable {X : Type} {Mode Files : X → Type} {P : ∀ x, Program (ownFace (Mode x) (Files x) Report) _ _} (g : ∀ x, InTurns (P x) most)
/-- One of many, chosen at the start. -/
def chosen (start) : InTurns (chosenProgram P start) most :=
  let up c (m : (P c).State → (P c).State) (σ : Joint.Seat fun x => (P x).State) : Joint.Seat fun x => (P x).State := if h : σ.1 = c then ⟨c, σ.2.1, m (h ▸ σ.2.2)⟩ else σ
  { opens τ k s b := (Kits.placed τ.2.1 k).bind fun j => raise (up τ.1) ((g _).opens τ.2.2 j s b)
    Ahead K Z H σ τ := ∃ c log σ' τ' H₀, σ = ⟨c, log, σ'⟩ ∧ τ = ⟨c, log, τ'⟩ ∧ Above (up c) H H₀ ∧ (g c).Ahead (Laid.Turns log true K) Z H₀ σ' τ'
    mono := fun ⟨c, log, σ, τ, H₀, a, b, u, r⟩ x y z => ⟨c, log, σ, τ, H₀, a, b, fun e m => u e (z m), (g c).mono r (Laid.Turns.mono x) y .rfl⟩
    laid := by rintro K Z H _ _ y ⟨c, log, σ, τ, H₀, rfl, rfl, u, r⟩ n; exact (g c).laid y r n
    batch := by
      rintro K Z H _ _ m l a T ⟨c, log, σ, τ, H₀, rfl, rfl, u, r⟩
      simp only [chosenProgram, Joint.Seat.turn]
      obtain _ | m' := gate c m
      · exact .pure ⟨rfl, rfl, rfl, c, _, _, _, H₀, rfl, rfl, u, (g c).mono r Laid.Turns.more .rfl .rfl⟩
      simp only [Option.elim_some, lazily, answeredBy_map']
      exact ((g c).batch m' l a T r).map fun _ _ k => ⟨k.1, k.2.1, k.2.2.1, c, _, _, _, H₀, rfl, rfl, u, (g c).mono k.2.2.2 Laid.Turns.more .rfl .rfl⟩
    seats τ m l a fine := by
      simp only [chosenProgram, Joint.Seat.turn]
      obtain _ | m' := gate τ.1 m
      exacts [fun _ => nofun, always_bind (fun _ k => by exact k) ((g _).seats _ _ _ _ fine)]
    part := by
      rintro K Z H _ _ k b T ⟨c, log, σ, τ, H₀, rfl, rfl, v, r⟩ n
      simp only [chosenProgram, Joint.Seat.ask, Kits.placed]
      split; swap
      · exact idle fun x => ⟨rfl, fun _ => ⟨fun _ => rfl, c, _, _, _, H₀, rfl, rfl, by rintro x (m | ⟨_, _, ⟨⟩, _⟩); exact v x m.1, (g c).mono r (Laid.Turns.mono (Set.subset_insert ..)) Set.subset_union_left .rfl⟩⟩
      simp only [Option.elim_some, lazily, answeredBy_map', Option.bind_some]
      refine .of (((g c).part _ b T r (Laid.Turns.new ‹_› n).1).map (g := id) fun _ x k => ⟨k.1, fun a => ?_⟩) rfl (PMF.map_id _).symm
      exact ⟨fun s => ((k.2 a).1 s).trans (raise_fst ..).symm, c, _, _, _, _, rfl, rfl, v.more fun _ => .inl rfl, (g c).mono (k.2 a).2 (Laid.Turns.new ‹_› n).2 .rfl .rfl⟩
    few τ k s b v := by obtain ⟨f, v⟩ := Option.isSome_iff_exists.1 v; obtain ⟨i, -, v⟩ := Option.bind_eq_some_iff.1 v; exact (g _).few _ _ s b (by simpa using Option.isSome_of_mem v)
    lay := by rintro K Z H _ _ x m ⟨c, log, σ, τ, H₀, rfl, rfl, u, r⟩ e; obtain ⟨m₀, v, ⟨⟩⟩ := u _ e; exact ⟨c, log, _, _, H₀, rfl, dif_pos rfl, u, (g c).lay r v⟩ }
theorem picked_starts {Ω D : Type} {draw : RA Ω} {ids} {pick : D → X} {a : ∀ x, Ω → RA (Commitment × Files x × (P x).State)} (k : ∀ x ω, (a x ω).Always fun y => (g x).Ahead ∅ ∅ ∅ y.2.2 y.2.2) : (chosen g (picking _ draw ids pick a)).Starts :=
  always_then _ fun ω => always_then _ fun d => always_bind (fun y k => by exact ⟨_, _, _, _, ∅, rfl, rfl, nofun, (g _).mono k (Set.empty_subset _) .rfl .rfl⟩) (k _ ω)
end
section
variable {Mode Files : Type} (Note : Type) {P : Program (ownFace Mode Files Report) _ _} (g : InTurns P most) {n k : ℕ} (K : Fin k → Stock) {nodes : Fin n → Node Report} (small : ∀ j m, ((nodes j).protocol m).slots ≤ most)
def member : ∀ w, InTurns (memberProgram Note P nodes w) most
  | .first => g.showing _ | .board => (board Note _ _ _).showing _ | .other j => (node _ (small j)).showing _
/-- One program, the board and judges. -/
def court : InTurns (courtProgram Note K P nodes) most := (Laid.all (I := anyFace Files Report) fun i => member Note g small (who i)).also _
theorem court_starts (starts : g.Starts) : (court Note g K small).Starts :=
  have each : ∀ w, (member Note g small w).Starts := fun | .first => g.showing_starts _ starts | .board => rfl | .other j => Laid.showing_starts _ _ (node_starts _ (small j))
  Laid.also_starts _ _ (Laid.all_starts fun i => each (who i))
theorem courtFrom_starts {nodes : Fin 0 → Node Report} (small : ∀ j m, ((nodes j).protocol m).slots ≤ most) {Ω : Type} {u : Ω → type_of% P.start} (starts : ∀ ω, (u ω).Always fun y => g.Ahead ∅ ∅ ∅ y.2.2 y.2.2) (ω) :
    (courtProgramFrom Note K P nodes u ω).Always fun y => (court Note g K small).Ahead ∅ ∅ ∅ y.2.2 y.2.2 :=
  always_bind (fun a v => always_then _ fun _ => by exact Laid.all_fresh (I := anyFace Files Report) (fun i => member Note g small (who i)) rfl (Fin.cases v (Fin.cases rfl finZeroElim))) (starts _)
end
/-- Services with masters of their own, beside roots. -/
def star {S : Star Report} (z : S.Secrets) (small : ∀ i m, ((S.node i).protocol m).slots ≤ most) : InTurns (Star.program z) most := (Laid.all (I := Ride.Linked Unit Report) fun i => node _ (small i)).also _
theorem star_starts {S : Star Report} (z : S.Secrets) (small : ∀ i m, ((S.node i).protocol m).slots ≤ most) : (star z small).Starts := Laid.also_starts _ _ (Laid.all_starts (I := Ride.Linked Unit Report) fun i => node_starts _ (small i))
variable {Tail X : Type} [Fintype Tail] [Nonempty Tail] (S : Kits.Sites Report Tail) (small : ∀ e m, ((S.life e).Q m).slots ≤ most)
theorem copies_fresh {start} (y) : (copies S small (X := X) start).Ahead ∅ ∅ ∅ (Kits.feigned S.blank y).1 (Kits.feigned S.blank y).1 :=
  Laid.all_fresh (I := Ride.Linked Unit Report) (fun e => life (S.life e) (S.life e).any (small e)) rfl fun e => life_fresh _ _ (small e) ..
theorem jointFrom_starts (first) (more : _ → RA X) (μ) : (programFrom S first more μ).Always fun y => (joint S small first more).Ahead ∅ ∅ ∅ y.2.2 y.2.2 :=
  always_then _ fun y => always_then _ fun _ => by exact Laid.before_fresh _ (jointLogs S) _ rfl (copies_fresh S small y)
variable {n : ℕ} (more : Fin (n + 1) → (Fin S.m → Seen) → RA (X × Entries))
/-- Under given roots, with bonds from what the copies show. -/
def laying : InTurns (Joint.laying S more) most := ((copies S small S.toKits.program.start).under _).before (jointLogs S) fun s m no e => by rw [turnsNone S s m no e]; rfl
theorem laying_starts : (laying S small more).Starts := Laid.before_starts ((copies S small S.toKits.program.start).under _) (jointLogs S) _ (fun _ => rfl) (by exact fun c => always_then _ fun w => always_then _ fun _ => always_then _ fun _ => by exact ⟨rfl, ∅, nofun, copies_fresh S small w.2⟩)
end FlashProve.Compiler.Bits
