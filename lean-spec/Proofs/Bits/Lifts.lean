-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBitsLater
import Proofs.Bits.Defs
import Proofs.Late.Files

/-! Opening slot by slot carries over to the page's simulators. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Bits
open Statements Proofs.Late Proofs.Wrapper
open FlashProve.Compiler (HasUse)
open FlashProve.Compiler.Later (Good Over Fits Keeps whole draws_seats)
open FlashProve.Compiler.Bits (Above raise miss_of idle)
variable {I : Interface} {J : VerifiableInference.Interface} {A C A' B' C' D' N X : Type} {sim : VerifiableInference.ServiceSimulator J A' B'}
  {piece : J.Part → ℕ → Option X} {bit : B' → ℕ → D'} {what : I.Ask} {listed : I.Answer → List Bytes}

def wrappedSlots (W : Proofs.Masters.TurnWrapper J I) (g : Slots sim (W.ask what) piece bit) (f : I.Mode → List ClientRequest → A → A') {g' : I.Mode → List ℕ → B'}
    (cut : X → Bytes) (up : I.Mode → Option ℕ → D') (blind : ∀ file, ∀ y ∈ W.input file, ¬ HasUse [24, 26] y)
    (pieces : ∀ s k p slot, (listed (W.part s k what p))[slot]? = (piece p slot).map cut) (bits : ∀ m b slot, bit (g' m b) slot = up m b[slot]?) :
    Slots (srcSim (W.simulator sim f g')) what (fun a s => (listed a)[s]?) fun (b : List ℕ) s => b[s]? :=
  let lift (m : sim.State → sim.State) (σ : sim.State × W.State × List I.Mode) := (m σ.1, σ.2)
  { opens τ k s c := τ.2.2[k]?.bind fun m => (g.opens τ.1 k s (up m c)).map fun o x => (cut (o x).1, lift (o x).2)
    Ahead K Z H σ τ := σ.2 = τ.2 ∧ ∃ H₀, Above lift H H₀ ∧ g.Ahead K Z H₀ σ.1 τ.1
    mono := fun ⟨a, H₀, v, r⟩ x y z => ⟨a, H₀, fun e m => v e (z m), g.mono r x y .rfl⟩
    start n := (g.start n).map fun _ _ k => ⟨k.1, by rw [k.2.1], by rw [k.2.1], ∅, nofun, k.2.2⟩
    query := by rintro K Z H ⟨σ, s⟩ ⟨τ, _⟩ y ⟨⟨⟩, H₀, v, r⟩ n; exact (g.query y r n).map fun _ _ k => ⟨k.1, rfl, H₀, v, k.2⟩
    batch := by
      rintro K Z H ⟨σ, s⟩ ⟨τ, _⟩ m l a ⟨⟨⟩, H₀, v, r⟩
      refine (g.batch _ _ _ r).bind ?_
      rintro ⟨file, p, σ⟩ ⟨_, _, τ⟩ ⟨⟨⟩, ⟨⟩, r⟩
      refine Over.map (R := fun a b => a.1 = b.1 ∧ g.Ahead K Z H₀ a.2 b.2) ?_ ?_
      · dsimp only
        cases e : W.input file
        exacts [.pure ⟨rfl, r⟩, g.query _ r (miss_of (blind _ _ e))]
      rintro ⟨y, _⟩ ⟨_, _⟩ ⟨⟨⟩, r⟩
      exact ⟨rfl, rfl, rfl, H₀, v, r⟩
    seats := fun _ _ _ _ _ _ _ _ => nofun
    part := by
      rintro K Z H ⟨σ, s⟩ ⟨τ, _⟩ k b ⟨⟨⟩, H₀, v, r⟩ n
      dsimp only
      obtain _ | m := s.2[k]?
      · refine idle fun x _ => ⟨fun _ => rfl, rfl, H₀, ?_, g.mono r (Set.subset_insert ..) Set.subset_union_left .rfl⟩
        rintro e (u | ⟨_, _, ⟨⟩, _⟩); exact v e u.1
      refine .of ((g.part k (g' m b) r n).map (g := id) fun y x u a => ?_) rfl (PMF.map_id _).symm
      refine ⟨fun t => ?_, rfl, _, ?_, (u a).2⟩
      · have := congrArg (Option.map cut) ((u a).1 t)
        simp only [bits, Option.map_bind, Option.map_map, Function.comp_def, ← pieces s.1 k] at this
        simpa only [Option.bind_map, Option.bind_some, Option.map_map, Function.comp_def, id] using this
      · rintro e (⟨c, d⟩ | ⟨t, o, c, rfl⟩)
        · exact let ⟨u, v, w⟩ := v e c; ⟨u, .inl ⟨v, d⟩, w⟩
        obtain ⟨o, c', rfl⟩ := Option.map_eq_some_iff.1 c
        exact ⟨_, .inr ⟨t, o, (bits m b t).symm ▸ c', rfl⟩, rfl⟩
    few τ k s c v := by
      revert v; dsimp only; cases τ.2.2[k]?
      exacts [nofun, fun v => g.few τ.1 k s _ (by simpa using v)]
    lay := by rintro K Z H ⟨σ, s⟩ ⟨τ, _⟩ x m ⟨⟨⟩, H₀, v, r⟩ e; obtain ⟨m₀, w, ⟨⟩⟩ := v _ e; exact ⟨rfl, H₀, v, g.lay r w⟩ }

theorem slots_turnWrapped (W : Proofs.Masters.TurnWrapper J I) (h : Nonempty (Slots sim (W.ask what) piece bit)) {f : I.Mode → List ClientRequest → A → A'} {g' : I.Mode → List ℕ → B'}
    (cut : X → Bytes) (up : I.Mode → Option ℕ → D') (blind : ∀ file, ∀ y ∈ W.input file, ¬ HasUse [24, 26] y)
    (pieces : ∀ s k p slot, (listed (W.part s k what p))[slot]? = (piece p slot).map cut) (bits : ∀ m b slot, bit (g' m b) slot = up m b[slot]?) :
    PageSlots (W.simulator sim f g') what listed := by
  exact ⟨wrappedSlots W h.some f cut up blind pieces bits⟩

theorem OpensBits.turnWrapped {join : J.Mode → N → List C' → A'} (W : Proofs.Masters.TurnWrapper J I) (h : OpensBits sim join (W.ask what) piece bit)
    {f : I.Mode → List ClientRequest → A → A'} {g' : I.Mode → List ℕ → B'} {tell : I.Mode → List C → A} (now : I.Mode → N) (one : I.Mode → C → C')
    (cut : X → Bytes) (up : I.Mode → Option ℕ → D') (blind : ∀ file, ∀ y ∈ W.input file, ¬ HasUse [6, 23] y ∧ ¬ HasUse [24, 26] y)
    (same : ∀ m requests c, requests.length = c.length → f m requests (tell m c) = join (W.mode m) (now m) (c.map (one m)))
    (pieces : ∀ s k p slot, (listed (W.part s k what p))[slot]? = (piece p slot).map cut) (bits : ∀ m b slot, bit (g' m b) slot = up m b[slot]?) :
    PageOpensBits (W.simulator sim f g') tell what listed := by
  obtain ⟨O, g, k₀, fits⟩ := h
  let ask file σ := (W.input file).elim (PMF.pure (fun _ => false, σ)) (sim.query σ)
  refine ⟨⟨O.Mark, fun σ m _ => (O.draft σ.1 (W.mode m) (now m)).bind fun z => (ask z.1 z.2.2).map fun d => let y := W.batch σ.2.1 m z.1 d.1
      (y.1, fun i u => (z.2.1 i (u.1, one m u.2)).map (Prod.map y.2.1 id), d.2, y.2.2, σ.2.2 ++ [m]), fun σ m => (O.lay σ.1 m, σ.2)⟩,
    ⟨g.inputs, fun l σ τ => σ.2 = τ.2 ∧ g.Ahead l σ.1 τ.1, fun _ => ⟨rfl, g.start _⟩, fun _ _ _ r => g.sealed _ _ _ r.2, ?_, ?_, ?_,
      fun _ _ _ _ _ r u => ⟨r.1, g.lay _ _ _ _ _ r.2 u⟩, fun τ m n z u i x => ?_⟩, wrappedSlots W k₀ f cut up (fun _ _ e => (blind _ _ e).2) pieces bits, ?_⟩
  · exact fun l σ τ y r n => (g.query _ _ _ y r.2 n).map fun _ _ k => ⟨k.1, r.1, k.2⟩
  · rintro l ⟨σ, s⟩ ⟨τ, _⟩ k x t ⟨⟨⟩, r⟩
    dsimp only
    cases s.2[k]?
    exacts [.pure ⟨rfl, rfl, r⟩, (g.part _ _ _ k _ _ r).map fun _ _ k => ⟨congrArg (Option.map _) k.1, rfl, k.2⟩]
  · rintro l ⟨σ, s⟩ ⟨τ, _⟩ m _ x ⟨⟨⟩, r⟩
    refine .of (Over.bind (k := fun a => (ask a.1 a.2.2).map fun d => let y := W.batch s.1 m a.1 d.1; (y.1, fun i => y.2.1 (a.2.1 i), d.2, y.2.2, s.2 ++ [m]))
      (k' := fun b => (ask b.1.1 b.1.2.2).map fun d => let y := W.batch s.1 m b.1.1 d.1
        ((y.1, fun i u => (b.1.2.1 i (u.1, one m u.2)).map (Prod.map y.2.1 id), d.2, y.2.2, s.2 ++ [m]), b.2.map (Prod.map y.2.1 id)))
      (g.batch l σ τ (W.mode m) (now m) (x.map fun u => (u.1, one m u.2)) r) ?_) ?_ ?_
    · rintro ⟨file, p, σ⟩ ⟨⟨_, _, τ⟩, d⟩ ⟨⟨⟩, u, r⟩
      refine Over.map (R := fun a b => a.1 = b.1 ∧ g.Ahead (l ++ d.map (·.2)) a.2 b.2) ?_ ?_
      · dsimp only [ask]
        cases e : W.input file
        exacts [.pure ⟨rfl, r⟩, g.query _ _ _ _ r fun m a b => (blind _ _ e).1 (g.sealed _ _ _ r m a _ b)]
      rintro ⟨y, _⟩ ⟨_, _⟩ ⟨⟨⟩, r⟩
      refine ⟨rfl, ?_, rfl, by simpa [Function.comp_def] using r⟩
      simpa [Function.comp_def] using congrArg (List.map (W.batch s.1 m file y).2.1) u
    · dsimp only
      rw [same _ _ _ (by simp)]
      simp only [List.map_map, Function.comp_def, src_page]; rfl
    · simp only [whole, PMF.bind_bind, PMF.bind_map, Function.comp_def, draws_seats, PMF.map_comp, List.zipIdx_map, List.map_map]
      exact congrArg _ (funext fun z => PMF.bind_comm ..)
  · obtain ⟨y, v, u⟩ := (PMF.mem_support_bind_iff ..).1 u
    obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    exact .map (g.rare _ _ _ y v _ _)
  · rintro l ⟨σ, s⟩ ⟨τ, _⟩ ⟨⟨⟩, r⟩ t slot c
    refine Keeps.bind _ fun m => ?_
    have := fits l σ τ r t slot (up m c)
    revert this; dsimp only; generalize k₀.opens σ t slot _ = a; generalize k₀.opens τ t slot _ = b
    rintro (e | _)
    exacts [.some fun x => ⟨congrArg cut (e x).1, fun _ _ _ r => ⟨r.1, (e x).2 _ _ _ r.2⟩⟩, .none]

theorem slots_wrapped (W : Wrapper J I) (h : Nonempty (Slots sim (W.ask what) piece bit)) {f : I.Mode → List ClientRequest → A → A'} {g' : I.Mode → List ℕ → B'}
    (cut : X → Bytes) (up : I.Mode → Option ℕ → D') (blind : ∀ file, ∀ y ∈ W.input file, ¬ HasUse [24, 26] y)
    (pieces : ∀ s p slot, (listed (W.part s what p))[slot]? = (piece p slot).map cut) (bits : ∀ m b slot, bit (g' m b) slot = up m b[slot]?) :
    PageSlots (W.simulator sim f g') what listed :=
  slots_turnWrapped ⟨W.State, W.mode, W.ask, W.start, W.input, W.batch, fun s _ => W.part s⟩ h cut up blind (fun s _ => pieces s) bits

theorem OpensBits.wrapped {join : J.Mode → N → List C' → A'} (W : Wrapper J I) (h : OpensBits sim join (W.ask what) piece bit)
    {f : I.Mode → List ClientRequest → A → A'} {g' : I.Mode → List ℕ → B'} {tell : I.Mode → List C → A} (now : I.Mode → N) (one : I.Mode → C → C')
    (cut : X → Bytes) (up : I.Mode → Option ℕ → D') (blind : ∀ file, ∀ y ∈ W.input file, ¬ HasUse [6, 23] y ∧ ¬ HasUse [24, 26] y)
    (same : ∀ m requests c, requests.length = c.length → f m requests (tell m c) = join (W.mode m) (now m) (c.map (one m)))
    (pieces : ∀ s p slot, (listed (W.part s what p))[slot]? = (piece p slot).map cut) (bits : ∀ m b slot, bit (g' m b) slot = up m b[slot]?) :
    PageOpensBits (W.simulator sim f g') tell what listed :=
  h.turnWrapped ⟨W.State, W.mode, W.ask, W.start, W.input, W.batch, fun s _ => W.part s⟩ now one cut up blind same (fun s _ => pieces s) bits

theorem tagged_blind (x) : ¬ HasUse [24, 26] (FlashProve.Compiler.bitsOf (tagged 9 x)) := by
  exact fun u => FlashProve.Compiler.Later.uses u (l' := [9]) ⟨9, .head _, _, rfl⟩

theorem turn_blind (file) : ∀ y ∈ Proofs.Prover.turnInput file, ¬ HasUse [6, 23] y ∧ ¬ HasUse [24, 26] y := by
  obtain _ | _ | _ := file <;> rintro _ ⟨⟩; exact ⟨Late.tagged_blind _, tagged_blind _⟩

theorem blank_opens (published : I.Published) (file : I.BatchString) (package : I.Package) (tell : I.Mode → List C → A) (what listed) :
    ∃ S : ServiceSimulator I A (List ℕ), PageOpensBits S tell what listed := by
  refine ⟨⟨Unit, fun _ => PMF.pure (default, published, ()), fun _ _ => PMF.pure default, fun _ _ _ _ => PMF.pure (file, fun _ => package, ()), fun _ _ _ _ => PMF.pure (none, ())⟩,
    ⟨Unit, fun _ _ _ => PMF.pure (file, fun _ _ => PMF.pure (package, ()), ()), fun σ _ => σ⟩,
    ⟨fun _ => [], fun _ _ _ => True, fun _ => trivial, nofun, fun _ _ _ _ _ _ => .pure ⟨rfl, trivial⟩, fun _ _ _ _ _ _ _ => .pure ⟨rfl, trivial⟩,
      fun _ _ _ _ _ x _ => .of (.pure (by exact ⟨rfl, by simp, trivial⟩)) rfl ((PMF.pure_bind ..).trans (FlashProve.Compiler.Later.idle ..)),
      fun _ _ _ _ _ _ _ => trivial, fun _ _ _ z u _ _ => by cases (PMF.mem_support_pure_iff ..).1 u; exact .pure rfl⟩,
    ⟨fun _ _ _ _ => none, fun _ _ _ _ _ => True, fun _ _ _ _ => trivial, fun _ => .pure ⟨rfl, rfl, trivial⟩, fun _ _ _ => .pure ⟨rfl, trivial⟩,
      fun _ _ _ _ => .pure ⟨rfl, rfl, trivial⟩, fun _ _ _ _ _ _ _ _ => nofun, fun _ _ _ _ => idle fun _ _ => ⟨fun _ => rfl, trivial⟩, nofun, fun _ _ => trivial⟩,
    fun _ _ _ _ _ _ _ => .none⟩

section
open VerifiableInference (Recast)
variable {join : J.Mode → N → List C' → A'} {ask : J.Ask}

theorem OpensBits.after {Y : Type} {first : VerifiableInference.RandomizedOracleAlgorithm Y} {S : Y → VerifiableInference.Table → VerifiableInference.ServiceSimulator J A' B'}
    (h : ∀ y T, OpensBits (S y T) join ask piece bit) : OpensBits (J := J.also Y) (VerifiableInference.ServiceSimulator.after first S) join ask piece bit := by
  choose O g k f using h
  exact ⟨_, Good.after g, .after k, .after f⟩

theorem OpensBits.recast [Inhabited J.Package] {join : J.Mode → Unit → List C' → A'} (h : OpensBits sim join ask piece bit) {M P F : Type} (R : Recast J M P F) (blind : KL.Final.Keyed.Proof.Blind R)
    (part : ∀ f p, piece (R.part f p) = piece p) {join' : M → Unit → List C' → A'} (same : ∀ k m, join (R.mode k m) = join' m) :
    OpensBits (J := J.as M P F) (R.simulator sim) join' ask piece bit :=
  let ⟨_, g, k, f⟩ := h
  ⟨_, g.recast (R := R) (join' := join') blind same,
    k.recast ⟨fun k m f => ⟨KL.Final.Bits.Proof.fewer (blind k m f), by simpa only [implies_true] using FlashProve.Compiler.Bits.always_any _⟩, part⟩, f.recast⟩

theorem opening_cut {R : Type} (setup) (p : Prover.SrcFiles × List Bytes × List R) (slot : ℕ) :
    (Prover.pageEvidence setup p).2[slot]? = (FlashProve.Compiler.openingAt p slot).map (·.1) := by
  simp [Prover.pageEvidence, FlashProve.Compiler.openingAt, Function.comp_def]
end

end Proofs.Bits
