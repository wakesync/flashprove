-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.BitsLaterFits
import Proofs.Core.HidesAt

/-! Programs that make a client's file late, in one way at all hash functions. -/

set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Core.At
open VerifiableInference FlashProve FlashProve.Compiler Ride Prob Function
open FlashProve.Compiler.Star (Program Node Points)
open FlashProve.Compiler.Bits (raise Laid)
open Later OwnSlot
local notation "RA" => RandomizedOracleAlgorithm
variable {I : Interface} {X A B D M P F Y C : Type}

/-- A batch's file, and each package from two salts, with the values to set. -/
structure Drafts (G : Program I A B) (D : Type) where
  Mark : Type
  draft : G.State → I.Mode → RA (I.BatchFile × (ℕ → ClientRequest × D → Bytes × Bytes → I.Package × Mark) × G.State)
  lay : G.State → Mark → G.State
def Drafts.at {G : Program I A B} (d : Drafts G D) (h : Hash) : Opening (G.at h) Unit D :=
  ⟨d.Mark, fun σ m _ => ((d.draft σ m).run h).map fun z => (z.1, fun i u => salts.map (z.2.1 i u), z.2.2), d.lay⟩

variable (ask : I.Ask) (piece : I.Part → ℕ → Option Y) (bit : B → ℕ → C) (most : ℕ)
/-- The program opens slots and makes packages late. -/
structure Shower (G : Program I A B) (join : I.Mode → List D → A) extends Opener ask piece bit most G, Drafts G D where
  good : ∀ h, ∃ g : Good (toDrafts.at h) fun m _ => join m, Fits g.Ahead opens
variable {ask piece bit most} {join : I.Mode → List D → A}

theorem good_same {N St Mark start query batch part start' query' batch' part' draft draft' lay} {join : I.Mode → N → List D → A} (g : Good (I := I) (B := B) (S := ⟨St, start, query, batch, part⟩) ⟨Mark, draft, lay⟩ join)
    (a : query' = query) (b : batch' = batch) (c : part' = part) (d : draft' = draft) : ∃ g' : Good (S := ⟨St, start', query', batch', part'⟩) ⟨Mark, draft', lay⟩ join, g'.Ahead = g.Ahead := by
  subst a b c d; exact ⟨{ g with }, rfl⟩

/-- From a table of drawn answers to a hash function. -/
def Shower.ofTable {G : Program I A B} (o : Opener ask piece bit most G) (d : Drafts G D) {draft} (g : Good (S := G.simulator) ⟨d.Mark, draft, fun σ m => (d.lay σ.1 m, σ.2)⟩ fun m (_ : Unit) => join m) (apart : Apart g)
    (same : ∀ σ T m, draft (σ, T) m () = (lazily (d.draft σ m) T).map fun z => (z.1.1, fun i u => salts.map (z.1.2.1 i u), z.1.2.2, z.2)) (fits : Fits g.Ahead (tabled o.opens)) : Shower ask piece bit most G join :=
  { o, d with
    good h := by
      let T : Table := (some <| h ·)
      have e σ m : (d.at h).draft σ m () = (draft (σ, T) m ()).map fun z => (z.1, z.2.1, z.2.2.1) := by rw [same, lazily_full, PMF.map_comp]; exact Eq.symm (PMF.map_comp ..)
      refine ⟨{
        inputs := g.inputs
        Ahead l σ τ := g.Ahead l (σ, T) (τ, T)
        start σ := g.start _
        sealed l σ τ := g.sealed _ _ _
        query l σ τ y r n := .pure ⟨congrArg (Option.getD · _) ((apart _ _ _ r).2.2 y n), r⟩
        part l σ τ k a t r := .of ((g.part _ _ _ k a t r).map (f := fun z => (z.1, z.2.1)) (g := fun z => (z.1, z.2.1)) fun _ _ k => ⟨k.1, (apart _ _ _ k.2).2.1 _⟩)
          ((run_full ..).trans (Eq.symm (PMF.map_comp ..))) ((run_full ..).trans (Eq.symm (PMF.map_comp ..)))
        batch l σ τ m n x r := .of ((g.batch _ _ _ m n x r).map (f := fun z => (z.1, z.2.1, z.2.2.1)) (g := fun z => ((z.1.1, z.1.2.1, z.1.2.2.1), z.2)) fun _ _ k => by exact ⟨k.1, k.2.1, (apart _ _ _ k.2.2).2.1 _⟩)
          ((run_full ..).trans (Eq.symm (PMF.map_comp ..))) (by simp only [whole, e, PMF.map_bind, PMF.map_comp]; exact PMF.bind_map ..)
        lay l m l' σ τ := g.lay _ _ _ _ _
        rare τ m n z u i x := by rw [e] at u; obtain ⟨y, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact g.rare _ _ _ y v _ _ }, fun l u v r k s c => ?_⟩
      have := fits l _ _ r k s c
      simp only [tabled] at this
      revert this; generalize o.opens u k s c = a; generalize o.opens v k s c = b
      cases a <;> cases b <;> rintro (e | _)
      exacts [.none, .some fun x => ⟨(e x).1, fun l u v r => (e x).2 _ _ _ r⟩] }

theorem no_salt {α : Type} (x : α) : PMF.pure x = salts.map fun _ => x := (PMF.map_const ..).symm

section
variable {Report : Type} (N : Node Report)
def nodeDrafts : Drafts N.program Bool :=
  ⟨Points, fun σ move => if N.budget.Allows σ.2.1 move then move.elim
      ((N.core.link σ.2.2.1 (σ.2.1.count .link + 1)).bind fun z => .done (some (.inr z.1), fun _ _ _ => (none, []), σ.1, σ.2.1 ++ [.link], z.2, σ.2.2.2))
      fun m => (N.core.draft σ.2.2.1 m).bind fun z =>
        .done (some (.inl (shownOf z)), fun i u s => (seatAt N.core.toDrafter m (N.protocol m).slots (salted z s) i u).map some id, σ.1, σ.2.1 ++ [.batch], σ.2.2.1, σ.2.2.2 ++ [(z, none)])
    else .done (none, fun _ _ _ => (none, []), σ.1, σ.2.1 ++ [.refused], σ.2.2), fun σ p => (programAll σ.1 p, σ.2)⟩

def Shower.node (small : ∀ m, (N.protocol m).slots ≤ most) (h : ∀ r m, (Seated (N.honest.seededTape m) fun t => N.honest.strategy m N.honest.blank r t []) ∧
    ∀ k f, Seated (N.honest.seededTape m) fun t => (N.honest.afterLink N.later k f).strategy m N.honest.blank r t []) :
    Shower () openingAt bitsInTurn most N.program fun move c => move.map fun _ => (c, List.range c.length) :=
  .ofTable (.ofLaid _ (Bits.node_starts _ small)) (nodeDrafts N) (program_good N h) (fun _ _ _ r => ⟨r.1, fun _ => ⟨rfl, r.2⟩, fun _ n => r.2.1.at' n⟩) (fun σ T m => by
    simp only [program, linked, nodeDrafts, lazily]
    split; swap; · simp only [no_salt (none, [])]; exact (PMF.pure_map ..).trans (Eq.symm (PMF.pure_map ..))
    cases m <;> simp only [Option.elim, answeredBy_map', PMF.map_comp, no_salt (none, []), seat] <;> rfl) (Fits.program N (small := small))
end

section
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] (S : Kits.Sites Report Tail)
def lifeDraft (A : Kits.Life Report Tail) (y : A.Begun) (σ : (A.program y).State) (move : Option A.node.T.Mode) (told : Option Unit) :
    RA (A.node.face.BatchFile × (ℕ → ClientRequest × Bool → Bytes × Bytes → A.node.face.Package × Points) × (A.program y).State) :=
  let o := σ.2.2; let no := .done (none, fun _ _ _ => (none, []), (σ.1, σ.2.1, o.1 ++ [.refused], o.2)); match move, told with
    | some m, some _ => if A.node.budget.Allows o.1 move then (A.draft σ.1 o.2.1.2 m).bind fun z =>
        .done (some (.inl (shownOf z)), fun i u s => (seatAt A.node.core.toDrafter m (A.Q m).slots (salted z s) i u).map some id, (σ.1, σ.2.1, o.1 ++ [.batch], o.2.1, o.2.2 ++ [(z, none)])) else no
    | _, _ => no
omit [Fintype Tail] [Nonempty Tail] in
theorem life_same (A : Kits.Life Report Tail) (y σ T move told) : (Later.life A y).draft (σ, T) move told = (lazily (lifeDraft A y σ move told) T).map fun z => (z.1.1, fun i u => salts.map (z.1.2.1 i u), z.1.2.2, z.2) := by
  obtain _ | m := move <;> obtain _ | n := told <;> simp only [Later.life, lifeDraft, lazily]
  on_goal 4 => split
  on_goal 4 => simp only [answeredBy_map', PMF.map_comp, seat]; rfl
  all_goals simp only [no_salt (none, [])]; exact Eq.symm (PMF.pure_map ..)
def sitesDrafts : Drafts S.program Bool :=
  ⟨ℕ × Points, fun σ m => (S.turns.pass σ.1 m).elim (fun u => (lifeDraft (S.life u.1) (S.life u.1).any (σ.2.1 u.1) u.2 (m.2.map fun _ => ())).bind fun z =>
      .done (z.1, fun i v s => (z.2.1 i v s).map id (u.1, ·), (S.turns.next σ.1 m, update σ.2.1 u.1 z.2.2, σ.2.2 ++ [u.1]))) fun no => .done (no.1, fun _ _ _ => (no.2, 0, []), (S.turns.next σ.1 m, σ.2)),
    fun σ m => (σ.1, fun e => ((σ.2.1 e).1, programAll (σ.2.1 e).2.1 (only e m), (σ.2.1 e).2.2), σ.2.2)⟩

def Shower.sites (small : ∀ e m, ((S.life e).Q m).slots ≤ most) (h : ∀ e r m, let A := S.life e; Seated (A.honest.seededTape m) fun t => A.honest.strategy m A.bare.blank r t []) :
    Shower () openingAt bitsInTurn most S.program fun move c => move.2.map fun _ => (c, List.range c.length) :=
  .ofTable (.ofLaid _ (Bits.sites_start _ small)) (sitesDrafts S) (sites_good S h)
    (by
      rintro l ⟨⟨w, σ, who⟩, T⟩ ⟨⟨_, τ, _⟩, _⟩ ⟨⟨⟨⟩, ⟨⟩, ⟨⟩⟩, u, r⟩
      exact ⟨rfl, fun _ => ⟨⟨rfl, rfl, rfl⟩, u, r⟩, fun y n => congrArg (List.findSome? · _) (funext fun e => (r e).1.at' (List.forall_mem_map.2 fun m a b => n m a (only_in b)))⟩)
    (fun σ T m => by
      simp only [Later.sites, sitesDrafts, lazily]
      obtain u | no := S.turns.pass σ.1 m
      · simp only [Sum.elim_inl, life_same, lazily, answeredBy_map', PMF.map_comp, comp_def]
        exact (PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun x => congrArg (fun f => (x.1.1, f, _)) (funext₂ fun _ _ => PMF.map_comp ..)))
      · simp only [Sum.elim_inr, no_salt (no.2, (0 : ℕ), ([] : Points))]; exact Eq.symm (PMF.pure_map ..)) (Fits.sites S)
end

theorem Shower.after {first : RA X} {G : X → Program I A B} (g : ∀ x, Shower ask piece bit most (G x) join) : Nonempty (Shower (I := I.also X) ask piece bit most (behind first G) join) := by
  choose u e using fun x => (g x).sealed
  choose v fits using fun x => (g x).good
  let all h : Shut (I := I.also X) ask piece bit most (afterAt first G h) := Bits.Sealed.among (S := fun x => (G x).at h) (fun x => u x h) fun n =>
    .both fun z => ((u _ _).start n).map fun _ _ k => ⟨k.1, by rw [k.2.1], z, _, _, rfl, rfl, k.2.2⟩
  refine ⟨⟨fun τ k s c => raise (fun m (u : Σ c, (G c).State) => if h : u.1 = τ.1 then ⟨τ.1, m (h ▸ u.2)⟩ else u) ((g _).opens τ.2 k s c), fun h => (moved (after_at h) (all h)).imp fun _ k => (eq_of_heq k).trans ?_⟩,
    ⟨Σ c, (g c).Mark, fun σ m => ((g _).draft σ.2 m).bind fun z => .done (z.1, fun i u s => (z.2.1 i u s).map id (⟨σ.1, ·⟩), ⟨σ.1, z.2.2⟩), fun σ m => if h : m.1 = σ.1 then ⟨σ.1, (g _).lay σ.2 (h ▸ m.2)⟩ else σ⟩, fun h => ⟨{
      inputs m := (v _ h).inputs m.2
      Ahead l σ τ := ∃ c l' σ' τ', l = l'.map (⟨c, ·⟩) ∧ σ = ⟨c, σ'⟩ ∧ τ = ⟨c, τ'⟩ ∧ (v _ h).Ahead l' σ' τ'
      start σ := ⟨_, [], _, _, rfl, rfl, rfl, (v _ h).start _⟩
      sealed := by rintro _ _ _ ⟨c, l, σ, τ, rfl, rfl, rfl, r⟩; exact List.forall_mem_map.2 ((v _ h).sealed _ _ _ r)
      query := ?_, part := ?_, batch := ?_, lay := ?_, rare := ?_ }, Fits.among fun c => fits c h⟩⟩
  · simp only [all, Bits.Sealed.among, e]; rfl
  · rintro _ _ _ y ⟨c, l, σ, τ, rfl, rfl, rfl, r⟩ u
    exact .of (((v _ h).query _ _ _ y r fun m a => u _ (List.mem_map_of_mem a)).map (f := fun z => (z.1, ⟨c, z.2⟩)) (g := fun z => (z.1, ⟨c, z.2⟩)) fun _ _ k => ⟨k.1, c, l, _, _, rfl, rfl, rfl, k.2⟩) (Eq.symm (PMF.pure_map ..)) (Eq.symm (PMF.pure_map ..))
  · rintro _ _ _ k a t ⟨c, l, σ, τ, rfl, rfl, rfl, r⟩
    exact .of (((v _ h).part _ _ _ k a t r).map fun _ _ k => by exact ⟨k.1, c, l, _, _, rfl, rfl, rfl, k.2⟩) (Ride.run_map ..) (Ride.run_map ..)
  · rintro _ _ _ m k x ⟨c, l, σ, τ, rfl, rfl, rfl, r⟩
    refine .of (.map (g := fun b => ((b.1.1, fun i u => (b.1.2.1 i u).map (Prod.map id (⟨c, ·⟩)), ⟨c, b.1.2.2⟩), b.2.map (Prod.map id (⟨c, ·⟩)))) ((v _ h).batch l σ τ m k x r)
      fun a b k => by exact ⟨k.1, k.2.1.trans (by simp only [List.map_map]; rfl), c, _, _, _, by erw [List.map_append, List.map_map, List.map_map]; rfl, rfl, rfl, k.2.2⟩) (Ride.run_map ..) ?_
    simp only [whole, Drafts.at]; erw [Ride.run_map]
    simp only [PMF.bind_map, PMF.map_bind, comp_def, PMF.map_comp]
    refine congrArg _ (funext fun z => Eq.symm ((PMF.map_comp (List.map _) _ (Prod.mk _)).symm.trans ?_))
    simp only [← draws_seats, PMF.map_comp]; rfl
  · rintro _ _ _ _ _ ⟨c, l, σ, τ, e, rfl, rfl, r⟩ u
    obtain ⟨a, b, rfl, rfl, e'⟩ := List.map_eq_append_iff.1 e.symm
    obtain ⟨m, b, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e'
    exact ⟨c, a ++ b, _, _, List.map_append.symm, rfl, dif_pos rfl, (v _ h).lay _ _ _ _ _ r fun m a => u _ (List.mem_map_of_mem a)⟩
  · intro τ m n z u i x
    simp only [Drafts.at] at u; erw [Ride.run_map, PMF.map_comp] at u
    obtain ⟨y, w, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    exact Eq.mp (congrArg (Rare _) (PMF.map_comp (y.2.1 i x) salts _)) (Rare.map (inputs := fun x : I.Package × Σ c, (g c).Mark => (v _ h).inputs x.2.2) (f := Prod.map id (⟨τ.1, ·⟩)) ((v _ h).rare τ.2 m n _ ((PMF.mem_support_map_iff ..).2 ⟨y, w, rfl⟩) i x))

theorem Shower.recast [Inhabited I.Package] {R : Recast I M P F} {G : Program I A B} (g : Shower ask piece bit most G join) (leaves : R.Leaves piece fun _ => none)
    (blind : ∀ k m f, (R.file k m f).asExperimentStep.AsksOnly (¬ HasUse [6, 23, 24, 26] ·)) {join'} (same : ∀ k m, join (R.mode k m) = join' m) :
    Nonempty (Shower (I := I.as M P F) ask piece bit most (recasting R G) join') := by
  choose u e using g.sealed
  choose v fits using g.good
  let first (σ : R.extension.State) m f := (R.file σ.1 m f).asExperimentStep.bind fun z => .done (z.1, z.2, σ.1, σ.2 ++ [z.1])
  refine ⟨⟨fun τ k s c => raise (fun m σ => (σ.1, m σ.2)) (@ite _ (k < τ.2.1.2.length) (Classical.propDecidable _) (raise (fun m (σ : R.extension.State × G.State) => (σ.1, m σ.2)) (g.opens τ.2.2 k s c)) none),
      fun h => (moved (I := I.as M P F) (recast_at (R := R) G h) (sealedBare (u h) leaves rfl)).imp fun _ k => (eq_of_heq k).trans ?_⟩,
    ⟨g.Mark, fun σ m => (g.draft σ.2.2 (R.mode σ.1 m)).bind fun z => ((first σ.2.1 (R.mode σ.1 m) z.1).withValues (G.laid z.2.2)).bind fun w =>
      .done (w.1, fun i u s => (z.2.1 i u s).map w.2.1 id, σ.1, w.2.2, z.2.2), fun σ m => (σ.1, σ.2.1, g.lay σ.2.2 m)⟩, fun h => ?_⟩
  · rw [← e h]; rfl
  let U := extendAt (g.toDrafts.at h) R.extension first
  let w : Good U fun m _ => join m := (v h).extendAt (fun _ _ => ⟨rfl, fun _ => trivial⟩) (fun _ _ _ _ => trivial) (fun _ _ _ => Star.asks_map _ (Later.fewer (blind ..)))
    fun σ shown => ⟨fun w j => w.2.1 (shown.2.2[j]?.elim default (·.2)), by simp only [first, Recast.extension, Ride.assoc]; rfl, fun _ i y u => by dsimp only; rw [show shown.2.2[i]? = _ from u]; rfl⟩
  let z : Good (S := bare R (G.at h)) ⟨g.Mark, fun σ m n => (U.draft σ.2 (R.mode σ.1 m) n).map fun z => (z.1, z.2.1, σ.1, z.2.2), fun σ m => (σ.1, σ.2.1, g.lay σ.2.2 m)⟩ fun m _ => join' m :=
    { inputs := w.inputs
      Ahead l σ τ := σ.1 = τ.1 ∧ w.Ahead l σ.2 τ.2
      start σ := ⟨rfl, w.start _⟩
      sealed l σ τ r := w.sealed _ _ _ r.2
      query := by rintro l ⟨s, σ⟩ ⟨_, τ⟩ y ⟨⟨⟩, r⟩ n; exact (w.query l σ τ y r n).map fun _ _ k => ⟨k.1, rfl, k.2⟩
      part := by rintro l ⟨s, σ⟩ ⟨_, τ⟩ k a t ⟨⟨⟩, r⟩; exact (w.part l σ τ k a t r).map fun _ _ k => ⟨k.1, rfl, k.2⟩
      batch := by
        rintro l ⟨s, σ⟩ ⟨_, τ⟩ m n x ⟨⟨⟩, r⟩
        refine .of (Over.map (f := fun y => (y.1, y.2.1, s, y.2.2)) (g := fun b => ((b.1.1, b.1.2.1, s, b.1.2.2), b.2)) (w.batch l σ τ (R.mode s m) n x r) fun a b k => ?_) (by rw [← same s m]; rfl) ?_
        · exact ⟨k.1, k.2.1, rfl, k.2.2⟩
        simp only [whole, PMF.bind_map, PMF.map_bind, PMF.map_comp]; rfl
      lay l m l' σ τ r v := ⟨r.1, w.lay _ _ _ _ _ r.2 v⟩
      rare τ m n z v i x := let ⟨y, a, e⟩ := (PMF.mem_support_map_iff ..).1 v; e ▸ w.rare _ _ _ y a _ _ }
  obtain ⟨-, -, a, b, c⟩ := ServiceSimulator.mk.inj (recast_at (R := R) G h)
  refine (good_same z (eq_of_heq a) (eq_of_heq b) (eq_of_heq c) (funext₃ fun σ m n => ?_)).imp fun _ k => ?_
  · simp only [U, extendAt, Drafts.at, answered_at, Ride.run_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, comp_def, RandomizedOracleAlgorithm.run, PMF.pure_map]; rfl
  erw [k]; intro l a b r t s c
  refine ((fits h).beside (Y := R.extension.State) (fun σ k => k < σ.2.length) l a.2 b.2 r.2 t s c).raise (up := fun m (σ : (recasting R G).State) => (σ.1, m σ.2)) (up' := fun m σ => (σ.1, m σ.2)) ?_
  exact fun _ _ e _ _ _ r => ⟨r.1, e _ _ _ r.2⟩

end Proofs.Core.At
