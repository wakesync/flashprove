-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalRootShown.lean: definitions and steps under 4 and 5 for kits under published roots: rows and draws of the roots are public, and all else stays hidden. -/
import KL.FinalOwnRingRoutine
import KL.FinalJointCheck
import KL.RootShownLaid
noncomputable section
namespace KL.Final
open KL.Klv KL.Bridge KL.Bond KL.Cards HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped ENNReal Classical
/-- **A published root**: the rows and tables that its prover holds, and the program that gives all its draws (tails and salts of master and copy, the tape of its one-time proof). -/
structure Bound.Publication {setup base guard} (t : Bound setup base guard) where
  hand : t.Hands
  draw : RandomizedOracleAlgorithm (t.wide.A.Drawn t.wide.plans × Salts)
  drawing : Star.Drawing draw
/-- Its ID, files and first copy. -/
def Bound.Publication.root {setup base guard} {t : Bound setup base guard} (u : t.Publication) := ((t.wide.only u.hand).stock ()).from () u.draw
namespace Ring
variable (J : Ring)
abbrev maker (j) := (J.circle.tie (J.ties.maker j)).bound
abbrev Published : Type := ∀ j, (J.maker j).Publication
/-- HasRoom without the room on the roots' tails. -/
structure HasOpenRoom : Prop where
  renews : ∀ i, (J.site i).member.Renews ∧ (J.site i).budget.batches ≤ 2 ^ 15
  few : J.copies ≤ 2 ^ 16
  spares : ∀ i guard, (J.site i).Spares guard
  tails : ∀ j, ∑ i, ∑ guard with J.master i guard = j, (J.site i).points guard + 2 ≤ ((J.site (J.owner j).1).half (J.owner j).2).reach
  some : J.n ≤ 16 ∧ J.ties.k ≤ 32
  apart : ∀ e i, (J.site i).member.Apart (J.ties.tie e).root.papers.describe
  members : ∀ i, let opens := Scrolls.opens (J.site i).papers.pair; ∃ places more, (opens ≤ places ∧ places * ((J.site i).budget.batches + more) ≤ opens * (J.site i).provider.serves) ∧
    (more ≤ 64 ∧ ∀ e, J.ties.memberOf e = i → more ≠ 0) ∧ ∀ g, ∑ e with J.ties.memberOf e = i ∧ J.ties.guard e = g, (J.ties.tie e).places ≤ more * places
variable {J} (x : J.circle.Secrets)
def Published.rows (P : J.Published) (j : Fin J.ties.m) : Rows := (P j).hand.2.rows
/-- Every room proves the empty batch at these secrets. -/
def Idle (own : ∀ i, (J.site i).member.Secrets) : Prop := ∀ i places, ((J.site i).provider.taking (J.tables i)).troupe.Fits (own i) places []
/-- Tied, for weights and safeguards alone. -/
def Together (own : ∀ i, (J.site i).member.Secrets) : Prop := ∀ i, let other guard := (J.owner (J.master i guard)).1
  (own i).1.1 = (own (other false)).1.1 ∧ ∀ string, ((J.tables i).1.1.load string (own i)).2.1 = ((J.tables (other true)).1.1.load string (own _)).2.1
/-- What a twin's prover holds by the ring's own rule. -/
def held (e) : (J.circle.tie e).bound.Hands := let t := J.circle.tie e; ⟨_, (t.under (t.secret (x.tied e)).1).hand (x.own _)⟩
/-- As filesOn, with the published roots. -/
def filesUnder (provers : ∀ i, Star.Parts (J.site i).member.Places (J.site i).member.Secrets (J.circle.wheel.Drawn i × Salts) ℕ) (held : ∀ e, (J.circle.tie e).bound.Hands) (P : J.Published) :=
  strapsOn (R := fun i => J.circle.wheel.Drawn i × Salts) J.ties.memberOf J.ties.rootOf (fun e => (J.ties.tie e).cut) (fun e => ((J.circle.tie e).bound.wide.only (held e)).via Prod.fst)
    (fun i => ((provers i).node (J.site i).budget).sides (x.own i)) fun j => (P j).root
variable (P : J.Published)
def aheadStar : Compiler.Star ℕ := ⟨J.n, J.ties.m, J.ties.k, fun i => (J.site i).member.node (J.tables i), fun j => ((J.maker j).wide.only (P j).hand).stock (),
  fun e => let t := J.circle.tie e; t.bound.wide.bond (⟨_, t.hand t.blank.2⟩, fun _ _ => 0, fun _ _ => 0), J.ties.memberOf, J.ties.rootOf⟩
variable {x}
namespace Rules
variable (rules : Rules x) (P : J.Published)
def asRunUnder : Service J.circle.interfaceAsRun := let provers i := let P := (J.site i).provider; ((rules.routine i).troupe.best.node P.links P.somePlaces (x.own i) (2 ^ 26) (J.site i).budget).parts
  besides x provers (filesUnder x provers (fun e => ⟨_, rules.hand e⟩) P)
def unruledUnder : Service J.circle.interface := routed (Circle.route x) (rules.asRunUnder P)
/-- **The service**: Rules.service, with the published roots. -/
def serviceUnder : Service J.circle.interface := (rules.unruledUnder P).underRule endRule
end Rules
namespace Proof
open _root_.KL.Final.Joined
theorem held_rows (x : J.circle.Secrets) (e) : (held x e).2.rows = x.rows (J.ties.rootOf e) := if_pos rfl
def strappedOn (Q : ∀ i, Star.Parts (J.site i).member.Places (J.site i).member.Secrets (J.circle.wheel.Drawn i × Salts) ℕ) (E : ∀ e, Ridden p128 Unit (J.circle.wheel.Drawn (J.ties.memberOf e))) : Service J.circle.interfaceAsRun :=
  besides x Q (strapsOn (R := fun i => J.circle.wheel.Drawn i × Salts) J.ties.memberOf J.ties.rootOf (fun e => (J.ties.tie e).cut) (fun e => (E e).via Prod.fst) (fun i => ((Q i).node (J.site i).budget).sides (x.own i)) fun j => (P j).root)
theorem strappedOn_eq (Q held) : besides x Q (filesUnder x Q held P) = strappedOn (x := x) P (fun i => pinned (Q i) (x.own i)) fun e => (J.circle.tie e).bound.wide.only (held e) := rfl
omit P
variable (x)
theorem fewRoots (room : J.HasOpenRoom) : J.ties.m ≤ 32 := ((Fintype.card_fin _).ge.trans ((Fintype.card_le_of_injective _ (Function.LeftInverse.injective J.ties.makes)).trans (Fintype.card_fin _).le)).trans room.some.2
omit x in
theorem apartUnder (own) (room : J.HasOpenRoom) (e y) (b : ∃ d, y = chainInput Ride.zeros "batch" ((J.ties.tie e).root.papers.describe ++ d)) : ¬ Compiler.Joint.First (J.fleet.sites own).toKits y ∧ ∀ j, ¬ Star.Begins (J.maker j).wide.rider.part y := by
  obtain ⟨d, rfl⟩ := b
  have fit : ∀ a ∈ ["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"], Ride.Fit a := by simp [Ride.Fit]; decide
  have no {l u v} (m : l ∈ ["link", "link2", "weights", "safeguard", "sample", "sample2"]) (e : chainInput Ride.zeros "batch" u = chainInput Ride.zeros l v) : False := by
    obtain rfl := (Ride.chainInput_inj Ride.length_zeros Ride.length_zeros (fit _ (.head _)) (fit _ (.tail _ m)) e).2.1; simp at m
  refine ⟨fun f => (Fleet.first_form _ f).elim (fun ⟨i, m, d, u⟩ => (Member.begins (J.site i).member (J.tables i) ⟨m, .inl ⟨d, u⟩⟩).elim (fun ⟨_, u, v⟩ => v _ _ (room.apart e i) (clash u).2) fun ⟨_, m, _, u⟩ => no m u) fun ⟨_, m, _, u⟩ => no m u, fun j ⟨_, b⟩ => ?_⟩
  let f := (J.maker j).wide.front
  exact b.elim (no (l := bif f then "weights" else "safeguard") (by cases f <;> simp)) (no (l := bif f then "sample" else "sample2") (by cases f <;> simp) ·.2)
end Proof
/-- **Draws that may be published**: any fixed ones; any that are read off the hashes of a key, beside secret ones; and the secret draws of a root. -/
theorem drawings {α β : Type} : (∀ d : α × Salts, d.2.Full 32 → Star.Drawing (.done d)) ∧
    (∀ (use : ℕ) (inputs : List Bytes) (secret : RandomizedOracleAlgorithm β) (read : List Bytes → β → α × Salts), use < 128 → use ∉ [2, 3, 8, 12] → inputs.length ≤ 2 ^ 43 → secret.QueryBound 0 → (∀ a b, (read a b).2.Full 32) →
      Star.Drawing ((inputs.mapM fun x => Compiler.hash (tagged use x)).asExperimentStep.bind fun a => secret.bind fun b => .done (read a b))) ∧
    ∀ (draw : RandomizedOracleAlgorithm α) trees leaves, draw.QueryBound 0 → Star.Drawing (withSalts draw trees leaves 32) := by
  refine ⟨fun d full => ⟨trivial, fun _ => trivial, fun _ _ m => (PMF.mem_support_pure_iff ..).1 m ▸ full⟩, fun use inputs secret read small other few quiet full => ⟨?_, fun h => ?_, fun h d m => ?_⟩,
    fun draw _ _ quiet => have k := withSalts_noQuery quiet _ _ _; ⟨QueryBound.mono' _ (Nat.zero_le _) k, fun _ => .quiet k, fun _ _ => salts_full quiet⟩⟩
  · exact QueryBound.mono' _ (by omega) (ManyProofsKit.qb_bind (FewAlg.queryBound (few_mapM (c := 1) fun _ _ => few_hash ..)) fun _ => qb_done quiet _)
  · refine (Star.Avoids.step (Ride.only_mapM fun x _ => Ride.only_hash fun ⟨u, m, _, e⟩ => other ?_)).bind fun _ _ => (Star.Avoids.quiet quiet).map _
    exact (Star.hashInput_inj small (by simp at m; omega) e).1 ▸ m
  obtain ⟨_, -, v⟩ := Ride.mem_bind m; obtain ⟨_, -, rfl⟩ := Ride.mem_map_run v; exact full _ _
theorem Proof.sameRoot {X R} (D : Ridden p128 X R) {a b} (root : D.root a = D.root b) (once : D.once a = D.once b) (draw) : ((D.only a).stock ()).from () draw = ((D.only b).stock ()).from () draw :=
  let f r o := Star.Stock.from ⟨ℕ, D.A.Weights, Unit, D.A.Drawn D.plans, D.rider.part, D.rider.draw, D.B.forest, 2 ^ 35, fun _ => (Ridden.rider { D with root _ := r, once _ := o }).committer a, ()⟩ () draw
  show f (D.root a) (D.once a) = f (D.root b) (D.once b) by rw [root, once]
theorem Proof.blind {setup base guard} {t : Bound setup base guard} (only : guard = false) (z z' : t.Hands) : (z.2.rows = z'.2.rows → z.2.tables.safe [] = z'.2.tables.safe [] → ∀ draw, ((t.wide.only z).stock ()).from () draw = ((t.wide.only z').stock ()).from () draw) ∧
    ∃ u : t.Hand z.1, u.rows = z.2.rows ∧ u.tables = z'.2.tables := by
  have k (z : t.Hands) := (t.rootFacts (setup' := setup) z).2.1
  subst only
  exact ⟨fun rows tables => Proof.sameRoot t.wide (Subtype.ext ((k z).trans (rows.trans (k z').symm))) tables,
    { z.2 with tables := z'.2.tables, meets := z'.2.meets, index := nofun }, rfl, rfl⟩
/-- **It is the service of KL/FinalOwnRingRoutine**, and so of KL/FinalJoint, if the draws are the secret ones. Under twins a root reads its rows and the tables of its own one-time proof alone, so any secrets with these rows may hold it. -/
theorem published_isTheService (twins : ∀ e, J.ties.guard e = false) (rules : Rules x) :
    let Own (P : J.Published) := ∀ j, let K := (J.maker j).wide.stock (P j).hand
      (P j).hand.2.tables.safe [] = (rules.hand (J.ties.maker j)).tables.safe [] ∧ (P j).draw = withSalts K.draw K.trees K.leaves 32
    (∀ P, x.rows = P.rows → Own P → rules.serviceUnder P = rules.service) ∧ ∀ holder : J.circle.Secrets, holder.rows = x.rows → ∃ P, x.rows = P.rows ∧ Own P ∧ ∀ j, (P j).hand.1 = (held holder _).1 := by
  have made (j) : x.rows (J.ties.rootOf (J.ties.maker j)) = x.rows j := congrArg _ (J.ties.makes j)
  refine ⟨fun P rows own => congrArg (fun s => (routed (I := J.circle.interfaceAsRun) (Circle.route x) s).underRule endRule) ?_, fun holder rows => ?_⟩
  · rw [Rules.asRun, Proof.strapped_eq, Rules.asRunUnder, Proof.strappedOn_eq]
    exact congrArg (fun root => besides x _ (strapsOn (R := fun i => J.circle.wheel.Drawn i × Salts) J.ties.memberOf J.ties.rootOf _ _ _ root)) (funext fun j => (congrArg (Star.Stock.from _ _) (own j).2).trans
      ((Proof.blind (t := J.maker j) (twins _) _ ⟨_, rules.hand _⟩).1 (((rules.rows _).trans ((made j).trans (congrFun rows j))).symm) (own j).1 _))
  choose u same tables using fun j => (Proof.blind (t := J.maker j) (twins _) (held holder _) ⟨_, rules.hand _⟩).2
  exact ⟨fun j => let K := (J.maker j).wide.stock ⟨_, u j⟩; ⟨⟨_, u j⟩, _, (drawings (β := Unit)).2.2 K.draw K.trees K.leaves fun _ => trivial⟩,
    funext fun j => ((same j).trans ((Proof.held_rows ..).trans ((congrFun rows _).trans (made j)))).symm, fun j => ⟨congrArg (·.safe []) (tables j), rfl⟩, fun _ => rfl⟩
/-- **The premises can be met.** The room of KL/FinalJoint is enough (klr beside, klo circle). Quiet secrets are idle, and without first rooms all are. Any secrets publish their roots at any draws. Under twins the same weights and rows stand in with any safeguards. -/
theorem published_premises : (J.HasRoom → J.HasOpenRoom) ∧ (∀ own : ∀ i, (J.site i).member.Secrets, (∀ i, (J.site i).member.Quiet (own i)) → Idle own) ∧ ((∀ i room, ¬(J.site i).provider.first room) → ∀ own, Idle (J := J) own) ∧
    (∀ (x : J.circle.Secrets) (draw : ∀ _, _), (∀ j, Star.Drawing (draw j)) → ∃ P : J.Published, x.rows = P.rows ∧ ∀ j, (P j).draw = draw j) ∧
    ((∀ e, J.ties.guard e = false) → ∀ (x : J.circle.Secrets) (safeguard : ∀ _, _), ∃ standIn : J.circle.Secrets, standIn.rows = x.rows ∧ ∀ i, standIn.own i = ((x.own i).1, safeguard i)) := by
  have idle {f : PublicFiles} (m : f.Places) : f.Admitted m [] := by obtain ⟨_, _, _ | _⟩ := f <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun; unfold Says.Further.placed roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]
  have k (own : ∀ i, (J.site i).member.Secrets) (quiet : ∀ i, (J.site i).member.Quiet (own i)) : Idle own := fun i m => Rooms.Proof.fitted _ m _ [] (quiet i _) (idle _)
  refine ⟨fun r => ⟨r.1, r.2, r.3, r.4, r.5.1, r.5.2, r.5.3⟩, k, fun total own => k own fun i r first => absurd first (total i r),
    fun x draw u => ⟨fun j => ⟨held x _, draw j, u j⟩, funext fun j => ((Proof.held_rows x _).trans (congrArg _ (J.ties.makes j))).symm, fun _ => rfl⟩, fun twins x s => ⟨⟨fun i => ((x.own i).1, s i), x.rows, fun e => ?_⟩, rfl, fun _ => rfl⟩⟩
  have t := x.tied e; unfold Joined.Matches at t ⊢
  exact ⟨t.1, by have := t.2; rw [if_neg (by simp [twins e])] at this ⊢; exact this⟩
/-- All of them: services of one kit on one master of the weights, each with a twin to one root, at any weights, safeguards and draws. -/
theorem published_isNotEmpty (site : Site) {T} (t : Joined (site.member.footing T) false) (n) (renews : site.member.Renews ∧ site.budget.batches ≤ 2 ^ 15) (few : (n + 1) * (site.budget.links + 1) ≤ 2 ^ 16 ∧ n < 16)
    (tails : ∀ guard, site.Spares guard ∧ (n + 1) * site.points guard + 2 ≤ (site.half guard).reach) (apart : site.member.Apart t.root.papers.describe)
    (room : let opens := Scrolls.opens site.papers.pair; max opens t.places * (site.budget.batches + 1) ≤ opens * site.provider.serves) :
    let J := Beside.ring ⟨n, n + 1, fun _ => site, id, id, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩ (fun _ => T) ⟨1, n + 1, id, 0, fun _ => false, fun _ => t, 0, fun _ => Subsingleton.elim .., fun _ => ⟨rfl, rfl⟩⟩
    J.HasOpenRoom ∧ (∃ own, Idle (J := J) own ∧ Together own) ∧ ∀ weights (draw : ∀ _, _), (∀ j, Star.Drawing (draw j)) → ∃ P : J.Published, (∀ j, (P j).draw = draw j) ∧
      ∀ safeguard, ∃ x : J.circle.Secrets, (∀ i, x.own i = ((weights, safeguard) : site.member.Secrets)) ∧ x.rows = P.rows ∧ Tied x ∧ Nonempty (Rules x) ∧ ((∀ room, ¬site.provider.first room) → Idle (J := J) x.own) := by
  intro J
  have k := (Beside.isNotEmpty site n renews few.1 tails).1
  refine ⟨⟨k.1, k.2, k.3, k.4, ⟨few.2, few.2.trans (by norm_num)⟩, fun _ _ => apart, fun i => ⟨_, 1, ⟨le_max_left .., room⟩, ⟨by decide, fun _ _ => nofun⟩, fun _ =>
    (Finset.sum_le_sum_of_subset (t := {i}) fun _ m => Finset.mem_singleton.2 (Finset.mem_filter.1 m).2.1).trans ((Finset.sum_singleton ..).trans_le ((le_max_right ..).trans_eq (Nat.one_mul _).symm))⟩⟩,
    let ⟨y, quiet⟩ := site.member.someQuiet; ⟨fun _ => y, (published_premises (J := J)).2.1 _ fun _ => quiet, fun _ => ⟨rfl, fun _ => rfl⟩⟩, fun w draw u => ?_⟩
  let y := (w, (site.member.footing T).tables.blank)
  obtain ⟨P, rows, same⟩ := (published_premises (J := J)).2.2.2.1 ⟨fun _ => y, fun _ => t.rows y, fun _ => t.equal y⟩ draw u
  refine ⟨P, same, fun s => ?_⟩
  let x : J.circle.Secrets := ⟨fun _ => (w, s), fun _ => t.rows y, fun _ => t.equal y⟩
  have tied : Tied x := fun _ => ⟨rfl, fun _ => rfl⟩
  exact ⟨x, fun _ => rfl, rows, tied, (Proof.ownRules tied).nonempty, fun total => (published_premises (J := J)).2.2.1 (fun _ => total) _⟩
end Ring
end KL.Final
