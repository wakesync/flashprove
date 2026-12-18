-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The protocol and the verifier of rooms are those of a closed description. -/
import Direct.Roster
import Direct.Picks
import Proofs.Checks.TopRules
import Emit.Emitted
import Top.Published
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Readable.Roster.Built
open Statements Proofs KL.Klv
variable {S : Roster} {files} (b : S.Built files)
/-- With the provers of the plans, or with none. -/
def expanded (whole : Bool) : Expanded S.room files := let p := b.papered.proving
  ⟨b.key, b.expands, (bif · then b.closed.V.IsSafeguard else b.closed.V.IsWeights), { p with provers := bif whole then p.provers else ∅ }⟩
theorem protocol {claim whole} (spec : claim.spec = S.spec.resolvedText) : let I := b.closed.separated
    (b.expanded whole).protocol claim = ⟨I.iop, (tensorReaders.model S.spec.resolvedText <| I.weights ·), (tensorReaders.constraints S.spec.resolvedText <| I.safeguard ·),
      (bif whole then some b.closed.prover else none).elim ∅ (I.provers · .univ)⟩ :=
  (congrArg (fun P => ({ P with provers := bif whole then P.provers else ∅ } : ExplicitProtocol claim)) (b.papered.protocol_eq claim)).trans (by rw [spec]; cases whole <;> rfl)
theorem whole (none : S.restricted = fun _ => false) : b.closed.Whole := Suite.Served.whole (none ▸ b.serves) _
/-- The tables with other arrays under the number i. -/
def _root_.Statements.Tables.set {V : ParsedVerifierDescription} (T other : Tables V) (i : ℕ) : Tables V :=
  { T with oneTime g a w := Function.update (T.oneTime g a w) i (other.oneTime g a w i)
           batch p x texts string := Function.update (T.batch p x texts string) i (other.batch p x texts string i) }
omit b in
theorem rules_free {numbers rules a σ σ' i} (same : ∀ j ≠ i, σ j = σ' j) (n : i ∉ numbers) (r : ∀ R ∈ rules, R.debts = [] ∧ i ∉ R.ids) (h : rulesOf numbers rules a σ) :
    rulesOf numbers rules a σ' := ⟨fun j m => same j (ne_of_mem_of_not_mem m n) ▸ h.1 j m, fun R m => ⟨fun c u => (Top.vanishes_iff ..).2 ((c.holds_congr fun j v => same j
      (ne_of_mem_of_not_mem (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, u, v⟩)) (r R m).2)).1 ((Top.vanishes_iff ..).1 ((h.2 R m).1 c u))), by simp [(r R m).1]⟩⟩
theorem free {T other : Tables b.closed.V} {secrets batches} : let X := Front.used b.closed.files b.closed.prover b.closed.V
    ∀ i ∈ [2 ^ 24 + 15, 2 ^ 24 + 14], T.AreWitnesses X secrets batches → (T.set other i).AreWitnesses X secrets batches := by
  intro X i m h string
  have k j : Key.Unnamed (b.closed.V.variant j).schedules (X j) i := by
    obtain ⟨_, _, _, -, _, -, _, -, -, -, u⟩ := b.speaks j
    have : b.closed.prover.programs j = b.plans j := congrArg b.plans (Fin.ofNat_val_eq_self j)
    simp only [X, Front.used, this]; split <;> exact u i m
  have low : 5 ≠ i ∧ 12 ≠ i := by clear * - m; revert i; decide
  have three {T X} (u : Key.Unnamed T X i) {q} m {c} (e : c = []) := List.forall_mem_append.2 ⟨(u.2 q m).2, List.forall_mem_singleton.2 (show (KL.Props.mk c []).debts = [] ∧ i ∉ (KL.Props.mk c []).ids from e ▸ ⟨rfl, nofun⟩)⟩
  refine ⟨fun g => ((h string).1 g).imp (Function.update_of_ne low.1 ..).trans (rules_free (fun j n => (Function.update_of_ne n ..).symm) ?_ ?_), fun p texts a => ?_⟩
  · cases g; exacts [((k 0).2 _ (.head _)).1, ((k 0).2 _ (.tail _ (.head _))).1]
  · cases g; exacts [three (k 0) (.head _) rfl, three (k 0) (.tail _ (.head _)) (k 0).1.1]
  obtain ⟨u, v, w⟩ := (h string).2 p texts a
  have last := (k p.1).2 _ (.tail _ (.tail _ (.head _)))
  have obey {a own σ y} (r : (batchProgramOf (b.closed.V.variant p.1) (X p.1)).Rules a ((b.closed.V.parameters p.1).withOwn σ own)) :
      (batchProgramOf (b.closed.V.variant p.1) (X p.1)).Rules a ((b.closed.V.parameters p.1).withOwn (Function.update σ i y) own) :=
    ⟨rules_free (fun j n => ite_congr rfl (fun _ => rfl) fun _ => (Function.update_of_ne n ..).symm) last.1 (three (k p.1) (.tail _ (.tail _ (.head _))) (by rw [(k p.1).1.2]; rfl)) r.1,
      fun _ m => nomatch (k p.1).1.1 ▸ m⟩
  exact ⟨(Function.update_of_ne low.1 ..).trans u, (Function.update_of_ne low.2 ..).trans v, fun s lt => ⟨obey (w s lt).1, fun t m a o n => obey ((w s lt).2 t m a o n)⟩⟩
section
open KL Direct Offer
/-- Each specified prover has one whose witness differs in the picks alone, and whose picks x are good for θ. Messages are made of
the picked tables by speaks. -/
def Sends (θ : Tables b.closed.V) (Good : Rig → Direct.Values → Tabs Direct.F → Prop) : Prop :=
    let c := b.closed; let P (s : ProverSetup c.V) := s.provers.under c.protocol.publishedSeparators
    ∀ y ∈ c.separated.provers c.prover .univ, ∃ s s' other, (y.provers = P s ∧ s'.tables = s.tables.set other array.1) ∧
      ((∀ i, s'.description i = Front.used c.files c.prover c.V i) ∧ ∃ join, ⟨P s', join⟩ ∈ c.separated.provers c.prover .univ) ∧
    ∀ i, let v := b.variant files i; let K := v.key
      (∀ p x texts string maskOf, Good (K.batchRig v.labels v.picks v.asides (K.promise v.labels v.layout (b.job i) (b.meaning i) maskOf))
        (s'.tables.batch p x texts string array.1) (θ.batch p x texts string)) ∧
      ∀ g a w, Good (K.onceRig v.labels v.picks v.asides g false) (s'.tables.oneTime g a w array.1) (θ.oneTime g a w)
/-- **A specified prover makes all its picks by any rule**, which may differ from proof to proof. -/
theorem obeys (θ) (rule : Tabs Direct.F → Picker) : b.Sends θ fun R x t => R.Obeys x (rule t) := by
  rintro _ ⟨_, ⟨s, is, rfl⟩, rfl⟩
  choose x picks using (Rig.obeying <| rule ·)
  have e := funext is
  refine ⟨s, { s with tables := _, areWitnesses z m := e ▸ b.free _ (.tail _ (.head _)) (e ▸ s.areWitnesses z m) },
    ⟨fun g a w _ => x (θ.oneTime g a w), fun p y t u _ => x (θ.batch p y t u), 0⟩, ⟨rfl, rfl⟩, ⟨is, _, _, ⟨_, by exact is, rfl⟩, rfl⟩, fun i => ⟨fun p y t u _ σ k => ?_, fun g a w σ k => ?_⟩⟩
  · exact picks _ _ rfl rfl σ (k.trans (Function.update_self array.1 _ (s.tables.batch p y t u)))
  · exact picks _ _ (by cases g <;> rfl) rfl σ (k.trans (Function.update_self array.1 _ (s.tables.oneTime g a w)))
/-- **It takes any tables that fulfil the batch's constraints**, and any advice that shows the format. -/
theorem sends (θ) : b.Sends θ Rig.Picks := fun y m => let ⟨s, s', o, u, v, k⟩ := b.obeys θ toward y m
  ⟨s, s', o, u, v, fun i => ⟨fun _ _ _ _ _ => ((k i).1 _ _ _ _ _).picks, fun _ _ _ => ((k i).2 _ _ _).picks⟩⟩
end
/-- **The provers are those of Prover/Overview**, with any tables that are witnesses. These may have any signs and any picks. -/
theorem spoken (claim) : ((b.expanded true).protocol claim).provers ≍ b.closed.separated.provers ⟨fun i => b.plans (.ofNat _ i)⟩ .univ ∧ type_of% b.speaks ∧
    type_of% @b.free ∧ type_of% @Direct.Offer.pick_any ∧ type_of% b.obeys ∧ type_of% b.sends :=
  ⟨by rw [show (b.expanded true).protocol claim = _ from b.papered.protocol_eq claim]; rfl, b.speaks, @b.free, @Direct.Offer.pick_any, b.obeys, b.sends⟩
theorem verifier : let c := b.closed; ∃ K : ℕ → KL.Klv.Kept,
    (∀ i : Fin (c.V.last + 1), (∃ R ∈ (c.V.variant i).ahead (), K i = keptOf (c.V.contents i).schedules R) ∧ ((K i).sealed []).isSome ∧ (K i).formedOnce ∧ (c.V.variant i).RowsApart) ∧
    ∀ log i bytes key C strings requests bySlot, verifierOf S.room files log i bytes key C strings requests bySlot =
      if i ≤ c.V.last then Closed.runKeyed (K i) log bytes key C strings requests bySlot else (requests.map fun _ => false, bySlot.map fun _ => false) := by
  refine ⟨fun n => (b.variant files (.ofNat _ n)).kept, fun i : Fin (S.last + 1) => by simp only [Fin.ofNat_val_eq_self]; exact b.suite.kept i, fun _ i _ _ _ _ _ _ => ?_⟩
  simp only [verifierOf, b.expands, Variant.kept, Key.kept_picks (H := (b.variant files _).picks) rfl]; by_cases u : i ≤ S.last
  exacts [by rw [decide_eq_true u]; exact (if_pos u).symm, by rw [decide_eq_false u]; exact (if_neg u).symm]
end Readable.Roster.Built
