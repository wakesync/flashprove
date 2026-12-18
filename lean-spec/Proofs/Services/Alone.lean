-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalBondOnce
import Proofs.Services.Compiled

/-! A proof of equality alone. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty
open KL KL.Klv KL.Bridge KL.Bond KL.Paths KL.Final HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
section
variable {setup : Final.Setup} {base : Scrolls} {guard : Bool} (t : Bound setup base guard)
abbrev bondFace : Interface := (proofsOnly Unit (List ProofFiles) ℕ).as Unit ((Tag × Bytes) × List ProofFiles) (proofsOnly Unit (List ProofFiles) ℕ).BatchFile
/-- Both commitments open. A later call gets the batch's openings; with them each own request in the relation passes the check under tag and seal, and any other gets no proof. -/
def BondServed (secrets : t.kernel.Secrets) {N D R V} (hash : Hash) (view : View bondFace N D R V) : Prop :=
  ∃ first ∈ view.key.2.2.head?, let ids := order guard (view.key.1, first.safeguardCommitment)
    t.kernel.Opened secrets hash view.key.1 first.safeguardCommitment ∧ ∀ index file packages, view.turns[index]? = some ((), file, packages) → OnFiles view.key.2.2 file.1 ∧
      ∃ evidence named, (∀ part, (index, (), part) ∈ view.laters → part = some (file.1, evidence, named)) ∧ ∀ request slot own, (request, slot, own) ∈ packages →
        if t.kernel.relation secrets.1 () request.prompt request.output then ∃ client ∈ own,
          (comparesOnce setup (some t.root) guard ids.1 ids.2 ((request.prompt, request.output, ({ file.1 with client }, none, none), evidence), view.key.2.1)).evaluate hash = true
        else own = none
end
namespace Carry
open KL.Final.Bound in
attribute [local irreducible] ZeroKnowledgeBy Sealed.FromTables in
theorem bondHides {setup : Final.Setup} {base guard} (served : ∃ provider : Provider setup, provider.plans = base) (t : Bound setup base guard) (formed : t.checked.FormedOnce) : let limit := min (t.both.serves t.kernel.toPair) (2 ^ 15)
    ∃ simulator : ServiceSimulator _ (List Bool × List ℕ) (List ℕ), ∀ (tables : t.kernel.Witnesses) secrets, t.kernel.MeetsAt t.plansOf tables.admits tables secrets →
      ZeroKnowledgeBy simulator (t.onceAlone tables secrets) (t.kernel.tells tables secrets) ⟨tables.admits, limit, 2 ^ 64, 2 ^ 64⟩ (1 / 2 ^ 146) := by
  intro limit; obtain ⟨provider, rfl⟩ := served; let S := t.kernel; let H := t.plansOf
  obtain ⟨W₀, k, -⟩ := witnesses (M := setup.meaning) (Final.Proof.owed setup) t.accepted t.planned (let W := provider.tables; ⟨W.model, W.safe, W.index, W.carries, W.blank, 0, fun _ _ => False, 0⟩) ⟨provider.meets.1, provider.meets.2.1⟩
  obtain ⟨⟨pass, -, -, granted⟩, each, -⟩ := Root.settled (Final.Proof.owed setup) t.accepted (if guard then fun _ => True else setup.meaning.Format) (if guard then setup.meaning.Shaped else fun _ => True)
  obtain ⟨c, calls, -⟩ := Root.vouched (Final.Proof.owed setup) t.accepted
  have h := (Bool.and_eq_true_iff.1 t.planned).1
  obtain ⟨⟨a, b, d, e⟩, rare, guess, u, v, y, z⟩ := honest_plain (S := S) h rfl rfl rfl
  simp only [Klv.honest, KL.Klv.efforts, KL.Klv.measured, Bool.and_eq_true, decide_eq_true_eq] at h
  have one : S.Settled := fun s => ⟨(each s).1, ⟨Guarded.fed pass granted s⟩⟩
  have all : S.Totals H W₀ := ⟨k.1, k.2.1⟩
  have yes made : (t.under made).passes := Pair.passes_named _ _ pass
  have set made : (t.under made).Settled := fun s => ⟨⟨⟨(one s).1.1.1, (one s).1.1.2⟩, (one s).1.2.1, (one s).1.2.2⟩, ⟨(one s).2.1⟩⟩
  have plans made : H.passes (t.under made).toPair := PairPlans.passes_named _ _ a
  have few : t.making.QueryBound (2 ^ 42) := FewAlg.queryBound (Q := Any) (by unfold Guarded.makeOne; split; exacts [few_le ((formed.1 guard ‹_›).few_indexer _) (by norm_num), trivial])
  have long : t.checked.index.pieces.length ≤ 2 ^ 47 := by have : t.checked.asks + 2 * t.checked.index.counts.sum ≤ _ := calls; rw [Index.length_pieces]; omega
  refine ⟨t.addingOnce.simulator (ServiceSimulator.after (I := proofsOnly Unit (List ProofFiles) ℕ) t.making fun made T => ((t.under made).dressed H (W₀.named _) () (t.under made).forest).simulator T), fun W x own => ?_⟩
  have core := Sealed.hides (I := proofsOnly Unit (List ProofFiles) ℕ) (leak := S.tells W x) (limits := ⟨W.admits, limit, 2 ^ 64 + limit * 0 + 2 ^ 49, 2 ^ 64⟩) (s := fun made => ((t.under made).dressed H (W.named _) () (t.under made).forest).service x)
    (sim := fun made T => ((t.under made).dressed H (W₀.named _) () (t.under made).forest).simulator T) (ε := S.leakError H (up t.both.tails.count) limit (2 ^ 64 + limit * 0 + 2 ^ 49 + 2 ^ 42)) few fun made => Spun.plainFrom (S := t.under made) (W := W.named _) (W₀ := W₀.named _) () (yes made) (plans made) (set made) own all
    ⟨all.owes _, fun s m l y => k.2.2.2 s _ m l k.2.2.1 (y.imp_left False.elim)⟩ (PairPlans.hopeful_named _ _ b) e h.2.1.1 (2 ^ 42) limit _ _
  have p := Recast.hidesBehind (limits := ⟨W.admits, limit, 2 ^ 64, 2 ^ 64⟩) (admits := W.admits) (R := fun made => anewBy (M := Unit) (R := ℕ) (t.checked.pasteAt setup.kernel.bareKinds id () guard made)) (back := id) (part := fun f x => (f.1, x.2)) (same := fun _ => rfl)
    (kept := fun made files => ((made.tag, made.sealed), files)) (told := S.tells W x) (fun _ _ _ _ => id) (fun _ _ _ => rfl)
    (fun made => ⟨fun _ _ => (few_le (Guarded.pasteAt_few _ _ formed c.passes ..) (by omega)).queryBound, fun _ _ _ => by exact trivial⟩) core
  refine (p.underRule endRule_rare).mono' ((add_le_add_left (leak_closed (System.overload_zero (H := H.toPlans) limit (min_le_left ..)) v (y.trans h.1.2.2.2.2) _ rare guess u z) _).trans ?_)
  have w := Final.Keyed.Proof.small (b := limit) (q := 2 ^ 64 + limit * 0 + 2 ^ 49 + 2 ^ 42) (min_le_right ..) (by omega)
  obtain q | q := Lifetime.tiers (t.root.on setup.schedules guard).pair <;> rw [q]
  exacts [w.1.trans (by gcongr <;> norm_num), w.2]
end Carry
open Carry
/-- **Completeness and zero knowledge for a proof of equality alone under a key, at any tables.** An own request reveals its number and whether it is in the relation, which reads no secret; a later call reveals nothing. -/
theorem bondsServeAndHide (N : Type) {setup : Final.Setup} {base guard} (served : ∃ provider : Provider setup, provider.plans = base) (t : Bound setup base guard) (formed : t.checked.FormedOnce) :
    (∀ rows rows', t.kernel.relation rows = t.kernel.relation rows') ∧ ∃ simulator, ∀ (tables : t.kernel.Witnesses) secrets,
      t.kernel.MeetsAt t.plansOf tables.admits tables secrets → (∀ mode texts slot, tables.verdict mode secrets texts slot = 0) →
      let Z := prover (I := bondFace) (t.onceAlone tables secrets) ⟨tables.admits, min (t.both.serves t.kernel.toPair) (2 ^ 15), 2 ^ 64, 2 ^ 64⟩
        (flagged _ fun _ _ number request => (t.kernel.relation secrets.1 () request.prompt request.output, number)) N
      Hides Z simulator (2 ^ 64) (1 / 2 ^ 146) ∧ Always Z fun hash view => Answered (fun _ _ => True) view ∧ BondServed t secrets hash view := by
  obtain ⟨S, k⟩ := bondHides served t formed; obtain ⟨_, _, c⟩ := Once.bondsServeAndHide served t formed
  refine ⟨fun _ _ => rfl, simulator S ⟨fun _ _ => List.unzip, fun _ _ _ _ => (List.range t.kernel.slots).map fun _ => 0⟩ _ N, fun W x own none => ⟨hides (k W x own) (fun m l _ => ⟨_, ?_, fun _ _ _ => rfl⟩) rfl,
    always (c W x own none).2 .any fun h v u a b => ⟨answered b, ?_⟩⟩⟩
  · simp only [Spun.tells, Spun.reports, show ∀ m l, W.verdict m x l = fun _ => 0 from fun m l => funext (none m l), List.unzip_eq_map, Values.own, List.map_map]; rfl
  · rw [BondServed, b.1, b.2.1, b.2.2.1]; exact a
end TwoParty
