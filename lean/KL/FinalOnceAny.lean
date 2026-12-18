-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalOnceAny.lean: soundness under all keys for any files and any seals, brought with each proof. After KL/FinalKeyedAny. -/
import KL.FinalKeyedAny
import KL.AnySome
import KL.FinalOnceMany
import KL.OnceAnyTie
namespace KL.Final.Once
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
noncomputable section
/-- Files as for any files, whose schedules have the form that keys ask. -/
abbrev Brings := {picked : Picked // picked.files.FormedOnce ∧ picked.files.Unlisted}
/-- The test of the digests. It also asks the hash function for those of the data that each index reads. -/
def tie (picked : Picked) : DeterministicOracleAlgorithm Bool := Tie.onceTie picked.texts picked.files.schedules picked.files.layout picked.part picked.statement picked.modelPart
/-- Each proof brings its files, tags, seals, and any commitment to a safeguard. A reading names the files and, if this commitment is the told one, holds what the bit check reads. -/
def bitCheckOfAnyFiles : BitCheck where
  ClientFiles := Σ picked : Brings, picked.1.files.KeyedProof
  Shared := Σ picked : Brings, picked.1.files.KeyedProof
  Evidence := List Bytes
  Reading := Σ picked : Brings, Option (Option (picked.1.files.Places × ℕ))
  shared files := ⟨files.1, files.1.1.files.onceBitCheck.shared files.2⟩
  slot files := files.1.1.files.onceBitCheck.slot files.2
  check commitments prompt output files := do pure ((← tie files.1) && (← files.1.1.files.onceVerify commitments.1 prompt output files.2))
  read commitments shared evidence := do
    let tied ← tie shared.1
    let readings : ℕ → Option (shared.1.1.files.Places × ℕ) ← shared.1.1.files.onceBitCheck.read commitments shared.2 evidence
    pure fun slot => some ⟨shared.1, if shared.2.2.2.1.safeguardCommitment = commitments.2 then some (if tied then readings slot else none) else none⟩
/-- The same with files for some slots only. -/
def bitCheckOfSomeSlots : BitCheck :=
  { bitCheckOfAnyFiles with
    read commitments (shared : bitCheckOfAnyFiles.Shared) (evidence : List Bytes) := do
      let tied ← tie shared.1
      let readings : ℕ → Option (shared.1.1.files.Places × ℕ) ← shared.1.1.files.onceBitCheckSome.read commitments shared.2 evidence
      pure fun slot => some ⟨shared.1, if shared.2.2.2.1.safeguardCommitment = commitments.2 then some (if tied then readings slot else none) else none⟩ }

namespace Brought
open Final.Proof AnyFiles Keyed.Brought Guarded
local notation "Good" => HashCore.Game.Good
/-- What is asked of programs and their indexes. -/
structure Placed (c : Chair) : Prop extends Seated c where
  once : c.1.files.FormedOnce
  brief : ∀ g, Tie.Brief (Tie.halfAt c.1.files.schedules g)
variable {I : Type} (f : I → Chair)
abbrev Seat (I : Type) := (I × Seals) × Tag × Bytes
abbrev side (i : I) (b : Bool) : Half := Tie.halfAt (f i).1.files.schedules b
def frames (i : I) (b : Bool) : Bytes := (f i).1.files.onceFrame b
def stamps (P : I → Σ S : Guarded p128, S.Mode) (q : Seat I) (b : Bool) : Option Stamp := if (side f q.1.1 b).bound.length = 192 ∧ (f q.1.1).1.batch.length = 128 then (P q.1.1).1.stampBy (frames f q.1.1) q.1.2 b else none
def Sees (q : Seat I) (b : Bool) (H : HashCore.Game.Log) : Prop := Tie.Sees (side f q.1.1 b) H
def Known (q : Seat I) (k : AnyFiles.Step) (H : HashCore.Game.Log) : Prop := Keyed.Brought.Known f (q.1.1, q.2) k H ∧ ∀ b l, k = some (b, some l) → Sees f q b H
/-- Programs P with all tags and seals. -/
abbrev member (P : I → Σ S : Guarded p128, S.Mode) := sealedOnce (fun q : Seat I => (taggedBy (P · |>.1) q.1).tagged (f q.1.1).1.batch.length) (fun q => ((P q.1.1).2, q.2.1)) (fun q => Final.Proof.wide (f q.1.1))
  (fun q => stamp f (q.1.1, q.2)) (fun q => Knows f (q.1.1, q.2)) (stamps f P) (Sees f)
abbrev system (q : Seat I) : Guarded p128 := (taggedBy (kern f) q.1).tagged (f q.1.1).1.batch.length
variable {f}
theorem parts (i b) : let A := (kern f i).stack b; let h := side f i b
    (h.part = A.once ∧ h.ties.1 = A.offline false ∧ A.onceData = h.data.leaves h.part) ∧ (A.bound = h.bound ∧ A.frame = h.frame) ∧ (kern f i).hasIndex b = h.part.near.isSome ∧ frames f i b = h.indexFrame := by
  unfold kern side frames; obtain ⟨⟨⟨_, _, _ | _⟩, _⟩, _⟩ := f i <;> cases b <;> exact ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
theorem stack_eq (q : Seat I) (b) : (system f q).stack b = ((kern f q.1.1).stack b).tagged ((kern f q.1.1).tagsBy q.1.2 b) := by cases b <;> rfl
theorem long192 {q b l H} (a : Known f q (some (b, some l)) H) : (side f q.1.1 b).bound.length = 192 := by
  have := a.1.1.1; simp only [List.range, List.range.loop, List.map_cons, List.cons.injEq] at this; cases b; exacts [this.1, this.2.1]
omit f in
theorem fronts {J} (S : J → Guarded p128) (m wide i σ) : let M := Guarded.member S m wide i; (M.model.frame = (S i).frame ∧ M.guard.frame = (S i).guardFrame) ∧
    ∀ b, (M.side σ b).part.sampleFrame = ((S i).stack b).frame ∧ (M.side σ b).part.configuration = ((S i).stack b).bound ++ ((S i).stack b).frame := ⟨⟨rfl, rfl⟩, Bool.rec ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩
theorem stamped_is {q : Seat I} {b t} (e : t ∈ stamps f (fun i => ⟨kern f i, mode f i⟩) q b) : ((side f q.1.1 b).bound.length = 192 ∧ (kern f q.1.1).hasIndex b) ∧ t = ⟨(side f q.1.1 b).indexFrame, (q.1.2 b).1.1, (q.1.2 b).2⟩ := by
  obtain ⟨n, e⟩ := Option.ite_none_right_eq_some.1 e; obtain ⟨h, e⟩ := Option.ite_none_right_eq_some.1 e
  exact ⟨⟨n.1, h⟩, by rw [← (parts _ b).2.2.2]; exact (Option.some.inj e).symm⟩
/-- Equal first bytes part into equal digests, tags and frames. -/
theorem cutOnce {i j : Seat I} {b l K} (good : Good (places more) K) (u : Known f i (some (b, some l)) K) (v : Known f j (some (b, some l)) K)
    (e : ((system f i).stack b).bound ++ ((system f i).stack b).frame = ((system f j).stack b).bound ++ ((system f j).stack b).frame) :
    (side f i.1.1 b).bound ++ (side f i.1.1 b).frame = (side f j.1.1 b).bound ++ (side f j.1.1 b).frame ∧ (kern f i.1.1).hasIndex b = (kern f j.1.1).hasIndex b ∧ (kern f i.1.1).tagsBy i.1.2 b = (kern f j.1.1).tagsBy j.1.2 b := by
  rw [stack_eq, stack_eq] at e
  change _ ++ (kern f i.1.1).tagsBy i.1.2 b ++ ((kern f i.1.1).stack b).frame = _ ++ (kern f j.1.1).tagsBy j.1.2 b ++ ((kern f j.1.1).stack b).frame at e
  rw [(parts i.1.1 b).2.1.1, (parts i.1.1 b).2.1.2, (parts j.1.1 b).2.1.1, (parts j.1.1 b).2.1.2, List.append_assoc, List.append_assoc] at e
  obtain ⟨x, y⟩ := List.append_inj e ((long192 u).trans (long192 v).symm)
  have last {q : Seat I} (a : Known f q (some (b, some l)) K) (t) : Tie.ending (t ++ (side f q.1.1 b).frame) = Tie.ending (side f q.1.1 b).frame := by
    obtain ⟨_, -, e⟩ := a.1.1.2.2; replace e : Tie.ending (side f q.1.1 b).frame = _ := e; have := (congrArg List.length e).trans (Tie.hex_length _); rw [Tie.ending, List.length_drop] at this
    rw [Tie.ending, Tie.ending, List.length_append, List.drop_append, List.drop_of_length_le (by omega), List.nil_append]; congr 1; omega
  obtain ⟨⟨c, r, t, -⟩, -⟩ := Layout.bytes_apart (Tie.Names.one (narrow good) u.1.1.2.2 (by rw [← last u, y, last v]; exact v.1.1.2.2))
  have k := u.1.1.2.1.one (narrow good) v.1.1.2.1 (by cases b <;> exact x)
  have h := congrArg (·.part.near.isSome) (half_same (f i.1.1).1.taken.1 (f j.1.1).1.taken.1 b k.1 (by cases b <;> exact k.2.2.1) (by cases b <;> exact Prod.ext c (Prod.ext r t)))
  have has : (kern f i.1.1).hasIndex b = (kern f j.1.1).hasIndex b := (parts _ b).2.2.1.trans (.trans (by cases b <;> exact h) (parts _ b).2.2.1.symm)
  obtain ⟨y, z⟩ := List.append_inj y (by unfold tagsBy; rw [has]; split; exacts [(i.1.2 b).1.2.trans (j.1.2 b).1.2.symm, rfl])
  exact ⟨congrArg₂ _ x z, has, y⟩
variable (ok : ∀ i, Placed (f i))
include ok
theorem formedOnce (i) : (kern f i).FormedOnce := have k := (ok i).once.2.1; ⟨fun g => by have := k.1 g; cases g <;> exact this, k.2⟩
theorem alike : Guarded.Alike (system f) (fun q => (mode f q.1.1, q.2.1)) (fun q => Final.Proof.wide (f q.1.1)) more (Known f) := by
  have a := Keyed.Brought.alike (ok · |>.toSeated)
  refine ⟨fun q => a.wider (q.1.1, q.2), fun q σ k e l K good s => ?_, fun i j σ b l K good u v e => ?_, fun i j σ b K good u v => ?_, fun i j σ K good u v x y z => ?_⟩
  · rintro ⟨r, c⟩ known
    have x := fronts (system f) (fun q => (mode f q.1.1, q.2.1)) (fun q => Final.Proof.wide (f q.1.1)) q σ
    have x' := fronts (Keyed.Brought.system f) (fun q => (mode f q.1, q.2.1)) (fun q => Final.Proof.wide (f q.1)) (q.1.1, q.2) σ
    rcases k with _ | ⟨b, _ | w⟩ <;> dsimp only at c x x'
    · rw [x.1.1, x.1.2] at c; exact ⟨a.early (q.1.1, q.2) σ none e l K good s ⟨r, by dsimp only; rw [x'.1.1, x'.1.2]; exact ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, nofun⟩⟩ known.1, nofun⟩
    · rw [(x.2 b).1] at c; exact ⟨a.early (q.1.1, q.2) σ _ e l K good s ⟨r, by dsimp only; rw [(x'.2 b).1]; cases b <;> exact c⟩ known.1, nofun⟩
    rw [(x.2 b).2, stack_eq] at c
    obtain ⟨y, d⟩ := e
    have top : (firstInput (label (some (b, some w))) ((side f q.1.1 b).bound ++ (kern f q.1.1).tagsBy q.1.2 b ++ (side f q.1.1 b).frame ++ r), d) ∈ (y, d) :: l := by
      rw [← (parts q.1.1 b).2.1.1, ← (parts q.1.1 b).2.1.2, ← show y = _ from c.2.1]; exact .head _
    have k := Tie.Known.tagged (narrow good) s (f q.1.1).1.taken.2.1 c.1 top known.1.1
    exact ⟨⟨k, nofun⟩, by rintro _ _ ⟨⟩; exact (Tie.Sees.early (narrow good) s ((ok _).brief b) (known.2 _ _ rfl)).1 k.2.1⟩
  · obtain ⟨x, -, y⟩ := cutOnce good u v (by cases b <;> exact e)
    have q := a.once (i.1.1, i.2) (j.1.1, j.2) σ b l K good u.1 v.1 (by rw [← (parts _ b).2.1.1, ← (parts _ b).2.1.2, ← (parts _ b).2.1.1, ← (parts _ b).2.1.2] at x; cases b <;> exact x)
    have t := q.texts; simp only [Prod.mk.injEq] at t
    have half (q : Seat I) : half (system f) q σ b = (half (Keyed.Brought.system f) (q.1.1, q.2) σ b).tagged ((kern f q.1.1).tagsBy q.1.2 b) := by cases b <;> rfl
    rw [half, half, y]
    exact ⟨q.1, by simp only [Prod.mk.injEq]; exact ⟨t.1, t.2.1, t.2.2.1, congrArg (· ++ _) t.2.2.2.1, t.2.2.2.2⟩, q.3, q.4, q.5⟩
  · have := a.point (i.1.1, i.2) (j.1.1, j.2) σ b K good u.1 v.1; cases b <;> exact this
  · have q := a.batch (i.1.1, i.2) (j.1.1, j.2) σ K good u.1 v.1 x y z; exact ⟨q.1, q.2, q.3, q.4, q.5, q.6⟩
theorem batchStamps : Stamps (system f) (fun q => (mode f q.1.1, q.2.1)) (fun q => stamp f (q.1.1, q.2)) (fun q => Knows f (q.1.1, q.2)) more (Known f) := by
  have s := Keyed.Brought.stamps (ok · |>.toSeated)
  have F (q : Seat I) : (system f q).Formed := tagF ((formed (ok · |>.toSeated) q.1.1).onceTagged _) _
  have rows (q : Seat I) σ : (strungAt (system f) q σ).trueRows (mode f q.1.1, q.2.1) = (strungAt (Keyed.Brought.system f) (q.1.1, q.2) σ).trueRows (mode f q.1.1, q.2.1) := by
    unfold strungAt system Keyed.Brought.system taggedBy; generalize kern f q.1.1 = S, mode f q.1.1 = m; rfl
  refine ⟨fun q => ⟨(F q).free, (F q).none⟩, fun q t m => ⟨F q, (s.formed (q.1.1, q.2) t m).2⟩, fun q H a => s.knows _ H a.1, fun q => s.early (q.1.1, q.2),
    fun i j L good u v => s.tags (i.1.1, i.2) (j.1.1, j.2) L good u.1 v.1, fun i j L good u v t m t' m' e => ?_⟩
  have k := s.parts (i.1.1, i.2) (j.1.1, j.2) L good u v t m t' m' e
  exact ⟨k.1, fun σ => (rows i σ).trans ((k.2 σ).trans (rows j σ).symm)⟩
theorem onceStamps : OnceStamps (system f) (fun q => stamp f (q.1.1, q.2)) (fun q => Knows f (q.1.1, q.2)) (stamps f fun i => ⟨kern f i, mode f i⟩) (Sees f) more (Known f) := by
  have is := @stamped_is _ f
  refine ⟨fun q b t e => ?_, fun q b H a => a.2 _ _ rfl, fun q b t e r d L H good l s a => ?_, fun i j b l L good u v e => ?_, fun i j b b' L good u v t e t' e' x => ?_, fun i j b L good u v t e t' e' => ?_⟩
  · obtain ⟨⟨n, has⟩, rfl⟩ := is e
    rw [stack_eq, tagsBy, if_pos has]
    refine ⟨(formedOnce ok _).1 b has, System.points_tagged _ (q.1.2 b).1.2, fun l r _ => HashCore.Game.extra_mem (List.mem_append_right _ (List.mem_append_left _ ?_))⟩
    show _ ∈ Tie.spelled (firstInput _ (_ ++ (q.1.2 b).1.1 ++ _ ++ r))
    rw [← List.take_append_drop 32 (q.1.2 b).1.1, ← List.append_assoc, List.append_assoc (_ ++ _), List.append_assoc (_ ++ _), List.take_append_drop]
    exact Tie.once_id nofun ((congrArg _ (parts _ b).2.1.1).trans n) (List.length_take_of_le (by rw [(q.1.2 b).1.2]; decide))
  · obtain ⟨-, rfl⟩ := is e
    exact (Tie.Sees.early (src := (f q.1.1).1.texts) (narrow good) s ((ok _).brief b) a).2 r d l (.head _)
  · obtain ⟨-, has, y⟩ := cutOnce good u v e
    rw [stamps, stamps, if_pos ⟨long192 u, Keyed.Brought.long u.1⟩, if_pos ⟨long192 v, Keyed.Brought.long v.1⟩]; simp only [stampBy, tagsBy, ← has] at y ⊢
    split <;> rename_i h; exacts [by simpa [h] using y, rfl]
  · obtain ⟨⟨-, has⟩, rfl⟩ := is e; obtain ⟨⟨-, has'⟩, rfl⟩ := is e'
    obtain ⟨a, d⟩ := Tie.Sees.one (narrow good) u v ⟨(parts _ b).2.2.1 ▸ has, (parts _ b').2.2.1 ▸ has'⟩ x
    have yes (q : Seat I) b : ((kern f q.1.1).stack b).accepts := by have := sides (vouched (ok · |>.toSeated) q.1.1).passes; cases b; exacts [this.1, this.2]
    have p := parts (f := f) i.1.1 b; have p' := parts (f := f) j.1.1 b'
    obtain ⟨n, -, rows⟩ := once_same ⟨yes i b, yes j b'⟩ ⟨(formedOnce ok _).1 b has, (formedOnce ok _).1 b' has'⟩ ⟨p.1.1, p'.1.1⟩ ⟨p.1.2.1, p'.1.2.1⟩ ⟨p.1.2.2, p'.1.2.2⟩ a fun _ => d
    have at' (q : Seat I) b (has : (kern f q.1.1).hasIndex b) σ : (half (system f) q σ b).onceRows = ((kern f q.1.1).stack b).onceRows := by
      have u := (halfAt_once ((formedOnce ok q.1.1).onceTagged ((kern f q.1.1).tagsBy q.1.2)) (b := b) (by cases b <;> exact has) ((kern f q.1.1).index.pieces.map (σ · |>.bytes))).2
      rw [stack_tagged, ((formedOnce ok _).1 b has).rows_tagged] at u; cases b <;> exact u
    exact ⟨Prod.ext (by cases b <;> cases b' <;> exact n) (Eq.refl Word.point), fun σ => (at' i b has σ).trans (rows.trans (at' j b' has' σ).symm)⟩
  · obtain ⟨⟨-, has⟩, rfl⟩ := is e; obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e'
    exact Tie.Sees.apart (narrow good) u ((parts _ b).2.2.1 ▸ has) v
theorem kin (i) : OnceKin (fun _ : Unit => kern f i) (fun _ => (f i).1.indexFrame) (fun _ => frames f i) fun b => ((kern f i).stack b).bound.length := by
  have k := (ok i).once.2.2
  have has b : (kern f i).hasIndex b = (f i).1.files.kernel.hasIndex b := by cases b <;> rfl
  refine ⟨fun _ => formedOnce ok i, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ b b' u v e => ?_, fun _ _ b u => k.2 b (has b ▸ u)⟩
  cases b <;> cases b'; exacts [⟨rfl, rfl⟩, absurd e (k.1 (Bool.rec (has _ ▸ u) (has _ ▸ v))), absurd e.symm (k.1 (Bool.rec (has _ ▸ v) (has _ ▸ u))), ⟨rfl, rfl⟩]
variable {P : I → Σ S : Guarded p128, S.Mode} (is : P = fun i => ⟨(f i).1.kernel, (f i).2⟩)
include is
/-- **One family, for any files, tags and seals.** -/
theorem roster : Roster (member f P) (up (1 / 2 ^ 128)) (up (perCheck + 3 / 2 ^ 140)) Fine more (Known f) := by
  subst is; have ok' := (ok · |>.toSeated)
  have G (q : Seat I) : (taggedBy (kern f) q.1).Formed := (formed ok' q.1.1).onceTagged _
  refine once_roster (S := system f) (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) (fun q => tagV (G q) _ ((vouched ok' q.1.1).onceTagged _)) (Brought.alike ok) (batchStamps ok) (onceStamps ok) (fun q σ fine B => ?_) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)
  have F := formed ok' q.1.1; have made := (of_decide_eq_true F.free).1; have F' := tagF F (f q.1.1).1.batch.length
  have told : let A := strungAt (kern f) q.1.1 σ; ∀ f' ∈ A.index.sure ++ A.index.far, f'.Says { A.toGround with Format := B } (A.batchData (mode f q.1.1)) 0 := (ok q.1.1).told σ fine B
  refine told_moved (vouched ok' q.1.1).passes F.free (fun i n => ?_) ⟨?_, ?_⟩ told
  · exact (congrFun (fed_update F.free _ (.head _) ..) i).trans (Function.update_of_ne (fun e => n (by simp [e])) ..)
  all_goals refine (make_old fun n => made _ (List.mem_append_left _ (List.mem_append_left _ n)) (by decide)).trans ?_
  exacts [(F'.none _).2, (F'.none _).1]
omit ok is in
theorem under (q : Seat I) (n : (f q.1.1).1.batch.length = 128 ∧ ∀ b, (side f q.1.1 b).bound.length = 192) :
    let N := underAll (fun _ : Unit => (P q.1.1).1) (fun _ => (P q.1.1).2) (fun _ => Final.Proof.wide (f q.1.1)) (f q.1.1).1.batch.length (fun _ => (f q.1.1).1.indexFrame) (fun _ => frames f q.1.1) (((), q.1.2), q.2)
    (member f P q).batch = N.batch ∧ (member f P q).client = N.client ∧ (member f P q).unveil = N.unveil ∧ (member f P q).opened = N.opened := by
  have e : stamps f P q = (P q.1.1).1.stampBy (frames f q.1.1) q.1.2 := funext fun b => if_pos ⟨n.2 b, n.1⟩
  unfold member underAll sealedOnce stamped; simp only [stamp, if_pos n.1, e]; exact ⟨rfl, rfl, rfl, rfl⟩
/-- The member for a proof's bytes. -/
def seat (P : I → Σ S : Guarded p128, S.Mode) (i : I) (tag : Tag) (sealed : Bytes) : Seat I := ((i, ((P i).1.unpacked sealed).1), tag, ((P i).1.unpacked sealed).2)
/-- Its checks are those under the keys. -/
theorem checked (U proof i tag sealed files links) (n : (f i).1.batch.length = 128 ∧ ∀ b, (side f i b).bound.length = 192) (h) : let M := member f P (seat P i tag sealed); let X := (P i).1.outer (frames f i) (f i).1.batch.length (f i).1.indexFrame U proof
    (∀ c p o, Check.at h (M.client c p o (files, links)) = Check.at h (X.check false c p o (((P i).2, tag), sealed, files, links))) ∧
    (∀ cs y, (M.unveil cs (files, links) y).evaluate h = fun slot => (Check.at h (X.read cs (((P i).2, tag), sealed, { files with client := [] }, links) y)).bind (·.lookup slot)) ∧
    ∀ cs y, Check.at h (M.opened cs (files, links) y) = Check.at h (X.readSome cs (((P i).2, tag), sealed, { files with client := [] }, links) y) := by
  have e := under (P := P) (seat P i tag sealed) n
  intro M X; rw [e.2.1, e.2.2.1, e.2.2.2]; subst is
  have F := fun _ : Unit => formed (ok · |>.toSeated) i
  have k := underAll_checks (m := fun _ => mode f i) (wide := fun _ => Final.Proof.wide (f i)) (front := (f i).1.batch.length) U proof F (kin ok i) h () tag sealed files links
  refine ⟨k.1, k.2, fun cs y => ?_⟩
  rw [AnyFiles.Member.opened, Check.at_bind, ← AnyFiles.Member.batch_client, Paths.Outer.readSome, Check.at_bind]
  exact congrArg (Option.bind · _) (underAll_batch (m := fun _ => mode f i) (wide := fun _ => Final.Proof.wide (f i)) (front := (f i).1.batch.length) U proof F (kin ok i) h () tag sealed cs _ links)
theorem brief (q c files links) : Few ((member f P q).batch c files links) Proof.asked Any := by
  subst is; have ok' := (ok · |>.toSeated)
  have G : (system f q).Formed := tagF ((formed ok' q.1.1).onceTagged _) _
  have V : (system f q).Vouched (1 / 2 ^ 128) perCheck := tagV ((formed ok' q.1.1).onceTagged _) _ ((vouched ok' q.1.1).onceTagged _)
  by_cases n : (f q.1.1).1.batch.length = 128; swap
  · have e : (member f (fun i => ⟨(f i).1.kernel, (f i).2⟩) q).batch = (Guarded.member (system f) (fun q => (mode f q.1.1, q.2.1)) (fun q => Final.Proof.wide (f q.1.1)) q).batch := by
      unfold member sealedOnce stamped roundsBy; simp only [stamp, stamps, n, and_false, if_false]; rfl
    rw [e]; exact few_le (Final.Proof.brief V.passes (ok _).vouched.2 (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) (mode f q.1.1, q.2.1) c files links) (by norm_num)
  have k := sealedOnce_brief (A := system f) (m := fun q => (mode f q.1.1, q.2.1)) (wide := fun q => Final.Proof.wide (f q.1.1)) (z := fun q => stamp f (q.1.1, q.2)) (Knows := fun q => Knows f (q.1.1, q.2))
    (y := stamps f fun i => ⟨kern f i, mode f i⟩) (Sees := Sees f) (i := q) V.passes (fun _ _ => G) (Option.isSome_iff_exists.2 ⟨_, if_pos n⟩) fun b t e => stack_eq q b ▸ ((formedOnce ok _).1 b (stamped_is e).1.2).tagged _
  exact few_le (k.few c files links) (by have : (system f q).calls ≤ 2 ^ 48 := (ok _).vouched.2; unfold Proof.asked; omega)
omit ok is
theorem extractors (q) : let M := member f P q; let N := Guarded.member (P · |>.1) (P · |>.2) (fun i => Final.Proof.wide (f i)) q.1.1
    M.model.extractor M.extract = N.model.extractor N.extract ∧ M.guard.extractor M.extract' = N.guard.extractor N.extract' := ⟨rfl, rfl⟩
theorem lengths {src T laid text whole model h} (yes : (Tie.onceTie src T laid text whole model).evaluate h = true) : T.describe.length = 128 ∧ ∀ b, (Tie.halfAt T b).bound.length = 192 := by
  simp only [Tie.onceTie, Tie.tie, evaluate_bind, evaluate_pure, Bool.and_eq_true, decide_eq_true_eq, List.range, List.range.loop, List.map_cons, List.cons.injEq] at yes
  exact ⟨yes.1.2.1.2.2.1, Bool.rec yes.1.2.1.1 yes.1.2.1.2.1⟩
theorem opens {q : Seat I} {part statement model h H} (a : Logged h H (Compiler.asks h (Tie.onceTie (f q.1.1).1.texts (f q.1.1).1.files.schedules (f q.1.1).1.files.layout part statement model)))
    (b : (Tie.onceTie (f q.1.1).1.texts (f q.1.1).1.files.schedules (f q.1.1).1.files.layout part statement model).evaluate h = true) (k) : Known f q k H :=
  have o := Tie.onceOpens a b; have d := Tie.deepOpens o.1.1 o.1.2; ⟨⟨d.1.1 k, fun _ => d.2⟩, fun g _ _ => o.2 g⟩
abbrev Stool := Σ x : Brings, x.1.files.Places
def chair (i : Stool) : Chair := ⟨sourced i.1.1, i.2⟩
@[reducible] def program (i : Stool) : Σ S : Guarded p128, S.Mode := ⟨i.1.1.files.kernel, i.2⟩
theorem briefOf (x : Picked) (g) : Tie.Brief (Tie.halfAt x.files.schedules g) := by have := Tie.brief_of (tied_once x.named g); cases g <;> exact this
theorem placed (i : Stool) : Placed (chair i) := ⟨seated ⟨⟨i.1.1, i.1.2.1.1, i.1.2.2⟩, i.2⟩, i.1.2.1, briefOf i.1.1⟩
theorem tie_few (x : Picked) : Few (tie x) 138 Any := Tie.onceTie_few ((taken x).2.1 2 (by decide)) (tied_few x.named :) (briefOf x)
theorem opensAt (q : Seat Stool) (h H) (a : Logged h H (Compiler.asks h (tie q.1.1.1.1))) (b : (tie q.1.1.1.1).evaluate h = true) (k) : Known chair q k H :=
  have o := Tie.onceOpens a b; have d := Tie.deepOpens o.1.1 o.1.2; ⟨⟨d.1.1 k, fun _ => d.2⟩, fun g _ _ => o.2 g⟩
theorem extracted (q : Seat Stool) {c log} : let M := member chair program q; (∀ {w}, w ∈ M.model.extractor M.extract c log → w ∈ q.1.1.1.1.files.extractor c log) ∧
    (∀ {s}, s ∈ M.guard.extractor M.extract' c log → s ∈ q.1.1.1.1.files.safeguardExtractor c log) ∧ ∀ {w p o}, M.claim w p o → q.1.1.1.1.files.ValidOutput w p o :=
  have k := extractors (f := chair) (P := program) q
  ⟨fun a => (congrFun₂ k.1 c log).symm.trans a, fun a => (congrFun₂ k.2 c log).symm.trans a, (Final.Proof.renamed q.1.1.1.1).2 _ q.1.1.2 _ _⟩
theorem summed {q n a : ℕ} (few : a ≤ 2 ^ 49) : q * up (1 / 2 ^ 128) + n * ((138 : ℕ) * up (1 / 2 ^ 128) + (4 * up (1 / 2 ^ 128) + up (perCheck + 3 / 2 ^ 140) + 3 * (1 / 2 ^ 256))) + setupError + collisionErrorAt (10 + 43) (q + n * a) + 1 / 2 ^ 250 ≤
    Keyed.errorForAnyFiles q n := by
  rw [Keyed.errorForAnyFiles, add_right_comm _ (1 / 2 ^ 250), add_right_comm _ (4 * _), div_eq_mul_one_div (n : ℝ≥0∞)]
  gcongr ?_ + _ * ?_ + _ + ?_ + _
  · simp [up, div_eq_mul_inv]
  · exact le_of_eq_of_le (by simp [up, div_eq_mul_inv]) ((up_mono (show (138 / 2 ^ 128 + (4 / 2 ^ 128 + (perCheck + 3 / 2 ^ 140) + 3 / 2 ^ 256) : ℚ≥0) ≤ 1 / 2 ^ 119 by rw [← NNRat.cast_le (K := ℚ)]; norm_num)).trans_eq (by simp [up]))
  · rw [← FlashProve.Final.collisionAsForOneProof (le_refl 5), collisionErrorAt, collisionErrorAt, ← mul_div_assoc, ← mul_assoc]; gcongr; norm_num
theorem found {x : Picked} {c log} : (∀ {w}, Told more (tie x) x.frame c log → w ∈ x.files.extractor c log → w ∈ x.weights c log) ∧
    ∀ {s}, Told more (tie x) x.safeguardFrame c log → s ∈ x.files.safeguardExtractor c log → s ∈ x.safeguard c log :=
  ⟨fun t a => (if_pos (Tie.onceUnder (g := false) (told t))).trans a, fun t a => (if_pos (Tie.onceUnder (g := true) (told t))).trans a⟩
theorem narrowed (x) : (more x).length ≤ 43 := (List.length_append ..).trans_le (Nat.add_le_add (Tie.spelled_few x) le_rfl)
def who (π : bitCheckOfAnyFiles.ClientFiles) : Seat Stool := seat program ⟨π.1, π.2.1.1⟩ π.2.1.2 π.2.2.1
theorem checkedAt (π : bitCheckOfAnyFiles.ClientFiles) {h} (t : (tie π.1).evaluate h = true) : let M := member chair program (who π); let X := π.1.1.files.outer
    (∀ c p o, Check.at h (M.client c p o π.2.2.2) = Check.at h (X.check false c p o π.2)) ∧
    (∀ cs y, (M.unveil cs π.2.2.2 y).evaluate h = fun slot => (Check.at h (X.read cs (π.2.1, π.2.2.1, { π.2.2.2.1 with client := [] }, π.2.2.2.2) y)).bind (·.lookup slot)) ∧
    ∀ cs y, Check.at h (M.opened cs π.2.2.2 y) = Check.at h (X.readSome cs (π.2.1, π.2.2.1, { π.2.2.2.1 with client := [] }, π.2.2.2.2) y) :=
  checked placed rfl π.1.1.files.kernel.bareKinds id ⟨π.1, π.2.1.1⟩ π.2.1.2 π.2.2.1 π.2.2.2.1 π.2.2.2.2 (lengths t) h
end Brought
/-- With its own bytes a setup that the program reads, and whose steps pass klv seal's tests, is among these files, and its tie holds under BLAKE2b. -/
theorem anyFiles_atTheProgram (setup : Setup) {pin texts statement tokens} (read : setup.Read pin texts statement tokens) (formed : setup.FormedOnce ∧ setup.Unlisted) :
    ∃ picked : Brings, picked.1.files = setup.toPublicFiles ∧ picked.1.statement = statement ∧ (picked.1.setup = setup ∧ picked.1.texts = texts) ∧ (tie picked).evaluate blake2b = true := by
  let T := setup.schedules; have k := Final.Proof.naming read
  exact ⟨⟨⟨setup, texts, _, ⟨_, _, read⟩, T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, T.describe, T.states, T.indexFrame, none⟩, formed⟩, rfl, rfl, ⟨rfl, rfl⟩,
    Tie.onceTie_blake (Tie.tie_blake (Final.Proof.first read) (Final.Proof.tie setup) read.named k.1.1 k.1.2 k.2 (Final.Proof.weighing read) Tie.index_blake) read.named⟩
end
end KL.Final.Once
