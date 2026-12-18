-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysRooms.lean: a staff whose safeguard rows read neither the string nor the weights; one vector of weights at which all kits prove empty batches. -/
import KL.RoomsFit
import KL.SetsSystem
noncomputable section
namespace KL
theorem Spun.shaped_deaf {p} [Big p] {S : Spun p} (reads : S.index.reads = []) {s s' rows} (h : (S.at s).Shaped rows) : (S.at s').Shaped rows := ⟨h.1, fun c m => (c.holds_congr fun i a => by
  obtain rfl : i = wts := by_contra fun e => List.eq_nil_iff_forall_not_mem.1 reads i (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, m, a⟩, decide_eq_true e⟩)
  simp only [Function.update_self]).1 (h.2 c m)⟩
theorem Guarded.Met.moved {p} [Big p] {S : Guarded p} {H V V' x m l} (met : S.Met H V x m l) (b : V.model.branch x.1 = V'.model.branch x.1) (t : V.batch m x (System.texts l) = V'.batch m x (System.texts l)) (v : V.verdict m x = V'.verdict m x) : S.Met H V' x m l := by
  simp only [Guarded.Met, Guarded.tables, Guarded.verdictAt, b, t, v] at met; exact met
theorem Spun.deafened {p} [Big p] {S : Spun p} {H} {W : S.Witnesses} (reads : S.index.reads = []) (meets : S.Meets H W) {claims} (held : ∀ x, S.Keeps [] (W.load [] x).2.1 claims) (verdict : S.Mode → S.Secrets → Texts → ℕ → ℕ)
    (able : ∀ m s (x : S.Secrets) (r : (S.at s).safe.Weights), clip S.toPair.bare r.1 = x.2.1 → S.Keeps s r.1 claims → ∃ V : (S.at s).Witnesses, (S.at s).Met H V (x.1, r) m [] ∧ V.model.branch x.1 = W.model.branch x.1 ∧ V.verdict m (x.1, r) = verdict m x) :
    ∃ V : S.Witnesses, S.Meets H V ∧ (∀ s x, (V.load s x).2.1 = (V.load [] (V.model.blank, x.2)).2.1) ∧ V.model = W.model ∧ V.safe = W.safe ∧ V.blank = W.blank := by
  have carries s (x : S.Secrets) : (S.at s).Shaped (W.load [] (W.model.blank, x.2)).2.1 := Spun.shaped_deaf reads (W.carries [] (W.model.blank, x.2))
  choose V met z v using fun m s (x : S.Secrets) => able m s x ⟨_, clip_clip _ _, carries s x⟩ (Guarded.bare_full x.2 _) fun σ a _ => held _ σ a fun i y => absurd (reads ▸ y) List.not_mem_nil
  exact ⟨⟨W.model, W.safe, fun _ x => W.index [] (W.model.blank, x.2), carries, W.blank, fun s m x => (V m s x).batch m _, fun _ _ => False, verdict⟩,
    ⟨meets.1, meets.2.1, fun s x m l a => by obtain rfl := a.resolve_left id; exact (met m s x).moved (z m s x) rfl (v m s x)⟩, fun _ _ => rfl, rfl, rfl, rfl⟩
end KL
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped Classical
theorem PublicFiles.idle {f : PublicFiles} (m : f.Places) : f.Admitted m [] := by
  obtain ⟨_, _, _ | _⟩ := f <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun; unfold Says.Further.placed roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]
namespace Rooms
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (staff : rooms.Staff)
/-- The rows of the second word follow from the safeguard alone. -/
def Staff.Deaf : Prop := ∀ s x, (staff.tables.load s x).2.1 = (staff.tables.load [] (staff.tables.model.blank, x.2)).2.1
theorem Proof.index_at (rooms : Rooms kinds) : (rooms.files 0).schedules.index = (rooms.setup 0).kernel.index := rfl
/-- **Where the index reads no public leaf, every staff gives a deaf one**, with the same plans, fill, tokens, places, and one-time tables. -/
theorem Staff.deafened (reads : (rooms.files 0).schedules.index.reads = []) :
    ∃ tables meets, Staff.Deaf { staff with tables, meets } ∧ tables.model = staff.tables.model ∧ tables.safe = staff.tables.safe ∧ tables.blank = staff.tables.blank := by
  obtain ⟨total, each⟩ := Proof.sizes staff.accepted; obtain ⟨one, hon, fill⟩ := Proof.parts (each 0).2; let W := staff.tables; let S := (rooms.setup 0).kernel
  obtain ⟨m₀⟩ := (Final.Proof.facts (rooms.setup 0)).2.1
  have zero (x) : W.model.branch x = 0 := Nat.lt_one_iff.1 ((staff.meets.1 x).1.trans_eq ((List.length_map _).trans one))
  have lt : 0 < (rooms.files 0).schedules.part.rules.length := ((of_decide_eq_true (honest_plain (S := S) hon rfl rfl rfl).1.1).2.1.symm.trans one).symm ▸ one_pos
  have held x : S.Keeps [] (W.load [] x).2.1 (((staff.plans 0).fills.getD 0 {}).held S.toPair) := by
    have held := Spun.keeps_of_met (S := S) (Proof.vouched 0).passes (Proof.vouched 0).granted fill ((zero _).trans_lt lt) (staff.meets.2.2 [] x m₀ [] (.inr rfl))
    rwa [show (W.at [] x).model.branch (W.load [] x).1 = 0 from zero _] at held
  obtain ⟨V, a, b⟩ := Spun.deafened (S := S) (Proof.index_at rooms ▸ reads) staff.meets held (fun m x texts slot => (rooms.setup 0).shownAt slot ((rooms.setup 0).wholeVerdict m x.1 x.2 texts slot)) fun m s x r e k =>
    let ⟨V, met, z, u⟩ := (Proof.able (each 0).2 (rooms.accepted 0)).2 m [] (PublicFiles.idle m) s x.1 r (W.safe s) (.inl (absurd · total)) k
    ⟨V, met, z.trans (zero _).symm, u x.1 x.2 rfl e.symm⟩
  exact ⟨V, a, b⟩
end Rooms
/-- As Proof.hushed of KL/TwinQuiet. -/
theorem Proof.hushed_read {T T' : Papers} {laid laid'} (read : reading T laid false = reading T' laid' false) (w : List ℕ → ZMod p128) (some : ∃ x, laid'.lineup.hushed x) (q : laid.lineup.hushed (laid.at .weight w w)) : laid'.lineup.hushed (laid'.at .weight w w) := by
  obtain ⟨⟨-, -, -, -, o, b⟩, u⟩ := Layout.bytes_apart read
  simp only [Bool.false_eq_true, if_false] at o b u
  rw [Layout.at, tensors_only o, Layout.branch, b trivial] at q
  obtain ⟨_, y⟩ := some; replace u := Lineup.bytes_inj (drawing_inj u).1
  revert q y u; cases laid.lineup <;> cases laid'.lineup <;> intro q y u <;> first | exact False.elim q | exact False.elim y | skip
  injection u with e; subst e; exact q
namespace Sets
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)} (one : OneModel sets) (staff : ∀ kit, (sets kit).Staff)
include one
theorem OneModel.read (kit) : reading ((sets 0).files 0).schedules ((sets 0).files 0).layout false = reading ((sets kit).files 0).schedules ((sets kit).files 0).layout false :=
  one.noCollision kit (tied_eq (Proof.tie ((sets 0).setup 0)) (Proof.tie ((sets kit).setup 0)) false (one.frame kit).symm)
theorem OneModel.spread (j) (w : (sets j).Weights) : ∃ all : Weights sets, ∀ i, (all.1 i).1 = w.1 := by
  choose all e using fun i => one.format j i w
  exact ⟨⟨all, fun i => (e i).trans (e 0).symm⟩, e⟩
theorem OneModel.quiet : ∃ w : Weights sets, ∀ kit room, (staff kit).first room → let Y := ((sets kit).files room).layout; Y.lineup.hushed (Y.at .weight (w.1 kit).1 (w.1 kit).1) := by
  by_cases c : ∃ j r, (staff j).first r; swap
  · obtain ⟨all, -⟩ := one.spread 0 (staff 0).tables.model.blank
    exact ⟨all, fun i r k => absurd ⟨i, r, k⟩ c⟩
  have zero i r (k : (staff i).first r) : ∃ w : (sets i).Weights, let Y := ((sets i).files 0).layout; Y.lineup.hushed (Y.at .weight w.1 w.1) := by
    obtain ⟨w, q⟩ := Rooms.Proof.quiet (staff i)
    refine ⟨w, ?_⟩; replace q := q r k; unfold Lineup.hushed at q ⊢
    rwa [Rooms.Proof.near _ r 0, ((sets i).alike r).layout] at q
  obtain ⟨j, r, k⟩ := c; obtain ⟨w, q⟩ := zero j r k; obtain ⟨all, e⟩ := one.spread j w
  refine ⟨all, fun i s k => ?_⟩
  have := Final.Proof.hushed_read ((one.read j).symm.trans (one.read i)) w.1 (let ⟨_, y⟩ := zero i s k; ⟨_, y⟩) q
  unfold Lineup.hushed at this ⊢; dsimp only
  rwa [Rooms.Proof.near _ s 0, ((sets i).alike s).layout, e i]
/-- **At one vector of weights every program of every kit has tables** for what its room admits, the empty batch too, beside any safeguard. -/
theorem OneModel.idle : ∃ w : Weights sets, ∀ kit s (m : (sets kit).Places) l, l = [] ∨ ((sets kit).setup m.1).Admitted m.2 l → (staff kit).troupe.Fits (w.1 kit, s) m l :=
  (one.quiet staff).imp fun _ q kit _ m l v => Rooms.Proof.fitted (staff kit) m _ l (q kit m.1) (v.elim (· ▸ PublicFiles.idle m.2) id)
end Sets
end KL.Final
