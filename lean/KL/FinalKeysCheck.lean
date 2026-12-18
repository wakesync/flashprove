-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeysCheck.lean: klr copy's yes gives the premises for one copy of the weights under the safeguards of several kits. -/
import KL.FinalKeysKeyedLateLinked
import KL.FinalKeysKeyedLate
import KL.FinalKeyedAny
import KL.FinalKeptFormed
namespace KL.Klp.Rooms
open KL.Main KL.Klv KL.Bridge
theorem room_copy {proofs once batch plans first text tokens pin src T laid x X F} (texts : papers src = .ok (T, true) ∧ laidBy (laidOf src) = laid) (told : ∀ y ∈ settings T laid text tokens, y.map (·.1) = F)
    (run : room proofs once batch plans first text tokens pin src = some x) (planned : plans.map wide = some X) : x.copy = copyOf T laid F ∧ x.opens = Scrolls.opens T.pair ∧ x.reads = Scrolls.reads T.pair := by
  simp only [room, pinned, texts.1, texts.2, planned, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at run
  obtain ⟨-, y, z, _, -, -, _, d, rfl⟩ := run; rw [told y z] at d ⊢
  rw [← Option.some.inj (Option.ite_none_right_eq_some.1 d).2]; exact ⟨rfl, rfl, congrArg (max _) (Nat.max_zero _).symm⟩
end KL.Klp.Rooms
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Ends KL.Klp.Rooms FlashProve FlashProve.Compiler VerifiableInference
/-- Under one reading of the weights, a kit's weights are weights of the other. The second premise isn't used. -/
theorem carriedAlike (setup other : Setup) (read : reading setup.schedules setup.layout false = reading other.schedules other.layout false)
    (_ : (copyOf setup.schedules setup.layout (setup.further.map (·.1))).2 = (copyOf other.schedules other.layout (other.further.map (·.1))).2) (w : setup.Weights) : ∃ v : other.Weights, v.1 = w.1 := by
  have k := Proof.format_read read; have y := w.plain.2
  exact ⟨Proof.loose other ⟨w.1, k.2 ▸ y.1, (congrFun k.1 w.1).mp y.2⟩ fun _ _ => rfl, rfl⟩
namespace Sets
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} {sets : ∀ kit, Rooms (kinds kit)}
/-- Frame and first bytes fix the side of the weights and its matrices; no other collision is ruled out than in Kept. -/
theorem Kept.oneHalf (kept : Kept sets) (kit) : let T kit := ((sets kit).files 0).schedules
    (T kit).model.bound = (T 0).model.bound → (T kit).model.frame = (T 0).model.frame → (T kit).model = (T 0).model ∧ drawnKinds (T kit).kinds (Bridge.movesOf (T 0).model) = drawnKinds (T 0).kinds (Bridge.movesOf (T 0).model) := by
  intro T bound frame
  obtain ⟨texts, read, apart⟩ := kept; choose _ _ _ read using read
  let f (i) : Final.Proof.Sourced := let a := read i 0
    ⟨(sets i).setup 0, texts i 0, ((sets i).setup 0).meaning, ⟨a.read.1, Final.Proof.first a, a.kind⟩, Final.Proof.unfed _, (T i).model.frame, (T i).guard.frame, (T i).model.bound, (T i).guard.bound, (T i).describe, (T i).states, (T i).indexFrame, none⟩
  let all := (List.finRange _).flatMap fun i => Tie.digested (texts i 0) (T i) ((sets i).files 0).layout
  have known i := Tie.known (H := all.map fun x => (x, HashCore.Game.fn blake2b x)) (Final.Proof.first (read i 0)) (Final.Proof.tie ((sets i).setup 0)) (read i 0).named
    (fun x u => List.mem_map_of_mem (List.mem_flatMap.2 ⟨i, List.mem_finRange _, u⟩)) (some (false, some false))
  have k := Final.Proof.oneHalf (i := f 0) (j := f kit) (fun x y d u v => ?_) (known 0) (known kit) (congrArg₂ (· ++ ·) bound.symm frame.symm)
  · exact ⟨k.1.symm, k.2.symm⟩
  obtain ⟨_, a, ⟨⟩⟩ := List.mem_map.1 u; obtain ⟨_, b, e⟩ := List.mem_map.1 v; obtain ⟨rfl, z⟩ := Prod.mk.inj e
  simp only [all, List.mem_flatMap, List.mem_finRange, true_and] at a b
  exact apart (a.imp fun _ m => ⟨0, m⟩) (b.imp fun _ m => ⟨0, m⟩) (by rw [← Tie.hex_blake, ← Tie.hex_blake, evaluate_hash', evaluate_hash', z])
variable (kept : Kept sets) {plans : ∀ kit, (sets kit).Room → Option Scrolls} {first : ∀ kit, (sets kit).Room → Bool} {lines : ∀ kit, (sets kit).Room → Klp.Rooms.Line}
  (lined : ∀ kit room, ((sets kit).setup room).Lined (plans kit room) (first kit room) (lines kit room)) (fit : ∀ kit, Klp.Rooms.alike (List.ofFn (lines kit)) ∧ Klp.Rooms.fit (List.ofFn (lines kit)))
  {batches links : ℕ} (yes : oneCopy (List.ofFn (lines · 0)) batches links)
include lined fit
theorem Proof.line (kit) : let T := ((sets kit).files 0).schedules; let x := lines kit 0; ∃ X : Scrolls, (plans kit 0).map Klp.Rooms.wide = .some X ∧
    ((∀ c, x.side c = stack T X c) ∧ x.serves = X.serves T.pair ∧ x.links = X.spare T.pair / Scrolls.reads T.pair) ∧
    x.copy = copyOf T ((sets kit).files 0).layout (((sets kit).further 0).map (·.1)) ∧ x.opens = Scrolls.opens T.pair ∧ x.reads = Scrolls.reads T.pair := by
  choose _ _ _ _ read runs using lined kit
  obtain ⟨X, a, -⟩ := (roster_eq (fun i => (read i).read) (fun i => Final.Proof.settled (read i)) runs (fit kit).1 fun i _ => congrArg write (Final.Proof.alike_iff.1 ⟨(sets kit).alike i, (sets kit).settings i⟩)).2 (fit kit).2
  exact ⟨X 0, a 0, room_side _ _ _ _ _ _ _ _ _ (read 0).read (runs 0) (a 0), room_copy (read 0).read (Final.Proof.settled (read 0)) (runs 0) (a 0)⟩
include kept yes
/-- **Behind klv's keep of each room, klr's yeses on each kit and klr copy**, the kits can stand on one copy. No other collision is ruled out than in Kept. -/
theorem oneCopy_ofLines : OneCopy sets := by
  choose X _ side copy _ using Proof.line lined fit
  obtain ⟨-, each⟩ := of_decide_eq_true yes
  simp only [List.forall_mem_ofFn_iff] at each
  have same kit := (copy kit).symm.trans (((each 0).2 kit).1.1.trans (copy 0))
  have frame kit : ((sets kit).files 0).schedules.model.frame = ((sets 0).files 0).schedules.model.frame :=
    congrArg (·.1.2.2.2) ((congrArg (·.form) ((side kit).1 false)).symm.trans (((each 0).2 kit).1.2.trans (congrArg (·.form) ((side 0).1 false))))
  have apart : let text kit := let files := (sets kit).files 0; reading files.schedules files.layout false; ∀ kit, hexDigest (text 0) = hexDigest (text kit) → text 0 = text kit :=
    let ⟨_, _, apart⟩ := kept; fun i => apart ⟨0, 0, List.mem_append_right _ (.head _)⟩ ⟨i, 0, List.mem_append_right _ (.head _)⟩
  have one : OneFrame sets := ⟨frame, apart, fun i j => carriedAlike ((sets i).setup 0) ((sets j).setup 0) (Proof.reading frame apart i j) (congrArg (·.2) ((same i).trans (same j).symm))⟩
  have half kit := kept.oneHalf kit (congrArg (·.1) (same kit)) (frame kit)
  exact ⟨⟨one, fun kit => (same_iff one kit 0).2 (congrArg (·.2.1) (same kit))⟩, (half · |>.1), (half · |>.2), fun kit => Final.Proof.unfed ((sets kit).setup 0),
    fun kit => (congrArg (·.form.2.reads) ((side kit).1 true)).symm.trans (each kit).1.1⟩
omit kept in
/-- Any keeper on the checked plans has room for the printed numbers. -/
theorem Keeper.hasRoom (keeper : Keeper sets) (planned : ∀ kit, (plans kit 0).map Klp.Rooms.wide = some ((keeper.staff kit).plans 0)) : keeper.Serves batches ∧ keeper.Renews ⟨links, batches⟩ := by
  choose X a side _ opens reads using Proof.line lined fit
  obtain rfl : X = fun kit => (keeper.staff kit).plans 0 := funext fun kit => Option.some.inj ((a kit).symm.trans (planned kit))
  obtain ⟨few, each⟩ := of_decide_eq_true yes
  simp only [List.forall_mem_ofFn_iff, List.length_ofFn, opens, reads, fun kit => (side kit).2] at few each
  have most {f : Fin (last + 1) → ℕ} {n b} (k : ∀ i, f i * n ≤ b) : Finset.univ.sup f * n ≤ b := let ⟨i, _, e⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty f; e ▸ k i
  have room kit : keeper.opens * batches ≤ _ := most fun i => ((each kit).2 i).2.1
  exact ⟨⟨few, (le_min_iff.1 (each 0).1.2.1).2, room⟩, few, fun kit => ⟨room kit, (Nat.mul_comm ..).trans_le (most fun i => (Nat.mul_comm ..).trans_le (((each kit).2 i).2.2.trans (Nat.div_mul_le_self ..)))⟩⟩
/-- **The holder.** With weights there is one on the checked plans, with any end tokens, which serves and renews within the printed numbers: the premises of 4 and 5 in KL/FinalKeysMany, FinalKeysLinked, FinalKeysLate and FinalKeysLateLinked.
With klv seal on each room, the kits have the form for the batch's seal; for all seals see copyChecker_formedOnce. -/
theorem copyChecker_givesKeeper (weights : ((sets 0).setup 0).Unfixed 0 ∨ Nonempty (sets 0).Weights) (endTokens : Fin (last + 1) → ClientRequest → List Token) : Nonempty (Weights sets) ∧
    (∃ keeper : Keeper sets, (∀ kit, (∀ room, (plans kit room).map Klp.Rooms.wide = some ((keeper.staff kit).plans room)) ∧ (keeper.staff kit).first = first kit ∧ (keeper.staff kit).endTokens = endTokens kit) ∧
      keeper.Serves batches ∧ keeper.Renews ⟨links, batches⟩) ∧
    ((∀ kit room, ∃ build, ((sets kit).setup room).SealedAs build) → AllFormed sets ∧ ∀ kit, (sets kit).Formed) := by
  have one := oneCopy_ofLines kept lined fit yes
  obtain ⟨s, -⟩ := (roomsChecker_givesStaff (sets 0) (lined 0) (fit 0)).1 weights fun _ => []
  obtain ⟨w, -⟩ := one.one.spread 0 s.tables.model.blank
  choose staff a _ using fun kit => (roomsChecker_givesStaff (sets kit) (lined kit) (fit kit)).1 (.inr ⟨w.1 kit⟩) (endTokens kit)
  obtain ⟨keeper, b, -⟩ := one.nothingIsEmpty staff
  refine ⟨⟨w⟩, ⟨keeper, fun kit => ⟨(b kit).1 ▸ (a kit).1, (b kit).2.1.trans (a kit).2.1, (b kit).2.2.trans (a kit).2.2⟩, keeper.hasRoom lined fit yes fun kit => (b kit).1 ▸ (a kit).1 0⟩, fun sealed => ?_⟩
  have all := kept.formed sealed; have k := Keyed.Proof.kin kept all
  exact ⟨all, fun kit room => ⟨(all kit room).1, k.front ⟨kit, room⟩ ⟨kit, 0⟩, fun other e => ((all kit room).2 kit other e).2⟩⟩
end Sets
end KL.Final
