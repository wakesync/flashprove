-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A world can hold the public data of a class. -/
import Direct.BaseWorld
namespace Readable.Direct
open KL KL.Spec KL.Ends KL.Menu Reach Super.Hybrid
theorem slight_truth {n s p} {f : List ℕ → List ℕ} : Slight (n, s, fun l => KL.Mamba.truth p (f l)) := fun l _ => by simp only [KL.Mamba.truth]; split <;> simp
theorem slight_braid {n} : Slight (n, [3, 4], fun l => Super.Experts.braid (l.getD 0 0) (l.getD 1 0)) :=
  fun | [a, b], .cons x (.cons y .nil) => (by decide : ∀ a ≤ 3, ∀ b ≤ 4, |Super.Experts.braid a b| ≤ 2 ^ 126) a x b y
theorem slight_one {n k} (h : k ≤ 2 ^ 20) : Slight (n, [k], fun l => l.getD 0 0) := fun | [a], .cons _ .nil => by simp; omega
theorem slight_two {n j k} {c : ℤ} (h : j ≤ 2 ^ 20 ∧ k ≤ 63 ∧ (c = 32 ∨ c = 64)) : Slight (n, [j, k], fun l => c * l.getD 0 0 + l.getD 1 0) :=
  fun | [a, b], .cons _ (.cons _ .nil) => by rcases h.2.2 with rfl | rfl <;> simp [abs_le] <;> omega
def Slights (E : Data) : Prop := ∀ q ∈ E, q.1.kind = .data ∧ Slight q
theorem Slights.append {E G} (h : Slights E) (g : Slights G) : Slights (E ++ G) := List.forall_mem_append.2 ⟨h, g⟩
local macro "slight" : tactic => `(tactic| (simp only [Slights, List.map, List.cons_append, List.nil_append, List.forall_mem_cons]; repeat' first
  | with_reducible exact slight_bit | with_reducible exact slight_truth | with_reducible exact slight_braid | exact List.forall_mem_nil _ | constructor
  | exact slight_one (by omega) | exact slight_two (by omega)))
local macro "keys_differ" : tactic => `(tactic| (simp only [endEntries, fixedEntries, List.map_append, List.map]; decide +kernel))
attribute [local instance] Depth.reach
variable [Depth] {D : Llama.Dial} {B : Batch} {S : Model}
theorem data_parts {F : Family} {K m x} (h : K.own = false) : (F.inParts K m x).data B = F.data B := by
  simp [Family.inParts, Parts.renamed, Parts.name, Parts.key, h]
theorem plain_tiles : Slights (Menu.tileData B) := by simp only [Menu.tileData, Spec.tileData, spares]; split_ifs <;> slight
omit [Depth] in
theorem plain_numbers : Slights (Sized.numbers ++ ExpertRules.data) :=
  .append (List.forall_mem_singleton.2 ⟨rfl, slight_one (k := 511) (by omega)⟩) (by unfold ExpertRules.data; slight)

/-! ## Requests in one slot -/
variable (B) in
def nearData : Data := Menu.tileData B ++ (Sized.numbers ++ ExpertRules.data ++ (Super.Hybrid.MambaRules.data B ++ Broad.data B))
theorem near_data : (body (nearby D)).data B ⊆ nearData B := by
  refine List.append_subset.2 ⟨List.subset_append_left .., fun x m => List.mem_append_right _ ?_⟩
  obtain ⟨F, k, m⟩ := List.mem_flatMap.1 m
  have : broadParts.renamed (Broad.data B) = Broad.data B := by simp [Parts.renamed, Parts.name, Parts.key, Broad.data, broadParts, Family.placing]
  have s (m : x ∈ family.data B) := (List.mem_append.1 m).imp_right (Or.inl (b := x ∈ Broad.data B))
  simp only [List.mem_append, or_assoc]
  obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl | rfl⟩ := mem_nearby.1 k
  exacts [.inl (by rwa [Menu.ints, data_parts rfl] at m), .inr (s (by rwa [Menu.super, data_parts rfl, Menu.leaner, data_parts rfl] at m)),
    .inr (.inr (.inr (this ▸ m))), .inl m, .inr (s m)]
theorem coherent_near (z : Sized S) (few : B.spans ≤ 2 ^ 15) (L) : Coherent (nearData B ++ S.data ++ B.layout L) := by
  refine (From.append (.append (from_fixed (plain_tiles.append (plain_numbers.append (.append ?_ ?_)))) (from_ends z)) (from_layout L)).coherent ?_
  · unfold Super.Hybrid.MambaRules.data KL.Mamba.data; slight
  · unfold Broad.data; slight; exact fun | [a], .cons x .nil => by simp [Broad.number, abs_le]; omega
  simp only [Menu.tileData, Spec.tileData, spares, Sized.numbers, ExpertRules.data, Super.Hybrid.MambaRules.data, KL.Mamba.data, Broad.data, Batch.layout]
  split_ifs <;> keys_differ

/-! ## Requests of several chunks -/
section
variable [Deal]
def farData : Data := Menu.tileData room ++ (Sized.numbers ++ ExpertRules.data ++ (Reach.MambaRules.small ++ Deal.data.take 8))
def farEntries : BaseEntries := fixedEntries farData ++
  [("deal/asks", fun k l => if l.getD 1 0 = Deal.asks k (l.getD 0 0) then 1 else 0), ("deal/holds", fun k l => let j := Deal.keys k (l.getD 0 0)
    if l.getD 1 0 = Deal.cardOf (Deal.request (l.getD 0 0)) j ∧ l.getD 2 0 = Deal.slotOf j then 1 else 0)]
theorem from_far (few : Deal.n ≤ 128) {x} : From farEntries ((body [Reach.ints x, Reach.super, unserved]).data room) := by
  have a : From farEntries farData := (from_fixed (plain_tiles.append (plain_numbers.append (.append ?_ ?_)))).mono (List.subset_append_left ..)
  · have part {E} (h : E ⊆ farData := by intro _ _; simp only [farData, List.mem_append]; tauto) : From farEntries E := fun q m => a q (h m)
    have deal : From farEntries Deal.data := (part (E := Deal.data.take 8)).both (List.forall_mem_flatMap.2 fun k _ => List.forall_mem_cons.2
      ⟨⟨rfl, slight_bit, _, List.mem_append_right _ (.head _), rfl⟩, List.forall_mem_singleton.2 ⟨rfl, slight_bit, _, List.mem_append_right _ (.tail _ (.head _)), rfl⟩⟩)
    refine .both part (.both ?_ (.both ?_ nofun))
    · dsimp only; rw [Reach.ints, data_parts rfl]; exact .both part deal
    · dsimp only; rw [Reach.super, data_parts rfl, Reach.leaner, data_parts rfl]; exact .both part (.both (part (E := Reach.MambaRules.small)) deal)
  · unfold Reach.MambaRules.small Reach.MambaRules.paired; slight
    rintro _ (_ | @⟨a, _, _, _, x, _ | @⟨s, _, _, _, -, ⟨⟩⟩⟩)
    have : Deal.n * Deal.request a ≤ 128 * 7 := Nat.mul_le_mul few ((Nat.div_le_self ..).trans x)
    have : Deal.early a ≤ 7 := (Nat.mod_le ..).trans x
    simp only [Reach.MambaRules.counted, Deal.chunk, List.getD_cons_zero, List.getD_cons_succ, abs_le]; split <;> omega
  · have two {n s} {p : List ℕ → Prop} [DecidablePred p] {c} (h : |c| ≤ 32) : Slight (n, s, fun l => if p l then c else 1) := fun l _ => by
      dsimp only; split; exacts [h.trans (by decide), by decide]
    simp only [Deal.data, Slights, List.cons_append, List.take, List.forall_mem_cons]
    exact ⟨⟨trivial, slight_bit⟩, ⟨trivial, two (by decide)⟩, ⟨trivial, slight_bit⟩, ⟨trivial, two (by decide)⟩, ⟨trivial, slight_bit⟩, ⟨trivial, slight_bit⟩,
      ⟨trivial, slight_bit⟩, ⟨trivial, slight_bit⟩, nofun⟩
end
theorem coherent_far (z : Sized S) (few : B.spans ≤ 2 ^ 15) {x} (L) : let _ := dealOf B
    Coherent ((body [Reach.ints x, Reach.super, unserved]).data room ++ seating B ++ S.data ++ B.layout L) := by
  refine (From.append (.append (.append (@from_far _ (dealOf B) (show B.spans / 256 ≤ 128 by omega) x) (from_fixed (D := seating B) ?_)) (from_ends z))
    (from_layout L)).coherent ?_
  · unfold seating; slight
  simp only [farEntries, farData, Menu.tileData, Spec.tileData, spares, Sized.numbers, ExpertRules.data, Reach.MambaRules.small, Deal.data, List.cons_append,
    List.take, seating, Batch.layout]
  split_ifs <;> keys_differ

/-- **The data of a class**, also under a layout. -/
theorem coherent_class {q} (z : Sized ((lined D oneSlot).at B q)) (few : B.spans ≤ 2 ^ 15) (L) :
    Coherent (((lined D oneSlot).at B q).branch.data ++ B.layout L) := by
  show Coherent ((laced D).data B ++ _ ++ _)
  have more {E G a b : Data} (h : E ⊆ G) : E ++ a ++ b ⊆ G ++ a ++ b := fun x => by have := @h x; simp only [List.mem_append]; tauto
  cases far : Depth.far
  · rw [(laced_near (B := B) far).1, families_near far]; exact (coherent_near z few L).mono (more near_data)
  rw [laced_far far]; obtain ⟨_ | x⟩ := D
  · exact (coherent_far z few (x := default) L).mono (more fun _ m => List.mem_append.2
      ((List.mem_append.1 m).imp_left fun m => List.mem_append_left _ ((List.mem_append.1 m).resolve_right List.not_mem_nil)))
  · exact (coherent_far z few L).mono (more dealt_data)
end Readable.Direct
