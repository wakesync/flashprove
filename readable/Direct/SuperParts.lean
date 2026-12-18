-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The one-time rules of the hybrid family, at the class's sizes and weight by weight. -/
import Direct.ClassCells
noncomputable section
namespace Readable.Menu.Said.Super
open Direct Direct.Once KL.Spec KL.Super.Hybrid KL.Super.Axis
open KL (Var Env Ok var num)
open KL.Nemotron (each Axis.limb cell)
open KL.Nemotron.Axis (home latent)
open KL.Super (matrix)
open KL.Menu (Depth layers)
/-- Rules and rooms under masks. -/
structure Part where
  (K : Masks := Once.unmasked) (keys : List String := []) (core : Rules := {}) (rooms : List Room := [])
def Part.plain (p : Part) (l : ℕ) : Rules := .all [p.core, .all (p.rooms.map (·.rules l))]
def Part.group (p : Part) : Group := ⟨p.keys, p.K.rules p.core, p.rooms.map (Cutting.ask [] p.K ·)⟩
def Part.fits (p : Part) : Bool := p.rooms.all (Cutting.fits [] p.K ·)
theorem all_iff {l W} : (Rules.all l).Hold W ↔ ∀ R ∈ l, R.Hold W := ⟨fun h _ => h.of_all, .all⟩
theorem Part.hold {p : Part} {l W} (h : p.fits) : (p.K.rules (p.plain l)).Hold W ↔ p.group.Hold l W := by
  rw [plain, Cutting.masks_all, all_iff, List.forall_mem_map, List.forall_mem_cons, List.forall_mem_singleton]
  exact and_congr_right' (Cutting.rooms_iff (P := []) h)
variable (g i : ℕ) (far : Bool) (key : String)
@[reducible] def sized : Shape := ⟨8191, 7, 15, 15, 31, 23, 63, 8192 / g * g - 1, 8191, 2 ^ 20, by have := Nat.div_mul_le_self 8192 g; omega⟩
instance : Bytes := ⟨2⟩
section
variable [Shape]
def starred : List (Var × Nm) := [(d, "d0"), (group, "group"), (head, "member0"), (KL.Super.Hybrid.query, "query0"), (keyHead, "key_head"), (KL.Super.Hybrid.pick, "pick"), (expert, "expert"),
  (neuron, "m0"), (shared, "s0")].map (fun q => (q.1, ⟨.weight, 0, "mask/" ++ q.2 ++ "*"⟩)) ++ [(piece, ⟨.weight, i, "mask/bytes*"⟩)]
def beneath (kind : String) : Masks := ⟨(starred i).filter (·.1.name ∈ axesOf kind), if kind = "" then 1 else switch i kind, fun _ => false⟩
def listed : List (String × String × List Weight) := [("state_space", "", MambaRules.weights), ("narrow", "out", MambaRules.lastWeights false),
  ("wide", "wide_out", MambaRules.lastWeights true), ("attention", "o", attentionWeights), ("experts", "shared_down",
    one "up" [home, expert, neuron] [piece, latent] :: two' "latent" [latent] [d] :: (expertWeights false).filter (·.key ∉ ["up", "latent"]))]
def item : String × Weight := ((listed.flatMap fun x => x.2.2.map (x.1, ·)).find? (·.2.key = key)).getD ("", one "" [])
def vars : List Var := (item key).2.lines ++ (item key).2.line
def leaf : KL.Spec.Ex := .leaf ⟨.weight, 256 + i, key⟩ (each (vars key))
/-- The kind, the inputs, the cap, the scale and the limbs of a bound on lines. -/
def short : Option (String × List Var × KL.Spec.Ex × KL.Spec.Ex × ℕ) :=
  if key = "up" then some ("experts", [], switch i "two_bytes" * .num (979 ^ 2) + switch i "three_bytes" * .num (845 ^ 2), 1, 4)
  else if key = "shared_down" then some ("experts", [shared], .num (196608 ^ 2 * 5376), matrix (256 + i) "shared_down_scale" [d], 7)
  else if key = "latent" then some ("", [d], .num (23000 ^ 2 * 4096), switch i "experts", 6)
  else match (item key).2.bound with
    | .length most n inputs => some ((item key).1, inputs, .num (most ^ 2 * n), 1, ((most ^ 2 * n).toNat.log2 + 8) / 7) | _ => none
def shortRoom (x : List Var × KL.Spec.Ex × KL.Spec.Ex × ℕ) : Room := let q := (item key).2
  ⟨"super/" ++ key ++ "/limbs0", q.lines, x.2.2.2, x.2.1 - .sums x.1 1 * .sums q.line (leaf i key * leaf i key) * x.2.2.1 * x.2.2.1⟩
def ranged : Rules := { within := [(⟨.weight, 256 + i, key⟩, each (vars key), (item key).2.least, (item key).2.most)] }
def sizesOf : KL.Spec.Ex := .upTo 3 fun k => .num (128 ^ k) * .leaf ⟨.cell, 256 + i, key ++ "/limbs0"⟩ (.num k :: each (vars key))
def taps (most : ℤ) : Part := let q := item key; let a := Ex.sums q.2.line (sizesOf i key) * 1
  ⟨beneath i q.1, [key ++ "/limbs0"], { zero := [sizesOf i key * sizesOf i key - leaf i key * leaf i key]
                                        within := [(⟨.cell, 256 + i, key ++ "/limbs0"⟩, each (Axis.limb 3 :: vars key), 0, 127)] },
    [⟨key ++ "/limbs1", q.2.lines, 3, a⟩, ⟨key ++ "/limbs2", q.2.lines, 3, .num most - a⟩]⟩
def floors : Part := let l := 256 + i; let bit := MambaRules.floorBit l; let H := [group, head]
  let most := 32735 * ((1 + bit 0) * (1 + 3 * bit 1) * (1 + 15 * bit 2) * (1 + 255 * bit 3))
  ⟨beneath i "state_space", ["floor/limbs0"], { zero := [leaf i "floor" - .upTo 4 fun k => .num (2 ^ k) * bit k], within := [(cell l "floor/limbs0", each (Axis.limb 4 :: H), 0, 1)] },
    [⟨"floor/limbs1", H, 4, most + leaf i "skip"⟩, ⟨"floor/limbs2", H, 4, most - leaf i "skip"⟩]⟩
/-- A weight's range, equal entries, short lines and sizes. -/
def part : ℕ → Part := let q := item key; let K := beneath i q.1; fun
  | 0 => if q.2.range.limbs = 0 then { K, core := ranged i key } else
    { K, rooms := [⟨key ++ "/limbs0", vars key, 4, leaf i key - .num q.2.least⟩, ⟨key ++ "/limbs1", vars key, 4, .num q.2.most - leaf i key⟩] }
  | 1 => if key.endsWith "_keep" then { K, core := { zero := [leaf i key - .leaf ⟨.weight, 256 + i, key⟩ [.num 0]] } } else {}
  | 2 => (short i key).elim {} fun x => { K := beneath i x.1, rooms := [shortRoom i key x.2] }
  | 3 => ([("x_taps", 30400), ("bc_taps", 30720)].lookup key).elim {} (taps i key)
  | _ => floors i
def late : List (String × ℕ) := ["out", "wide_out", "o", "shared_down"].map (· ++ "_keep", 1) ++ ["up", "shared_down", "latent"].map (·, 2)
/-- In the order of the rules. -/
def order : List (String × ℕ) := listed.flatMap (fun x => ((x.2.2.map (·.key)).product [0, 1, 2, 3]).removeAll late ++
  [if x.2.1 = "" then ("", 4) else (x.2.1 ++ "_keep", 1)]) ++ late.drop 4
def parts : List Part := order.map fun x => part i x.1 x.2
def entriesOf (v : Var) : KL.Spec.Ex := .sum v (.leaf ⟨.weight, 0, "mask/" ++ key ++ "*"⟩ [.on [v]])
def counting : Part where
  core := { zero := (.leaf ⟨.weight, i, "mask/bytes*"⟩ [.on [piece]] - switch i "two_bytes" * (.tie (var piece) (num 0) + .tie (var piece) (num 1)) - switch i "three_bytes") ::
    if far then [switch i "state_space" * (entriesOf "group" group - 8)] else [] }
  rooms := [KL.Ints.atMost "super/picks" [] 0 (switch i "experts" * (8 * entriesOf "expert" expert - entriesOf "pick" KL.Super.Hybrid.pick)) 10]
def startWords := [("start_count", 14), ("start_epsilon/low", 48), ("start_epsilon/high", 21), ("group_epsilon", 33)]
def starting : Part where
  core := { zero := [switch 0 "family" * (number "start_count" - entriesOf "d0" d)]
            within := startWords.map fun q => (⟨.weight, 0, "model/super/" ++ q.1⟩, [.on [⟨0, 90⟩]], 0, 2 ^ q.2 - 1) }
  rooms := [KL.Ints.atMost "super/least" [] 0 (switch 0 "family" * (number "group_epsilon" - .num (2 ^ 20))) 41, KL.Ints.atMost "super/picks" [] (entriesOf "pick" KL.Super.Hybrid.pick) (.num 24) 5]
end
def cutting : Cutting := [⟨false, [], 97, "", [(⟨15, 8⟩, ⟨7, 8⟩), (⟨16127, 24⟩, ⟨8192 / g * g - 1, 24⟩), (⟨16383, 25⟩, ⟨8191, 25⟩)].drop far.toNat, [], fun _ => none⟩,
  ⟨false, [], 97, "", [(⟨31, 23⟩, ⟨23, 23⟩)], [], fun _ => none⟩]
def theirs : Rules × List Rules := bif far then (Far.counts i, (@onces Far.rooms ⟨2⟩ i).map fun q => (Far.under i q.1).rules q.2)
  else (counts i, (@onces rooms ⟨2⟩ i).map fun q => (under i q.1).rules q.2)
variable {g} (hg : g = 256 ∨ g = 384)
include hg
theorem layer_is : let _ := sized g; let P := cutting g far; let l := 256 + i
    P.rules (theirs i far).1 = (counting i far).plain l ∧ P.rules (.all (theirs i far).2) = .all ((parts i).map fun p => p.K.rules (p.plain l)) := by
  rcases hg with rfl | rfl <;> cases far <;> constructor <;> as_aux_lemma => same_terms
theorem layer_apart : let _ := sized g; let l := counting i far :: parts i; l.all (·.fits) ∧ Apart [] (256 + i) (l.map (·.group)) := by
  rcases hg with rfl | rfl <;> cases far <;> refine ⟨?_, ?_, ?_⟩ <;> as_aux_lemma => same_terms
theorem start_apart : let _ := sized g; starting.fits ∧ Apart [] 256 [starting.group] := by
  rcases hg with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> as_aux_lemma => same_terms
theorem passes [Depth] (grain : Depth.grain = g) (picks : Depth.picks = (24, 24)) {W} (b : Based [] W) :
    let F := if Depth.far then @KL.Reach.super _ ⟨2⟩ else KL.Menu.super; let _ := sized g
    F.once.Passes F.onceData W.weights ↔ starting.group.Some [] W ∧ ∀ i < layers, ∀ p ∈ counting (i + 1) Depth.far :: parts (i + 1), p.group.Some [] W := by
  intro F Z
  have e : F.onceData = [] ∧ F.once = (cutting g Depth.far).rules (.all (KL.Super.Hybrid.numbers :: (List.range layers).map fun i => let x := theirs (i + 1) Depth.far; .all (x.1 :: x.2))) := by
    unfold F; cases Depth.far <;> refine ⟨rfl, congr (parts_ex ?_) (congrFun (parts_ex ?_) _)⟩
    all_goals simp only [KL.Reach.pickParts, KL.Reach.superParts, KL.Menu.pickParts, KL.Menu.superParts, KL.Menu.Family.placing, grain, picks]; rfl
  have s : (cutting g Depth.far).rules KL.Super.Hybrid.numbers = (@starting (sized g)).plain 256 := by
    unfold KL.Super.Hybrid.numbers; rw [picks]; generalize Depth.far = far; rcases hg with rfl | rfl <;> cases far <;> as_aux_lemma => same_terms
  let gs : ℕ → List Part := fun | 0 => [starting] | i + 1 => if i < layers then counting (i + 1) Depth.far :: parts (i + 1) else []
  have shift {Q : ℕ → Group → Prop} : (∀ j, ∀ x ∈ if j < 256 then [] else (gs (j - 256)).map (·.group), Q j x) ↔
      Q 256 starting.group ∧ ∀ i < layers, ∀ p ∈ counting (i + 1) Depth.far :: parts (i + 1), Q (256 + (i + 1)) p.group := by
    refine ⟨fun h => ⟨h 256 _ (.head _), fun i lt p m => h _ _ ?_⟩, fun h j x m => ?_⟩
    · rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact List.mem_map_of_mem (by simpa only [gs, if_pos lt])
    split at m; · cases m
    obtain ⟨_ | k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ‹_›) <;> rw [Nat.add_sub_cancel_left] at m <;> obtain ⟨p, n, rfl⟩ := List.mem_map.1 m
    · exact List.mem_singleton.1 n ▸ h.1
    · dsimp only [gs] at n; split at n; exacts [h.2 k ‹_› p n, nomatch n]
  rw [e.1, e.2, passes_iff (fun U => Iff.trans ?_ shift.symm) (fun j => ?_) (by simp) b, shift (Q := fun _ x => x.Some [] W)]
  · have u {p : Part} {l} (k : p.K = Once.unmasked) (z : (p.plain l).bits = []) (f : p.fits) : (p.plain l).Hold U ↔ p.group.Hold l U :=
      (unmasked_iff (P := []) z).trans (k ▸ Part.hold f)
    simp only [Cutting.rules_all, all_iff, List.map_cons, List.forall_mem_cons, List.forall_mem_map, List.mem_range, s]
    refine and_congr (u rfl rfl (start_apart hg).1) (forall₂_congr fun i _ => ?_)
    obtain ⟨x, y⟩ := layer_is (i + 1) Depth.far hg; obtain ⟨f, f'⟩ := Bool.and_eq_true_iff.1 (layer_apart (i + 1) Depth.far hg).1
    rw [x, ← List.forall_mem_map (P := (Rules.Hold · U)), ← all_iff, ← Cutting.rules_all, y, all_iff, List.forall_mem_map]
    exact and_congr (u rfl rfl f) (forall₂_congr fun p m => Part.hold (List.all_eq_true.1 f' p m))
  split; · exact .nil
  obtain ⟨_ | k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ‹_›) <;> rw [Nat.add_sub_cancel_left]
  · exact (start_apart hg).2
  · dsimp only [gs]; split; exacts [(layer_apart _ _ hg).2, .nil]
end Readable.Menu.Said.Super
