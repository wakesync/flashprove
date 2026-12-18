-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReadTenOpens.lean: under public numbers, weights in the format open to a member of the spec. -/
import KL.ReadTen
import KL.ReadOpens
import KL.Walk
namespace KL.Eval.Transformer
open KL.Ends (Lineup)
variable {x : Int.Numbers} {Z : Ten.Settings}
theorem shifted (k : Keygen.Keyed x Z) (ok : Z.ok) (y) (m : y ∈ x.layers) : Shifted y := by
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m; have b := k.block (List.getElem?_eq_getElem lt)
  obtain ⟨⟨q, k₀, -, v, A, -⟩, -, half, -⟩ := of_decide_eq_true (Z.block_ok ok (k.depth ▸ lt)); generalize Z.block (i + 1) = L at *
  have q := of_decide_eq_true q; have k₀ := of_decide_eq_true k₀; have v := of_decide_eq_true v; have A := of_decide_eq_true A
  have steps (H n u) (m : (H, n, u) ∈ L.halves) : 0 < H.shift := (of_decide_eq_true (of_decide_eq_true (half _ m)).1).2.2.2.1
  have soft : L.soft.shift = x.layers[i].1.pvShift := (congrArg (·.soft.shift) b).trans (soft_eq (chosen k m).2.2.1 _).2.2.1
  have : L.q.shift = x.layers[i].1.qShift := congrArg (·.q.shift) b; have : L.k.shift = x.layers[i].1.kShift := congrArg (·.k.shift) b; have : L.v.shift = x.layers[i].1.vShift := congrArg (·.v.shift) b
  refine ⟨by omega, (steps _ _ _ (.head _)).trans_eq (congrArg (·.plain.shift) b), fun R r => ?_⟩
  have z : L.router.map (·.half.shift) = some R.expert.shift := by
    have := congrArg (·.router.map (·.half.shift)) b; simp only [Ten.Block.bare, Int.block, Option.mem_def.1 r, Option.map_map] at this; exact this
  obtain ⟨R', r', z⟩ := Option.map_eq_some_iff.1 z; exact z ▸ steps _ _ _ (Ten.mem_halves r')
theorem same_read {M base w rows L short} (k : Keygen.Keyed x Z) (ok : Z.ok) (full : Z.full) (F : (Ends.Model.ofTen Z).Format w) (ends : Ended M Z.bare) (deep : L ≤ x.layers.length) (le : rows ≤ x.ends.context)
    (plain : Z.longer = none → short w = (Says.Ten.program Z base M (Says.context Z), .ints (Says.Ten.numbers Z w M))) : let y := Says.chunked base Z M short w; Same ((readTen x w).run L) (y.2.meaning y.1) rows := by
  have k' : Keygen.Keyed x Z.bare := ⟨k.offered, k.dims, Z.bare_bare.trans k.bare⟩; have long : Z.longer = x.longer := congrArg (·.longer) k.bare
  have room := roomy (M := M) ok full F (by funext u v c; simp only [Ends.Model.looked, ends.sizes]; congr 3; exacts [Z.dims.lines_eq.symm, Ten.channel_size.symm]); rw [← Z.bare_size] at room
  unfold Says.chunked; cases c : Z.longer <;> simp only [Option.elim]
  · rw [plain c, ← Says.Ten.bare_numbers, ← Says.Ten.bare_program]; exact same_short k' k.bare ends (shifted k ok) deep room (Option.map_eq_none_iff.1 (long.symm.trans c))
  rw [← Says.Joined.bare_numbers, ← Says.Joined.bare_program]; exact same_long k' k.bare ends (shifted k ok) deep room (long.symm.trans c) le
theorem ended {B q} {M : Ends.Model} (clamps : q.clamps ∧ q.start.isSome) (e : M = .ofTen Z ∨ ∃ P n, M = .ofEvery Z P n) : Ended (M.at B q) Z.bare ∧ (M.at B q).Format = (Ends.Model.ofTen Z).Format := by
  have wide : Z.dims.width - 1 + 1 = Z.dims.width := Nat.sub_add_cancel (by have := Ten.Dims.sizes (D := Z.dims); omega)
  obtain rfl | ⟨P, n, rfl⟩ := e <;> exact ⟨⟨⟨rfl, rfl, wide, Z.dims.lines_eq, congrArg (· + 1) Z.bare_size.symm⟩, ⟨rfl, rfl⟩, rfl, rfl, clamps⟩, rfl⟩
theorem instance_of {model : Dsl.Model} (h : model.Writes x) (keys : model.fields.map (·.1) ⊆ model.scheme.keys) (w) : (readTen x w).Instantiates model := by
  have len : (readTen x w).layers.length = x.layers.length := List.length_mapIdx ..
  refine ⟨⟨h.1, ?_⟩, fun _ => default, ?_, len ▸ (h.2 _).2, fun _ _ _ _ _ => nofun⟩
  · rw [h.1] at keys; exact List.Subset.trans keys (show _ ⊆ ["layers", "range_check", "vocab", "used_tokens", "d_model", "context", "embedding", "head"] by decide)
  have : (readTen x w).layers.map (.list <| ·.map scheme.written) = x.written := by
    change List.map (α := List Int.Block) _ (List.mapIdx _ _) = _; exact List.ext_getElem (by simp [Int.Numbers.written]) fun i _ _ => by simp only [List.getElem_map, List.getElem_mapIdx, Int.Numbers.written]; rfl
  exact this ▸ (h.2 _).1
/-- **The weights open to a member**, which runs as the program in them. Z are the key's settings. -/
theorem opens_ten {spec : Dsl.Spec} {model S} {U : Lineup} {Z three B q base w rows} (one : spec.families = [model]) (free : model.requires ++ spec.requires = []) (offered : spec.offered = .ok ()) (walked : model.ten = .ok S)
    (key : U.bare.core = (Lineup.ten S).core) (own : U.core = .ten Z) (ok : Z.ok) (full : Z.full) (clamps : q.clamps ∧ q.start.isSome) {P read} (m : (P, read) ∈ (U.members three B q).zip (Says.readers U B q base)) (F : P.branch.Format w) (le : rows ≤ spec.context) :
    ∃ N ∈ model.openedTen w, Opens spec (.transformer N) ((read w).2.meaning (read w).1) rows := by
  obtain ⟨x, ⟨numbers, sized⟩, ⟨dims, e⟩, rounded⟩ := Dsl.Model.ten_sized walked; obtain ⟨offers, -, writes⟩ := Dsl.Model.numbers_ok numbers
  obtain ⟨M, short, is, rfl, rfl, plain, rfl⟩ : ∃ M short, (M = .ofTen Z ∨ ∃ P n, M = .ofEvery Z P n) ∧ P = (Ends.Model.at M B q).player ∧ read = Says.chunked base Z (M.at B q) short ∧
      (Z.longer = none → short w = (Says.Ten.program Z base (M.at B q) (Says.context Z), .ints (Says.Ten.numbers Z w (M.at B q)))) ∧ Z.bare = S := by
    cases U <;> cases own <;> obtain ⟨a, b⟩ := Prod.mk.inj (List.mem_singleton.1 m)
    · exact ⟨_, _, .inl rfl, a, b, fun _ => rfl, Lineup.ten.inj key⟩
    rename_i C _ _; exact ⟨_, _, .inr ⟨_, _, rfl⟩, a, b, fun z => absurd C.2 (by simp [z]), Lineup.ten.inj key⟩
  have k : Keygen.Keyed x Z := ⟨offers, dims, e⟩; obtain ⟨ends, format⟩ := ended (B := B) clamps is
  simp only [Dsl.Model.SizedAs, Prod.mk.injEq] at sized; obtain ⟨s1, s2, s4, s5⟩ := sized
  have own : spec.vocab = model.vocab ∧ spec.context = model.context ∧ spec.depth = model.depth := by simp [Dsl.Spec.vocab, Dsl.Spec.context, Dsl.Spec.depth, one]
  have len : (readTen x w).layers.length = x.layers.length := List.length_mapIdx ..; have g : x.ends.keygen = true := List.all_eq_true.1 offers _ (.head _)
  refine ⟨readTen x w, by rw [Dsl.Model.openedTen, numbers]; rfl, ⟨model, by simp [one], instance_of writes (Dsl.Spec.offered_keys offered model (by simp [one])) w, Require.meets_nil free,
    (if_pos g).mpr (k.bounds_of_format ok k.reads (k.nearest (e ▸ rounded)) (format ▸ F))⟩, same_read k ok full (format ▸ F) ends (own.2.2.trans s5.symm).le (le.trans_eq (own.2.1.trans s2.symm)) plain,
    s1.trans own.1.symm, s2.trans own.2.1.symm, (len.trans (s5.trans own.2.2.symm)).le, ?_⟩
  rw [one]; exact s4.le.trans (le_max_right ..)
end KL.Eval.Transformer
