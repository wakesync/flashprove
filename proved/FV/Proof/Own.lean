-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- own.rs, on the programs of Low.ownPrograms. -/
import FV.Sound.Own
import FV.Proof.OwnMet
import FV.Proof.Machine
open Aeneas Aeneas.Std Result Tie fv
open FV.ByteIo (bytes)
open Quick.Run (L)
namespace FV.Own
open Low Low.Own

/-! ## The Rust -/

theorem widened_spec (words : Slice U32) : own.widened words ⦃ v => v.val.map (·.val) = words.val.map (·.val) ⦄ok := by
  refine for_inv (fun i (v : alloc.vec.Vec Usize) => v.val.map (·.val) = (words.val.take i).map (·.val)) (by simp) fun i v _ _ inv => ?_
  unfold own.widened_loop.body
  for_next lt
  · ob o_sidx _ _ => x hx
    simp only [lift, bind_tc_ok]
    ob o_push _ _ => out e
    oend
    exact ⟨lt, ‹_›, rfl, by rw [e, List.map_append, inv, List.take_add_one, hx, List.map_append]; simp⟩
  · oend; rwa [List.take_of_length_le (by simpa using lt)] at inv

theorem to_vec_spec {T : Type} {inst : core.clone.Clone T} (h : ∀ x, inst.clone x = ok x) (s : Slice T) : alloc.slice.Slice.to_vec inst s ⦃ v => v.val = s.val ⦄ok :=
  ospec_mono (oo (alloc.slice.Slice.to_vec_spec inst s fun x _ => h x)) fun _ e => e ▸ rfl

theorem copy_spec (v : value.Val) : own.copy v ⦃ r => r.abs = v.abs ⦄ok := by
  cases v <;> simp only [own.copy, ospec_fail] <;> ob to_vec_spec (fun _ => rfl) _ => c e <;> oend <;> simp [value.Val.abs, value.Transcript.abs, e]

theorem with_copies_spec (inputs : alloc.vec.Vec value.Val) (kept : Slice value.Val) (n : Usize) : own.with_copies inputs kept n ⦃ v =>
    v.val.map (·.abs) = inputs.val.map (·.abs) ++ (kept.val.map (·.abs)).take n.val ⦄ok := by
  refine for_inv (fun i (v : alloc.vec.Vec value.Val) => v.val.map (·.abs) = inputs.val.map (·.abs) ++ (kept.val.map (·.abs)).take i) (by simp) fun i v _ le inv => ?_
  unfold own.with_copies_loop.body
  for_next lt
  · ob o_sidx _ _ => x hx
    ob copy_spec _ => y hy
    ob o_push _ _ => out e
    oend
    exact ⟨lt, ‹_›, rfl, by rw [e, List.map_append, inv, List.take_add_one]; simp [hx, hy]⟩
  · oend; rwa [show i.val = n.val by scalar_tac] at inv

theorem program_ok {ν n m} : (program n m).Post ν fun file => ∃ code, compile (4 + n) ((fun r => ([r], ())) <$> m) = .ok (code, ()) ∧
    pack [⟨.replicate n 0⟩, code] = .ok file := by
  unfold program
  split; swap; exact .throw
  rename_i file e
  rcases c : compile (4 + n) ((fun r => ([r], ())) <$> m) with _ | q <;> rw [c] at e; cases e
  exact .pure ⟨q.1, rfl, e⟩

/-- The program ran on these inputs. -/
theorem answer_spec {ν : Values} {rs : List Reg} {m file} (made : (program rs.length m).Returns ν file) {code : Slice U8} (same : bytes code.val = L file)
    {kept : Slice value.Val} (given : rs.map ν <+: kept.val.map (·.abs)) (slot masks prompt output) :
    own.answer code kept slot masks prompt output ⦃ v => ∃ μ r, m.Returns μ r ∧ Gets μ ν rs ∧ (μ r).nats[0]? = some v.val ∧
      (μ 0).nat 0 = slot.val ∧ (μ 1).nats = prompt.val.map (·.val) ∧ (μ 2).nats = output.val.map (·.val) ∧ (μ 3).bytes = bytes masks.val ⦄ok := by
  obtain ⟨text, compiled, packed⟩ := program_ok.out made
  unfold own.answer
  ob o_push _ _ => number e0
  ob o_push _ _ => i1 e1
  ob o_push _ _ => i2 e2
  ob o_push _ _ => i3 e3
  ob to_vec_spec (fun _ => rfl) _ => c ec
  ob o_push _ _ => i4 e4
  ob Machine.section_spec packed same _ => s ⟨_, ⟨⟩, hs⟩
  ob Machine.section_spec packed same _ => count ⟨_, ⟨⟩, hc⟩
  ob with_copies_spec _ _ _ => inputs hi
  ob Machine.run_spec compiled hs _ => outputs ⟨μ, os, ran, ins, outs⟩
  ob o_vidx _ _ => x (hx : outputs.val[0]? = _)
  ob Value.nats_spec _ => l hl
  refine ospec_mono (o_sidx _ _) fun v (hv : l.val[0]? = _) => ?_
  obtain ⟨r, returns, ⟨⟩⟩ := (M.Post.map (R := fun q => ∃ r, m.Returns μ r ∧ q = ([r], ())) (M.Post.self.mono fun r h => ⟨r, h, rfl⟩)).out ran
  have len : (Slice.len count).val = (rs.map ν).length := by simpa [bytes, L] using congrArg List.length hc
  rw [hi, len, ← List.prefix_iff_eq_take.1 given] at ins
  have first : i4.val.map (·.abs) = [.numbers [slot.val], .numbers (prompt.val.map (·.val)), .numbers (output.val.map (·.val)), .ofBytes (bytes masks.val)] := by
    simp [e4, e3, e2, e1, e0, ec, value.Val.abs]
  have at' (j y) (h : (i4.val.map (·.abs) ++ rs.map ν)[j]? = some y) : μ j = y := by
    rw [ins] at h; obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 h; simp
  rw [first] at at'
  have out : x.abs = μ r := by
    obtain ⟨y, e, h⟩ := List.map_eq_singleton_iff.1 outs
    rw [e] at hx; cases hx; exact h
  refine ⟨μ, r, returns, fun j q h => at' _ _ (by rw [Nat.add_comm]; simp [h]), by simp [← out, ← hl, hv], ?_⟩
  rw [at' 0 _ rfl, at' 1 _ rfl, at' 2 _ rfl, at' 3 _ rfl]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The tests -/

variable {S : KL.Klv.Papers} {checks : List KL.Claim} {σ : KL.Leaves Z} {ρ : KL.Coins Z}

theorem withOwn_eq {cfg : KL.Config} (h : cfg.own = KL.mask :: S.own) (masks own) :
    KL.withOwn cfg σ (Function.update (S.terms.leaves S.own own) KL.mask (KL.readLeaf S.maskShape masks)) = seen S σ masks own := by
  funext i; simp only [KL.withOwn, h, seen, Function.update_apply]; rfl

theorem holds_of {slot masks prompt output} (valid : Op.Client.Valid slot prompt output (limits S))
    (h : ∀ c ∈ mine S checks, c.check (seen S σ masks ((KL.Ends.request prompt output).ownIn S.terms S.spans S.room slot)) ρ) :
    (tests S checks σ ρ).holds slot masks prompt output = true := by
  refine decide_eq_true ⟨decide_eq_true (wellFormed valid), ?_⟩
  have : S.terms.packedInputs (F := Z) S.spans S.room S.own prompt output = some _ := if_pos (valid_from valid (Nat.zero_le _) (.inr rfl))
  change ((S.terms.packedInputs (F := Z) S.spans S.room S.own prompt output).map (· slot)).any _ = true
  rw [this]
  refine List.all_eq_true.2 fun c hc => ?_
  exact (congrArg (c.check · ρ) (withOwn_eq (S := S) rfl _ _)).trans (h c hc)

theorem verdict_eq (own : S.told ∈ S.own) (other : S.told ≠ KL.mask) (slot masks) : (tests S checks σ ρ).verdict slot masks =
    (List.range S.verdicts).find? fun v : ℕ => (mine S checks).all
      (·.check (Function.update (seen S σ masks (KL.Ends.unveilOwn slot 0)) S.told fun _ => (v : Z)) ρ) := by
  have {cfg : KL.Config} (h : cfg.own = KL.mask :: S.own) (x) : KL.withOwn cfg σ (Function.update (Function.update (S.terms.leaves S.own (KL.Ends.unveilOwn slot 0)) S.told x)
      KL.mask (KL.readLeaf S.maskShape masks)) = Function.update (seen S σ masks (KL.Ends.unveilOwn slot 0)) S.told x := by
    rw [← withOwn_eq h]
    funext i; by_cases e : i = S.told <;> simp [KL.withOwn, h, e, own, other, Function.update_apply]
  exact List.find?_congr fun v _ => congrArg (fun τ => (mine S checks).all (·.check τ ρ)) (this rfl _)

theorem ownPrograms_ok {k : Low.Known} {ν σ ρ} (h : k.Holds ν σ ρ) {S checks} : (Low.ownPrograms S checks k).Post ν fun p =>
    ∀ (code : Slice U8) (kept : Slice value.Val), kept.val.map (·.abs) = p.kept.map ν →
      (bytes code.val = L p.client → Holds code kept (tests S checks σ ρ)) ∧ (bytes code.val = L p.opener → Reads code kept (tests S checks σ ρ)) := by
  unfold Low.ownPrograms
  mb hand_ok h (fun _ _ => .empty) => first good
  mb hand_ok h good => all good'
  mb need_ok => _ part
  mb M.Post.self => client made
  mb M.Post.self => opener made'
  refine .pure fun code kept given => ⟨fun same slot masks prompt output => ?_, fun same slot masks => ?_⟩
  · unfold own.holds
    ob widened_spec _ => p hp
    ob widened_spec _ => o ho
    ob answer_spec made same (by rw [given]) _ _ _ _ => v ⟨μ, r, returns, gets, out, e0, e1, e2, e3⟩
    oend
    have := (client_ok (good' μ gets)).out returns _ out
    rw [e0, e1, e2, e3, hp, ho] at this
    exact holds_of this.1 this.2
  · refine ospec_mono (answer_spec made' same (given ▸ part.map ν) _ _ _ _) fun v ⟨μ, r, returns, gets, out, e0, _, _, e3⟩ => ?_
    obtain ⟨own, other, found⟩ := (opener_ok (good μ gets)).out returns
    rw [verdict_eq own other, ← e0, ← e3]
    exact found _ out
end FV.Own
