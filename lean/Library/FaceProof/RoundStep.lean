-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundStep.lean: one step of the transcript in a good log: the new state has its place, its price and its bad event.
-/
import FaceProof.RoundSpot
import FaceProof.RoundTrees

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Name α : Type} [DecidableEq Name] (Z : Family Name) (g : _root_.HashCore.Game.Fn) (H : Log) (claim : α → Prop)

/-- The transcript stands at the state s, from whose place in H the rounds r are reached. -/
def Family.At (s : Dig) (t : Transcript) (r : Rounds Name α) (o : List (Name × Oracle)) (e : List ℝ≥0∞) : Prop :=
  t.state = s.bytes ∧ ∃ r₀ o₀ e₀, Family.place g Z H s = some ⟨α, claim, r₀, o₀, e₀⟩ ∧
    (t.pending = [] → (∃ spent, r.Regular Z.bound e t.counter spent) ∧
      (∀ τ, advance g s τ r₀ o₀ e₀ 0 = advance g s τ r o e t.counter) ∧ awaits g s o₀ r₀ 0 = awaits g s o r t.counter) ∧
    (t.pending ≠ [] → r.Regular Z.bound e 0 0 ∧
      (∀ τ more, (site τ).drop 37 = t.pending ++ more → advance g s τ r₀ o₀ e₀ 0 = (feed r more, o, e)) ∧ awaits g s o₀ r₀ 0 = none)

def Family.Clean : Prop := ∀ τ, τ <:+ H → ¬ Family.Bad g Z τ

/-- What the rest of an accepted run with cost X and result a gives. -/
def Family.Owed (s : Dig) (t : Transcript) (r : Rounds Name α) (o : List (Name × Oracle)) (e : List ℝ≥0∞) (X : ℝ≥0∞) (a : α) :
    Prop :=
  X + (if t.pending = [] then spentAt g s o r e t.counter else 0) ≤ e.sum ∧
    (Z.Clean g H → (t.pending = [] → ¬ lostAt g s claim o r e t.counter) → r.Enforces claim o e → claim a)

variable {Z g H claim} {h : Hash} {r r' : Rounds Name α} {o o' : List (Name × Oracle)} {e e' : List ℝ≥0∞} {s : Dig}
  {t : Transcript}

theorem moment_unique {X : Bytes → List Dig} (good : Good X H) {x : Bytes} {d d' : Dig} {L L' : Log}
    (a : (x, d) :: L <:+ H) (b : (x, d') :: L' <:+ H) : (x, d) :: L = (x, d') :: L' := by
  rcases List.suffix_or_suffix_of_suffix a b with z | z
  · exact (List.suffix_cons_iff.1 z).resolve_right fun z => (good.mono b).1 ⟨d, z.subset List.mem_cons_self⟩
  · exact ((List.suffix_cons_iff.1 z).resolve_right fun z => (good.mono a).1 ⟨d', z.subset List.mem_cons_self⟩).symm

theorem weight_eq (good : Good Z.X H) {x : Bytes} {d : Dig} {L} (sf : (x, d) :: L <:+ H) :
    Family.weight g Z H x ≤ Family.price g Z ((x, d) :: L) := by
  refine iSup₂_le fun τ ⟨s', u⟩ => ?_
  obtain _ | ⟨⟨y, d'⟩, L'⟩ := τ
  · exact (Family.price_silent g Z (by decide)).le.trans bot_le
  · obtain rfl : y = x := u
    rw [moment_unique good s' sf]

theorem born_spec (good : Good Z.X H) {x : Bytes} {d : Dig} (m : (x, d) ∈ H) (u : use x = 2) (reg : r.Regular Z.bound e 0 0)
    (b : ∀ L, (x, d) :: L <:+ H → Family.born g Z ((x, d) :: L) = some ⟨α, claim, r, o, e⟩ ∧ Family.due g Z L (name x) = none) :
    Z.At g H claim d { state := d.bytes } r o e ∧ ∀ X a, Z.Owed g H claim d { state := d.bytes } r o e X a →
      Family.weight g Z H x + X ≤ e.sum ∧ (Z.Clean g H → r.Enforces claim o e → claim a) := by
  obtain ⟨L, sf⟩ := moment m
  have jb : Family.job g Z ((x, d) :: L) = some ⟨⟨α, claim, r, o, e⟩, 0, .whole, 0⟩ := by
    simp only [Family.job, site, List.headD_cons, List.tail_cons, u, good.mono sf, (b L sf).1, (b L sf).2, reg, if_true,
      Option.bind_some, Nat.reduceEqDiff, if_false]
  refine ⟨⟨rfl, r, o, e, good.trace sf (b L sf).1, fun _ => ⟨⟨0, reg⟩, fun _ => rfl, rfl⟩, fun n => absurd rfl n⟩,
    fun X a w => ⟨?_, fun c => ?_⟩⟩
  · refine le_trans ?_ w.1
    rw [add_comm, if_pos rfl]
    refine add_le_add le_rfl ((weight_eq good sf).trans ?_)
    rw [Family.price, jb, Option.elim, zero_add]; exact le_rfl
  · exact w.2 c fun _ z => c _ sf ⟨_, jb, .inr z⟩

/-- The place of a state, when a query names it. -/
theorem place_at (good : Good Z.X H) {p} (pl : Family.place g Z H s = some p) {x d L} (sf : (x, d) :: L <:+ H) (n : name x = s) :
    s ≠ 0 ∧ Family.place g Z L s = some p := by
  subst n
  refine ⟨fun z => ?_, ?_⟩
  · obtain ⟨y, t, q, -⟩ := trace_some pl
    exact (good.mono q).2.1 (Finset.mem_union_right _ (z ▸ zero_seen _))
  · have := good.trace_stable sf (seen_place List.mem_cons_self (name_mem x)) pl
    rwa [trace, if_neg ((fresh_of_good (good.mono sf)).1 _ List.mem_cons_self), Option.or_none] at this

/-- The input of a step of the transcript. -/
def chainIn (state : Bytes) (label : String) (data : Bytes) : Bytes :=
  tagged 2 (state ++ littleEndian 4 (label.toList.map fun letter => letter.toNat.toUInt8).length ++
    (label.toList.map fun letter => letter.toNat.toUInt8) ++ data)

theorem evaluate_chain (state : Bytes) (label : String) (data : Bytes) :
    (chain state label data).evaluate h = { state := (fn h (chainIn state label data)).bytes } := by
  simp only [chain, evaluate_bind, evaluate_hash, evaluate_pure]; rfl

theorem asks_chain (state : Bytes) (label : String) (data : Bytes) : asks h (chain state label data) = [chainIn state label data] := by
  simp only [chain, asks_bind, asks_hash, asks_pure]; rfl

theorem use_chainIn (state : Bytes) (label : String) (data : Bytes) : use (chainIn state label data) = 2 := by
  rw [chainIn, tagged_eq]; exact use_hInput (by omega) _

theorem name_chainIn (s : Dig) (label : String) (data : Bytes) : name (chainIn s.bytes label data) = s := by
  rw [chainIn, tagged_eq, List.append_assoc, List.append_assoc]; exact name_hInput _ _ _

theorem drop_chainIn (s : Dig) (label : String) (data : Bytes) :
    ∃ more, (chainIn s.bytes label data).drop (36 + label.toList.length) = data ++ more := by
  rw [chainIn, tagged_eq]
  obtain ⟨t, e, -⟩ := hInput_eq 2 (s.bytes ++ littleEndian 4 (label.toList.map fun letter => letter.toNat.toUInt8).length ++
    (label.toList.map fun letter => letter.toNat.toUInt8) ++ data)
  refine ⟨t, ?_⟩
  rw [e, List.append_assoc, List.drop_left']
  simp [Dig.length_bytes, littleEndian]; omega

theorem chain_spec (good : Good Z.X H) {r₀ o₀ e₀} (pl : Family.place g Z H s = some ⟨α, claim, r₀, o₀, e₀⟩)
    (aw : awaits g s o₀ r₀ 0 = none) {label : String}
    {data : Bytes} {d : Dig} (m : (chainIn s.bytes label data, d) ∈ H) (reg : r.Regular Z.bound e 0 0)
    (b : ∀ L, (chainIn s.bytes label data, d) :: L <:+ H →
      advance g s ((chainIn s.bytes label data, d) :: L) r₀ o₀ e₀ 0 = (r, o, e)) :
    Z.At g H claim d { state := d.bytes } r o e ∧ ∀ X a, Z.Owed g H claim d { state := d.bytes } r o e X a →
      Family.weight g Z H (chainIn s.bytes label data) + X ≤ e.sum ∧ (Z.Clean g H → r.Enforces claim o e → claim a) := by
  refine born_spec good m (use_chainIn ..) reg fun L sf => ⟨?_, by
    obtain ⟨z, q⟩ := place_at good pl sf (name_chainIn ..)
    rw [name_chainIn, Family.due, if_neg z, q]; exact aw⟩
  refine (good.birth_next sf (use_chainIn ..) (by rw [name_chainIn]; exact pl)).trans (congrArg some ?_)
  have : name (site ((chainIn s.bytes label data, d) :: L)) = s := name_chainIn ..
  simp only [Spot.next, this, b L sf]

/-- A flush before a step that is no message. -/
theorem flush_spec (good : Good Z.X H) (here : Z.At g H claim s t r o e) (stop : ∀ b, feed r b = r)
    (logged : Logged h H (asks h t.flush)) :
    ∃ s', (t.flush.evaluate h).pending = [] ∧ Z.At g H claim s' (t.flush.evaluate h) r o e ∧
      ∀ X a, Z.Owed g H claim s' (t.flush.evaluate h) r o e X a →
        Z.Owed g H claim s t r o e (((asks h t.flush).map (Family.weight g Z H)).sum + X) a := by
  unfold Transcript.flush at logged ⊢
  split
  · next z => exact ⟨s, z, here, fun X a w => by simpa using w⟩
  · next z =>
    rw [if_neg z, asks_chain] at logged
    obtain ⟨st, r₀, o₀, e₀, pl, -, full⟩ := here
    rw [evaluate_chain, asks_chain]
    rw [st] at logged ⊢
    obtain ⟨a, b⟩ := chain_spec good pl (full z).2.2 (logged _ List.mem_cons_self) (full z).1 (o := o) fun L _ => by
      obtain ⟨more, q⟩ := drop_chainIn s "m" t.pending
      exact ((full z).2.1 ((_, _) :: L) more q).trans (by rw [stop])
    refine ⟨_, rfl, a, fun X v w => ?_⟩
    obtain ⟨c, d⟩ := b X v w
    exact ⟨by simpa [z] using c, fun cl _ => d cl⟩

/-- A step with a label on a flushed transcript. -/
theorem absorb_spec (good : Good Z.X H) (here : Z.At g H claim s t r o e) (flat : t.pending = [])
    (aw : awaits g s o r t.counter = none) {label : String} {data : Bytes}
    (logged : Logged h H (asks h (t.absorb label data))) (reg : r'.Regular Z.bound e' 0 0)
    (b : ∀ d L, (chainIn s.bytes label data, d) :: L <:+ H →
      advance g s ((chainIn s.bytes label data, d) :: L) r o e t.counter = (r', o', e')) :
    ∃ s', Z.At g H claim s' ((t.absorb label data).evaluate h) r' o' e' ∧
      ∀ X a, Z.Owed g H claim s' ((t.absorb label data).evaluate h) r' o' e' X a →
        ((asks h (t.absorb label data)).map (Family.weight g Z H)).sum + X ≤ e'.sum ∧
          (Z.Clean g H → r'.Enforces claim o' e' → claim a) := by
  obtain ⟨st, r₀, o₀, e₀, pl, empty, -⟩ := here
  have q : t.absorb label data = chain s.bytes label data := by
    unfold Transcript.absorb Transcript.flush
    rw [if_pos flat, ← st]; rfl
  rw [q, asks_chain] at logged
  rw [q, evaluate_chain, asks_chain]
  obtain ⟨a, c⟩ := chain_spec good pl ((empty flat).2.2.trans aw) (logged _ List.mem_cons_self) reg (o := o') fun L sf => by
    rw [(empty flat).2.1, b _ L sf]
  exact ⟨_, a, fun X v w => by simpa using c X v w⟩

/-- **A test that passes and its step**, in either order in the log. -/
theorem work_spec (hg : ∀ y, y.length ≤ 64 → g y = fn h y) (good : Good Z.X H) {b k c} (here : Z.At g H claim s t (.work b k) o e)
    (flat : t.pending = []) (hc : c < 2 ^ 64) (mx : (workAbsorb s c, fn h (workAbsorb s c)) ∈ H)
    (my : (workInput s c, fn h (workInput s c)) ∈ H) (ps : passes b (fn h (workInput s c)) = true) :
    let d := fn h (workAbsorb s c)
    Z.At g H claim d { state := d.bytes } k o e ∧
      Family.weight g Z H (workInput s c) + Family.weight g Z H (workAbsorb s c) ≤
        e.headD 0 + spentAt g d o (afterFirst g d k e).1 (afterFirst g d k e).2.1 (afterFirst g d k e).2.2 ∧
      (Z.Clean g H → ¬ firstLost g d claim o b k e ∧
        ¬ lostAt g d claim o (afterFirst g d k e).1 (afterFirst g d k e).2.1 (afterFirst g d k e).2.2) := by
  intro d
  obtain ⟨-, r₀, o₀, e₀, pl, empty, -⟩ := here
  obtain ⟨⟨_, reg⟩, adv, aw⟩ := empty flat
  have rd : Spot.Ready ⟨α, claim, k, o, e⟩ Z.bound b := reg
  have at_ : ∀ {x' d' L}, (x', d') :: L <:+ H → name x' = s → Family.due g Z L s = some b ∧
      ∀ v, Family.born g Z ((workAbsorb s c, v) :: L) = some ⟨α, claim, k, o, e⟩ := fun sf n => by
    obtain ⟨z, q⟩ := place_at good pl sf n
    refine ⟨by rw [Family.due, if_neg z, q]; exact aw, fun v => ?_⟩
    rw [Family.born, birth, if_pos (use_workAbsorb _ _), name_workAbsorb, if_neg z, show trace _ _ _ s = _ from q]
    simp only [Option.map_some, Spot.next, site, List.headD_cons, name_workAbsorb, adv, advance]
  obtain ⟨Lx, sx⟩ := moment mx
  obtain ⟨Ly, sy⟩ := moment my
  obtain ⟨dx, bx⟩ := at_ sx (name_workAbsorb _ _)
  obtain ⟨dy, b2⟩ := at_ sy (name_work _ _)
  have jx : Family.job g Z ((workAbsorb s c, d) :: Lx) =
      some ⟨⟨α, claim, k, o, e⟩, b, .step, if Asked Lx (workInput s c) then 0 else e.headD 0⟩ := by
    simp only [Family.job, site, List.headD_cons, List.tail_cons, use_workAbsorb, name_workAbsorb, good.mono sx, bx, dx, rd, if_true,
      Option.bind_some, Nat.reduceEqDiff, if_false, testOf_absorb hc, d]
  have jy : Family.job g Z ((workInput s c, fn h (workInput s c)) :: Ly) =
      if Asked Ly (workAbsorb s c) then none else some ⟨⟨α, claim, k, o, e⟩, b, .test, e.headD 0⟩ := by
    simp only [Family.job, site, List.headD_cons, List.tail_cons, use_work, name_work, (good.mono sy).2.2, b2, dy, rd, if_true,
      Option.bind_some, absorbOf_test hc, and_true, ite_not]
  have wx := weight_eq (g := g) good sx
  have wy := weight_eq (g := g) good sy
  rw [Family.price, jx] at wx
  rw [Family.price, jy] at wy
  have rest : Z.Clean g H → ¬ lostAt g d claim o (afterFirst g d k e).1 (afterFirst g d k e).2.1 (afterFirst g d k e).2.2 :=
    fun cl z => cl _ sx ⟨_, jx, .inr z⟩
  refine ⟨⟨rfl, k, o, e, good.trace sx (bx _), fun _ => ⟨⟨0, reg.2.2⟩, fun _ => rfl, rfl⟩, fun n => absurd rfl n⟩, ?_⟩
  have ne : workAbsorb s c ≠ workInput s c := fun q => by have := congrArg use q; simp at this
  rcases List.suffix_or_suffix_of_suffix sx sy with z | z
  · -- the step came first
    have z := (List.suffix_cons_iff.1 z).resolve_left fun q => ne (Prod.mk.inj (List.cons.inj q).1).1
    have n1 : ¬ Asked Lx (workInput s c) := fun a => (good.mono sy).1 (a.mono ((List.suffix_cons _ _).trans z))
    rw [if_pos ⟨_, z.subset List.mem_cons_self⟩] at wy
    rw [if_neg n1] at wx jx
    refine ⟨(add_le_add wy wx).trans (zero_add _).le, fun cl => ⟨fun f => cl _ sx ⟨_, jx, .inl ?_⟩, rest cl⟩⟩
    simp only [Family.First, site, out, List.headD_cons, List.tail_cons, testOf_absorb hc]
    exact ⟨n1, by rw [hg _ (short_work _ _)]; exact ps, f⟩
  · -- the test came first
    have z := (List.suffix_cons_iff.1 z).resolve_left fun q => ne (Prod.mk.inj (List.cons.inj q).1).1.symm
    have gx := good.mono sx
    have n1 : ¬ Asked Ly (workAbsorb s c) := fun a => gx.1 (a.mono ((List.suffix_cons _ _).trans z))
    rw [if_neg n1] at wy jy
    rw [if_pos ⟨_, z.subset List.mem_cons_self⟩] at wx
    refine ⟨(add_le_add wy wx).trans (le_of_eq ?_), fun cl => ⟨fun f => cl _ sy ⟨_, jy, .inl ?_⟩, rest cl⟩⟩
    · simp only [Option.elim, SpotJob.tail, spentAt, add_zero, zero_add]; rfl
    · simp only [Family.First, site, out, List.headD_cons, absorbOf_test hc, hg _ (short_workAbsorb _ _)]
      exact ⟨ps, ⟨fun a => gx.1 (a.mono z), fun a => gx.2.1 ((Finset.mem_union.1 a).elim (Finset.mem_union_left _)
        fun a => Finset.mem_union_right _ (seen_mono z a)), good.mono sy⟩, f⟩

theorem asks_absorb (t : Transcript) (label : String) (data : Bytes) (flat : (t.flush.evaluate h).pending = []) :
    asks h (t.absorb label data) = asks h t.flush ++ asks h ((t.flush.evaluate h).absorb label data) ∧
      (t.absorb label data).evaluate h = ((t.flush.evaluate h).absorb label data).evaluate h := by
  have q : (t.flush.evaluate h).absorb label data = chain (t.flush.evaluate h).state label data := by
    generalize t.flush.evaluate h = u at flat
    unfold Transcript.absorb Transcript.flush
    rw [if_pos flat]; rfl
  rw [q]
  exact ⟨asks_bind h _ _, evaluate_bind h _ _⟩

theorem short_cell_eq (f : _root_.HashCore.Game.Fn) (s : Dig) (c : Cell) : short f (cellIn s c) = f (cellIn s c) := by
  refine short_eq ?_
  cases c <;> simp only [cellIn, tagged_eq] <;> refine (length_hInput _ _).trans ?_ <;> simp [Dig.length_bytes, littleEndian]

theorem use_cell_ne_two (s : Dig) (c : Cell) : use (cellIn s c) ≠ 2 ∧ use (cellIn s c) ≠ 44 := by
  cases c <;> simp only [cellIn, tagged_eq] <;> rw [use_hInput (by omega)] <;> omega

theorem cells_spec {ι : Type} (s : Dig) (l : List ι) (c : ι → Cell) :
    (l.mapM fun i => (c i).value s.bytes).evaluate h = (l.map fun i => (short (fn h) (cellIn s (c i))).bytes) ∧
      Silent (asks h (l.mapM fun i => (c i).value s.bytes)) := by
  simp only [evaluate_mapM, asks_mapM, value_eq, evaluate_hash, asks_hash, short_cell_eq]
  refine ⟨rfl, fun y m => ?_⟩
  obtain ⟨i, -, m⟩ := List.mem_flatMap.1 m
  rw [List.mem_singleton.1 m]; exact use_cell_ne_two _ _

theorem does_mapM_lift {ι β : Type} {f : ι → DeterministicOracleAlgorithm β} : ∀ {l : List ι} {file a rest qs},
    Reading.Does h (l.mapM fun i => liftM (f i)) file a rest qs ↔
      a = (l.mapM f).evaluate h ∧ rest = file ∧ qs = asks h (l.mapM f)
  | [], _, _, _, _ => by rw [List.mapM_nil, Reading.does_pure]; rfl
  | i :: l, _, _, _, _ => by
    simp only [List.mapM_cons, Reading.does_bind, Reading.does_pure, Reading.does_liftM, does_mapM_lift (l := l), evaluate_bind,
      asks_bind, evaluate_pure, asks_pure]
    constructor
    · rintro ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨_, _, _, _, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩

theorem head_tail_sum (e : List ℝ≥0∞) : e.tail.sum + e.headD 0 = e.sum := by
  cases e <;> simp [add_comm]

theorem mapM_spec {ι β : Type} {f : ι → _root_.FlashProve.Compiler.Reading β} {G : ι → Option β}
    (one : ∀ i file a rest qs, Reading.Does h (f i) file a rest qs → Logged h H qs → Silent qs ∧ G i = some a) :
    ∀ (l : List ι) file a rest qs, Reading.Does h (l.mapM f) file a rest qs → Logged h H qs → Silent qs ∧ l.mapM G = some a
  | [], _, _, _, _, run, _ => by
    rw [List.mapM_nil, Reading.does_pure] at run
    obtain ⟨rfl, -, rfl⟩ := run
    exact ⟨silent_nil, rfl⟩
  | i :: l, _, _, _, _, run, lg => by
    simp only [List.mapM_cons, Reading.does_bind, Reading.does_pure] at run
    obtain ⟨a, _, q, _, x, ⟨b, _, q', _, y, ⟨rfl, -, rfl⟩, rfl⟩, rfl⟩ := run
    simp only [logged_append] at lg
    obtain ⟨s1, g1⟩ := one _ _ _ _ _ x lg.1
    obtain ⟨s2, g2⟩ := mapM_spec one l _ _ _ _ y lg.2.1
    exact ⟨by simp [s1, s2], by simp [List.mapM_cons, g1, g2]⟩

end FlashProve.Compiler
