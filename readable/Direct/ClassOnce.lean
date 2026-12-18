-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The commit proof of a class is sound, complete and hides, if its format is stated. -/
import Direct.ClassSound
import Direct.HonestClassOnce
import Direct.ClassRun
import Direct.TilesWords
noncomputable section
namespace Readable.Menu.Class
open KL KL.Klv Direct Model
local notation "Values" => List ℕ → Direct.F
variable (K : Class) (Y : Shapes) (lines : String) (file : ℕ) (C : Values → Prop)
abbrev steps : P Tie := modelWords >>= fun w => stackSteps ((K.laid Y).1.stack 1 512) (startIndex file) file (K.proved Y lines) 1 (w, (K.laid Y).2.2)
abbrev onceText : Text := ⟨(K.commitProof Y lines file).parameters, K.steps Y lines file >>= Tie.finish⟩
abbrev held (u : Values) : Values := (K.laid Y).2.2.words 8 (2 ^ 25) K.share u
/-- The declared tensors have their trees, and what is stated of them comes to C. -/
def Declares : Prop := ∀ [Setting], K.Sets → Makes (declared.V K Y) fun y => let trees := (K.laid Y).2.1; let _ := K.outline y.1; let _ := K.depth lines
  (K.laid Y).2.2.Holds 8 (2 ^ 25) K.share (8 * (K.laid Y).1.rows.sum) ∧ (K.usual → StatesTiled (y.2.2.1.zip trees) (setsBy trees Y) within
    (@stated.V _ _ K.reach _ y.2.1 y.2.2.1 (doubled trees) fun name => (y.2.2.2.weights.find? (·.name = name)).get!) (wordsV = K.held Y ·) C)
variable {K Y lines file C}
theorem blinds_once : Blinds (K.commitProof Y lines file) (K.onceText Y lines file) := ⟨rfl, share_pos, rfl⟩
theorem den_steps [Setting] (h : Starts (K.laid Y).1 1) (z : indexZ ∈ Setting.shown) : den .bare (K.steps Y lines file) (V.classOnly (pure wordsLeaf) >>= fun w =>
    stackSteps.V ((K.laid Y).1.stackV 1 512) (indexFrom file) file (proved.V K Y lines) 1 (w, (K.laid Y).2.2.plain)) :=
  den_bind den_modelWords fun _ _ _ _ w => den_app (den_app (den_app (den_app (den_app (den_app stackSteps.den (den_stack h)) (den_startIndex z)) (den_refl ..))
    (proved.den _ le_rfl _ _ rfl _ le_rfl _ _ (den_refl ..) _ le_rfl _ _ rfl)) (den_refl ..)) (.some ⟨w, Kept.den_plain rfl⟩)
theorem once_twinned : OnceTwinned (K.onceText Y lines file) (K.laid Y).1 := ⟨⟨rfl, rfl, rfl⟩, _, rfl, fun a b => ⟨_, den_steps a (b rfl)⟩⟩
theorem stuck [Setting] [Judge] {α} {m : V α} {g words s Q} (h : Makes m ⊥) : wp (toTheEnd.V file (StateT.lift (fromP m) >>= g) words) s Q :=
  wp_bind (show wp (StateT.lift (StateT.lift m) >>= fun y => toDelegation.V (g y) 0 0) _ _ from wp_bind (wp_lift (wp_lift ((h _).wp nofun))))
variable (eight : K.cards = 8)
include eight
theorem sets_once [Setting] {direct} (e : Setting.parameters = { (K.onceText Y lines file).parameters with direct }) :
    K.Sets ∧ cardCount = 8 ∧ Setting.parameters.share = K.share ∧ Setting.parameters.folds = 2 ∧ classed ∧ wordsV = Setting.start wordsNumber :=
  have on : classed := by rw [classed, e]; exact bne_iff_ne.2 share_pos
  ⟨⟨eight, Setting.parameters, by rw [e]; rfl, by rw [e]; exact eight⟩, by rw [cardCount, e]; exact eight, by rw [e]; rfl, by rw [e]; rfl, on, if_pos on⟩
variable (h : K.Declares Y lines C)
include h
theorem proves_once (rows : (K.laid Y).1.rows.sum ≠ 0) : ProvesClass (K.onceText Y lines file) (K.laid Y).1 (K.held Y) C := by
  refine ⟨⟨rfl, rfl⟩, _, rfl, fun _ e s z => ⟨_, den_steps s (z rfl), fun parted words near => ?_⟩⟩
  obtain ⟨sets, c, share, folds, on, is⟩ := sets_once eight e
  have fits : ∀ A ∈ matrices, A.Fits cardCount := c ▸ Matrix.listed_fit
  rw [V.classOnly, if_pos on, pure_bind]
  refine wp_then (wp_stackV parted) ?_
  rintro _ _ ⟨rfl, new, t, rfl⟩
  refine wp_then (wp_startIndex fits rfl) ?_
  rintro ⟨y, i⟩ _ ⟨rfl, signs, deferred, begins, k⟩
  obtain ⟨indexes, fine⟩ := k (near rfl _ begins.code.2.2)
  refine wp_run' (wp_run' ?_)
  generalize e : Oracles.V.mk .. = o
  have first : o.stack[0]? = some { (default : Stack.V) with width := 512, oracle := (K.laid Y).1.oracle 1 t } := e ▸ rfl
  have index : Stand.IFine i 0 o .start := e ▸ ⟨⟨signs ▸ nofun, signs ▸ nofun, fun _ => deferred, deferred ▸ by simp⟩, begins.laid fits rfl indexes⟩
  replace fine : o.Fine 0 .start := e ▸ fine_start start_fine (by rw [c, folds]; decide) (by
    simp only [List.push_toArray, List.mem_toArray, List.cons_append, List.nil_append, List.forall_mem_cons]
    exact ⟨new, ⟨fun _ _ _ => by constructor; exact (absurd rfl ·); all_goals simp [default, Stack.blank.V], rfl, rfl⟩,
      ⟨fine, congrArg (·.tested) begins.new, congrArg (·.promised) begins.new⟩, by simp⟩)
  have z : o.stack[0]! = { (default : Stack.V) with width := 512, oracle := (K.laid Y).1.oracle 1 t } := e ▸ rfl
  by_cases room : (K.laid Y).2.2.Holds 8 (2 ^ 25) K.share (8 * (K.laid Y).1.rows.sum); swap
  · unfold proved.V; exact stuck ((h sets).mono fun _ q => room q.1)
  have := Conveys.ends (m := proved.V K Y lines) (C := C) (i := i) (o := o) (s := .start) (file := file) (words := some (wordsLeaf, (K.laid Y).2.2.plain))
    (by unfold proved.V; exact .lead fine index ((h sets).mono fun y q _ a b => .lead a b (Makes.require.mono fun _ u _ a b =>
      @conveys_tiled _ (K.outline y.1) _ _ _ _ _ _ _ _ _ _ (q.2 u) (c.trans eight.symm) a b (z ▸ is.trans words))))
    (by rintro _ ⟨⟩; exact hasWords (run := 2 ^ 25) first one_pos (by rw [c]; rfl) (by rw [c, share]; exact eight ▸ room) (by rw [c, share]; exact is.trans words) fun _ _ _ => rfl)
  rw [z] at this
  exact this (by decide : 0 < 2 ^ 20) (Nat.mul_ne_zero (eight.trans_ne (by decide)) rows) (Nat.sub_le ..)
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict in
theorem proved_once {role} (hint : ∀ [Setting], Hinted role (tiling K Y lines file)) (named : role.Words (K.held Y)) : WordedProved (K.commitProof Y lines file) role (K.laid Y).1 C := by
  refine ⟨_, _, K.held Y, ⟨blinds_once, named⟩, ⟨rfl, rfl⟩, rfl, fun P X Q notes e given pos kept _ o => ?_⟩
  obtain ⟨sets, c, share, folds, on, is⟩ := sets_once (Y := Y) (lines := lines) (file := file) (direct := X.parameters.direct) eight (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at e; rcases e with e | e <;> rw [o.1, e]; rfl)
  refine ⟨_, _, _, den_steps (Direct.starts o (by decide) ⟨given.1, fun _ m => given.2 (List.mem_append_left [_, _] m)⟩) (o.2.2.1.ge (given.2 (by simp))),
    ⟨hint, rfl⟩, fun opened => hp_some fun g p => ?_⟩
  let _ := (aimAt Q ⊤ notes Setting.start).judge
  have tail : (K.laid Y).1.randomness = 2 ^ 20 ∧ (K.laid Y).1.length = 8 * 2 ^ 25 ∧ (K.laid Y).1.cards = 8 := ⟨rfl, rfl, eight⟩
  replace h := h sets
  rw [V.classOnly, if_pos on, pure_bind]; generalize (K.laid Y).1 = f at *
  as_aux_lemma =>
  generalize hL : firstLedger .. = L at p
  have fresh : L.Fresh := hL ▸ Ledger.fresh_start (by simp +contextual [kept, Frame.kept, keptRows])
  subst hL
  have m : f.kept 1 f.randomness wts ∈ Q.keptAt 1 ∧ f.copy.kept KL.copy f.randomness wts ∈ Q.keptAt KL.copy := by
    rw [Play.keptAt, Play.keptAt, kept]; exact ⟨rfl, rfl⟩
  refine hp_bind (hp_of (wp_keptStack fresh m.1 le_rfl fun h p => p.2 (f.kept 1 _ wts) (by rw [kept]; exact .head _) _ _ (.head _)) ?_)
  rintro z _ ⟨rfl, stands, wide, id, rows, t, code⟩
  refine hp_then (hp_startIndex (c ▸ Matrix.listed_fit) rfl opened.errors) ?_
  rintro ⟨y, i⟩ _ _ ⟨rfl, ⟨u, rfl⟩, -, -, begins, keeps, laid⟩
  replace fresh := fresh.index u; have kz := (stands.2 (rows ▸ pos)).imp_left (·.index (v := u) (by rw [id]; decide))
  obtain ⟨sure, holds⟩ := sure_start (stack := #[{ z with limbs := 1 }, default, y]) (s := .start) fresh ⟨g, p⟩ ⟨rfl, rfl, rfl⟩ (by rw [c, folds]; decide) (by
    simp only [List.mem_toArray, List.forall_mem_cons]
    exact ⟨⟨stands.1, fun _ => ⟨kz.1, kz.2.1, (mul_dvd_mul_right (mul_dvd_mul_left _ (one_dvd _)) _).trans kz.2.2.1, kz.2.2.2⟩⟩, ⟨⟨rfl, rfl, rfl⟩, (absurd rfl ·)⟩,
      ⟨begins.idle.1, fun _ => ⟨keeps, begins.idle.2⟩⟩, List.forall_mem_nil _⟩) (o := ⟨_, _, _, _, _, _, _, _, _, _, _, _, {}, _, _, _, _⟩) rfl
  have copy := fresh.copies (x := z.oracle) (by rw [id, rows, code]; exact m.1) (rows ▸ pos) (by rw [code]) (by rw [code]; exact Nat.sub_le ..)
    (by rw [rows, code]; exact m.2)
  generalize hL : Ledger.think .. = L at *
  have right g (p : L.path g) : wordsV = K.held Y (L.matrix f g) ∧ C (L.matrix f g) := by
    have : L.matrix f g = g.leaves wts := by
      funext l; rw [Ledger.matrix, (fresh.rows _ _ (by subst hL; exact m.1)).1]; subst hL; rw [← p.1.1.2]; exact kept_matrix (by rw [tail.2.1]; decide) ..
    subst hL; exact this ▸ ⟨is.trans p.1.2, p.1.1.1⟩
  by_cases room : (K.laid Y).2.2.Holds 8 (2 ^ 25) K.share (8 * f.rows.sum); swap
  · unfold proved.V; exact hp_wp (wp_run' (wp_run' (stuck (h.mono fun _ q => room q.1))))
  refine hp_run' (hp_run' (@hp_toTheEnd _ _ (K.outline []) _ _ _ _ _ _ _ (laid _ · · · rfl) ((by unfold proved.V; exact Delivers.lead (h.mono fun y q => .lead (Makes.require.mono fun _ u =>
    @delivers_tiled _ (K.outline y.1) _ _ _ _ _ _ _ (q.2 u) (c.trans eight.symm) tail.1)) : Delivers f 1 (fun u => wordsV = K.held Y u ∧ C u) (proved.V K Y lines)) _ _ _ _ _ sure holds right ⟨id, congrArg (·.length) code, congrArg (·.randomness) code, rfl⟩ kz.1.known copy ?_) ?_))
  · simp only [List.push_toArray, List.mem_toArray, List.cons_append, List.nil_append, List.forall_mem_cons]
    exact ⟨fun _ => rfl, (absurd · (lt_irrefl 0)), by rw [begins.code.1]; exact (absurd · (lt_irrefl 0)), List.forall_mem_nil _⟩
  rintro g D μ u _ ⟨⟩
  refine hasWords (z := { z with limbs := 1 }) (run := 2 ^ 25) rfl one_pos (by rw [c, code]; exact tail.2.1) (by rw [c, share, rows, tail.2.2]; exact room)
    (by rw [c, share]; exact (right g u.path).1) fun _ l _ => ?_
  rw [Ledger.matrix, show KL.given = _ from id.symm, ← kz.1.known.2.1.value u, stackRows, code]
end Readable.Menu.Class
