-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps between the stages of long requests, for the honest prover. -/
import Chain.Grows
import Floats.WideHonest
import Protocol.Chain.Plan
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open List
twin Sheet.letGo
variable [Setting] [Unclassed] {A : Aim} {a a' : Spot'} {g g' : Aside} {lo : ℕ → Prop} {named : List Dy.Atom.V} {s : Floats.V} {d d' : Descent.V} {r r' : Hid → F}
theorem Spot'.Stands.held (h : a.Stands g r) {n} (f : ℕ → ℕ) : let o := { a.o with sheets := a.o.sheets.modify n fun y => { y with held := f y.held } }
    o.Sure a.s a.L → a.o.After a.s a.L o a.s a.L → (∀ y ∈ a.o.sheets[n]?, y.held ≤ f y.held ∨
      a.o.bounds n + a.w.2.b.holds n + a.w.2.i.signs.toList.countP (·.1.number = n) ≤ f y.held) → a.Till g (a.below o a.s a.L) g r := by
  intro o sure after room
  have keeps i k (e : k ≤ a.w.2.i.signs.toList.countP (·.1.number = i)) : (∃ y ∈ a.o.sheets[i]?, a.o.bounds i + a.w.2.b.holds i + k ≤ y.held) →
      ∃ y ∈ o.sheets[i]?, o.bounds i + a.w.2.b.holds i + k ≤ y.held := by
    rintro ⟨y, m, le⟩; simp only [o, Option.mem_def, Array.getElem?_modify, Option.mem_def.1 m]; split; swap; · exact ⟨y, rfl, le⟩
    subst i; exact ⟨_, rfl, (room y m).elim le.trans ((Nat.add_le_add_left e _).trans ·)⟩
  have k := (Spot'.on_after (g := g) (g' := g) (a' := a.below o a.s a.L) sure after (fun _ _ _ => rfl) rfl rfl (fun _ => .refl) (fun _ _ m => ⟨_, m⟩) fun _ => id).1
  have b : (a.below o a.s a.L).Base := { h.1.toBase with sure }
  exact ⟨k, { h.1 with
    toBase := b, onU := h.1.veils b k ⟨rfl, rfl⟩ rfl rfl rfl fun _ => rfl
    b := ⟨{ h.1.b.1 with masks m u := (h.1.b.1.masks m u).mono after fun _ _ _ _ _ _ _ _ _ _ _ _ _ => id
                         held i := (h.1.b.1.held i).imp_right (keeps i 0 (Nat.zero_le _)) }, h.1.b.2⟩
    signs q m := (h.1.signs q m).imp_right (keeps _ 1 (by simp [show a.w.2.i.signs = _ from m])) }, fun x D μ m v => (h.2 x D μ m v).imp_right ({ · with })⟩
theorem Spot'.Stands.hold (h : a.Stands g r) {x} : hp A (Sheet.hold.V x) (a.o, a.s) a.L fun _ p L =>
    L = a.L ∧ p.2 = a.s ∧ a.Till g (a.below p.1 a.s a.L) g r := letI := A.judge; hp_mono (hp_hold h.1.sure) <| by
  rintro _ ⟨_, _⟩ _ ⟨rfl, rfl, sure, after, rfl⟩; exact ⟨rfl, rfl, h.held (· + 1) sure after fun _ _ => .inl (Nat.le_succ _)⟩
theorem Spot'.Stands.letGo (h : a.Stands g r) {x} : hp A (Sheet.letGo.V x) a.w.2 a.L fun _ p L =>
    L = a.L ∧ ∃ o, p = (a.below o a.s a.L).w.2 ∧ a.Till g (a.below o a.s a.L) g r := by
  let _ := A.judge; obtain ⟨⟨S, B, q, i, o, s⟩, L, ν⟩ := a
  unfold Sheet.letGo.V; hp_step; refine hp_wp (wp_state_of fun y m _ => ?_); hp_step; rename_i lt
  simp only [countP_append, countP_map, decide_eq_true_eq] at lt
  refine hp_mono (hp_release h.1.sure fun _ u => by cases m.symm.trans u; exact ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans_lt lt) ?_
  rintro _ ⟨_, _⟩ _ ⟨rfl, rfl, sure, after, rfl⟩
  exact ⟨rfl, _, rfl, h.held (· - 1) sure after fun _ u => by cases m.symm.trans u; exact .inr (Nat.le_sub_one_of_lt lt)⟩
theorem Amidst.below (h : Amidst A a g r d) {o} (k : a.Till g (a.below o a.s a.L) g fun x => d.owed (a.θ x) + r x) :
    a.Level g (a.below o a.s a.L) ∧ Amidst A (a.below o a.s a.L) g r d :=
  let ⟨_, _, _, _, n⟩ := h.2.firm; ⟨⟨k.1, .refl, rfl⟩, .of k.2 h.2.fine (fun n q m => (h.2.supplied n q m).later k.1.since) n⟩
theorem Spot'.Grows.far {n} (k : a.Grows n g a' g') (le : a.s.count ≤ n) : a.Far a' :=
  ⟨k.grown, k.since, k.count, fun i m => k.old i (.inl (m.trans_le le)), fun _ _ m => ⟨_, k.d ▸ m⟩⟩
namespace Poised
variable (h : Poised A lo named s d a g r)
include h
theorem widen {lo' : ℕ → Prop} (new : ∀ i, lo' i → i ≺ g.base ∧ a.Sheer i) (old : ∀ i, lo i → lo' i) : Poised A lo' named s d a g r := { h with
  weights n m := old n (h.weights n m), reads t m f u i v := old i (h.reads t m f u i v), low := new
  carried y m := (h.carried y m).imp_right (.imp_left fun u i n => old i (u i n)) }
theorem rename {named'} (none : s.carried = []) : Poised A lo named' s d a g r := { h with carried := none ▸ nofun }
theorem congr (e : ∀ x, a.L.good x → r' x = r x) : Poised A lo named s d a g r' :=
  { h with stands := ⟨h.stands.1, fun x D μ m v => by dsimp only; rw [e x ⟨m.1.path, v⟩]; exact h.stands.2 x D μ m v⟩ }
/-- Numbers that no rider has join the base. -/
theorem grow {N : Set ℕ} (under : N ≼ a.s.count) (free : (∀ Y ∈ a.w.1.syndromes, Y.id ∉ N) ∧ ∀ y ∈ a.w.1.copies, y.whole.id ∉ N) :
    Poised A lo named s d a (g.grow N) r := { h with
  stands := ⟨h.stands.1.grow under, h.stands.2⟩, idle := h.idle.grow free, low i m := (h.low i m).imp_left .inl
  pages := { h.pages with rooted x m := (h.pages.rooted x m).imp_left .inl } }
theorem grows {n} (k : a.Grows n g a' g') (le : a.s.count ≤ n) (st : a'.Stands g' fun x => d.owed (a.θ x) + r' x) (spent : a'.L.SpentUnder a'.s.count) :
    Poised A lo named s d a' g' r' := have f := k.far le; { h with
  stands := by rwa [funext fun x => congrArg (· + r' x) (add_right_cancel (congrFun (h.owed f) x))]
  idle := k.idle h.idle le, pages := h.pages.far h.stands.1.base f k.base.1, supplied := f.supplied h.supplied fun n m => h.under (h.weights n m)
  low i m := (h.low i m).imp (k.base.1 ·) (·.far f), spent
  carried y m := let ⟨u, v, z⟩ := h.carried y m; ⟨u, v, f.carrying u (fun i m => h.under (v i m)) z⟩ }
theorem amid : Amidst A a g r d := .of h.stands h.fine h.supplied (by simp [Descent.V.readings, h.shared])
/-- Steps of the descent, whose new terms and row values read lo. -/
theorem descended (k : a.Level g a') (u : Amidst A a' g r' d') (same : d'.commitments = d.commitments) (alone : d'.shared = [])
    (reads : ∀ t ∈ d'.waiting ++ d'.large, ∀ f ∈ t.factors, ∀ i ∈ f.1.reads, lo i) (rows : ∀ i y, a'.w.1.Has i y → i ≺ g.base ∨ ∃ y, a.w.1.Has i y) :
    Poised A lo named s d' a' g r' := { h with
  stands := u.stands, idle := h.idle.on k.1 k.2.1 rows, pages := h.pages.far h.stands.1.base k.1.far le_rfl, fine := u.2.fine, shared := alone
  supplied := u.2.supplied, weights := same ▸ h.weights, reads, low i m := (h.low i m).imp_right (·.far k.1.far), spent := h.spent.mono k.1.own k.1.count
  carried y m := let ⟨u, v, z⟩ := h.carried y m; ⟨u, v, k.1.far.carrying u (fun i m => h.under (v i m)) z⟩ }
end Poised
theorem Poised.endingWith (h : Poised A lo named s d a g) {first G} (test : @Testing _ A.judge first G)
    (old : ∀ h D μ, a.L.Allows h D μ → a.L.valid h → G μ) : hp A closeLarge.V (d, a.w) a.L fun _ p L => hp A (advisedRiders.V.run' s) p L fun _ p L =>
    hp A (StateT.lift (endStages.V first)) p L fun _ p L => ∃ ν g', let b : Spot' := ⟨p.2, L, ν⟩
      a.Far b ∧ (Stages.empty.V p.2.1 → b.Steady g' ∧ (Descent.empty.V p.1 → b.Claim 0)) :=
  letI := A.judge; hp_mono h.last fun _ _ _ u => hp_mono u fun _ _ _ ⟨_, _, _, far, st, idle, zero⟩ => hp_lift (hp_mono (hp_endStagesWith st idle test
    fun x D μ p v => old x D μ (far.grown.allows p) (far.grown.le.good x ⟨p.path, v⟩).2) <| by
      rintro _ _ _ ⟨ν, g, k, e⟩; exact ⟨ν, g, far.trans k.far, fun S => ⟨(e S).1.1, fun z => by simpa [(e S).2, zero z] using! (e S).1.2⟩⟩)
end Readable.Direct
