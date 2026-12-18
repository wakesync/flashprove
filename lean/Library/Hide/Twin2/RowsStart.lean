-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RowsStart.lean: the start of makerS over a ghost (randomness, hashes, other salts; the copies' salts; labels), its law, and what two ghosts that differ in unshown rows share.
About definitions, not programs.
-/
import Hide.Twin2.RowsTwin
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin2
open VerifiableInference HashCore.Hide.Twin2 HashCore.Hide.Twin2.Addr FlashProve.Compiler.Twin

theorem Stable.image {X Y : Type} {p : PMF X} {res : X → PMF X} {res' : Y → PMF Y} (h : Stable p res) (ψ : X → Y) (e : ∀ x, (res x).map ψ = res' (ψ x)) : Stable (p.map ψ) res' := fun f => by
  simp only [tsum_map, ← e]; exact h _

theorem Stable.marginal {X Y : Type} {m : X × Y → ℝ≥0∞} {res : X → PMF X} (h : Stable m fun z => (res z.1).map (·, z.2)) : Stable (fun x => ∑' y, m (x, y)) res := fun f => by
  simpa only [tsum_map, ENNReal.tsum_prod', ENNReal.tsum_mul_right] using h fun z => f z.1

theorem elim_same.{u} {X : Type u} {Y : Type} (o : Option X) (y : Y) {f f' : X → Y} (h : ∀ x, o = some x → f x = f' x) : o.elim y f = o.elim y f' := by cases o; exacts [rfl, h _ rfl]

def putCopies (τ : ℕ × ℕ → Bytes) (σ : HeldKey → Bytes) : HeldKey → Bytes
  | .copy c p => τ (c, p)
  | k => σ k
def mix (σ : Salts2) (τ : (ℕ × ℕ) × ℕ → Bytes) : Salts2 := (putCopies (fun y => τ ((0, y.1), y.2)) σ.1, putCopies (fun y => τ ((1, y.1), y.2)) σ.2)
def others (σ : Salts2) : Salts2 := mix σ fun _ => []
def copies (σ : Salts2) (k : (ℕ × ℕ) × ℕ) : Bytes := if k.1.1 = 0 then σ.1 (.copy k.1.2 k.2) else if k.1.1 = 1 then σ.2 (.copy k.1.2 k.2) else []
theorem mix_split (σ : Salts2) : mix (others σ) (copies σ) = σ := Prod.ext (funext fun k => by cases k <;> rfl) (funext fun k => by cases k <;> rfl)

variable {Safeguard Verdict : Type} {T : ServiceTypes} {Secrets Report : Type} {Tape : T.Mode → Type}
  {protocol : T.Mode → Protocol T.Weights Safeguard Verdict} (honest : Honest protocol Secrets Tape Report) (keys : List HeldKey) (secrets : Secrets) (string : List Bytes)

abbrev Ghost (T : ServiceTypes) : Type := Drawn (T.Randomness × (Bytes × Bytes) × Salts2) (ℕ × ℕ) At

def heldAt (g : Ghost T) := saltBoth honest keys (mix g.1.2.2 g.2.1) (heldOf honest secrets string g.2.2 g.1.1)
def fileAt (g : Ghost T) := startFiledV honest string g.2.2 (heldAt honest keys secrets string g) g.1.2.1
def okAt (g : Ghost T) : Prop := g.1.1 ∈ (lawOf honest.sample).support ∧ startOk honest g.2.2 (heldAt honest keys secrets string g).1
def shelfAt (g : Ghost T) : Shelf := shelfOf g.2.2 (mix g.1.2.2 g.2.1) (noTrees (fileAt honest keys secrets string g).result.2.2.kept)

/-- The ghosts agree but for labels and salts of copies that P doesn't show. -/
structure Tw (P : ℕ × ℕ → Finset ℕ) (g g' : Ghost T) : Prop where
  fst : g'.1 = g.1
  off : ∀ a, (∀ s c b, a ≠ .copy s c b) → g'.2.2 a = g.2.2 a
  lab : ∀ s c l, HashCore.Hide.Twin2.Seen (copyShape (protocol honest.first) s) (P (s, c)) l → g'.2.2 (.copy s c (l.ad 0)) = g.2.2 (.copy s c (l.ad 0))
  salt : ∀ s c, ∀ p ∈ P (s, c), g'.2.1 ((s, c), p) = g.2.1 ((s, c), p)

variable {honest keys secrets string} {P : ℕ × ℕ → Finset ℕ} {g g' : Ghost T}

theorem Tw.symm (h : Tw honest P g g') : Tw honest P g' g := ⟨h.fst.symm, fun a z => (h.off a z).symm, fun s c l z => (h.lab s c l z).symm, fun s c p z => (h.salt s c p z).symm⟩

theorem Tw.coins (h : Tw honest P g g') : coinsAt honest g'.2.2 = coinsAt honest g.2.2 := funext fun s => by
  simp only [coinsAt, coinsOf, show TL.of g'.2.2 (At.anchor s) 0 = TL.of g.2.2 (At.anchor s) 0 from TL.of_congr fun l => h.off _ nofun, fun a => h.off (.sample s a) nofun, fun a => h.off (.proof s false a) nofun]

theorem Tw.ok (h : Tw honest P g g') (ok : okAt honest keys secrets string g) : okAt honest keys secrets string g' := by
  refine ⟨h.fst ▸ ok.1, fun ⟨H, i⟩ m => ?_⟩
  have ok := fun H m => ok.2 (H, i) (List.mem_zipIdx_iff_getElem?.2 m)
  have m := List.mem_zipIdx_iff_getElem?.1 m
  simp only [heldAt, saltBoth, heldOf, h.coins, h.fst, List.getElem?_modify] at m ok
  cases e : (List.map Held.trim (honest.held honest.first secrets string (coinsAt honest g.2.2) g.1.1))[i]? with
  | none => simp [e] at m
  | some H₀ =>
    simp only [e, Option.map_eq_map, Option.map_some, Option.some.injEq, forall_eq'] at m ok
    subst m
    obtain _ | _ | i := i
    · exact played_rows h.off (fun k z => by cases k <;> first | rfl | exact absurd rfl (z _ _)) ok
    · exact played_rows h.off (fun k z => by cases k <;> first | rfl | exact absurd rfl (z _ _)) ok
    · have t : tossesAt g'.2.2 (At.proof (i + 2) false) = tossesAt g.2.2 (At.proof (i + 2) false) := funext₂ fun _ _ => h.off _ nofun
      have e : heldPlay g'.2.2 (i + 2) H₀ = heldPlay g.2.2 (i + 2) H₀ := by rw [heldPlay, t]; rfl
      replace ok : Played g.2.2 (i + 2) H₀ := ok
      show Played g'.2.2 (i + 2) H₀
      exact ⟨ok.regular, by rw [e, ← finds_blind, finds_congr (ω := g.2.2) fun _ _ => h.off (.proof _ false _) nofun]; exact ok.finds, (congrArg (·.result.2) e).trans ok.kept⟩

theorem Tw.shown (h : Tw honest P g g') (o hashes) : keptJ (protocol honest.first) string g'.2.2 (mix g'.1.2.2 g'.2.1) o hashes = keptJ (protocol honest.first) string g.2.2 (mix g.1.2.2 g.2.1) o hashes ∧
    nowJ (protocol honest.first) g'.2.2 (mix g'.1.2.2 g'.2.1) o hashes = nowJ (protocol honest.first) g.2.2 (mix g.1.2.2 g.2.1) o hashes := by
  have root : ∀ {Secret : Type} s (part : Committed (protocol honest.first).Name Secret), part.copy.2 = copyShape (protocol honest.first) s → copyRootAt g'.2.2 s part = copyRootAt g.2.2 s part := fun s part e => funext fun c => by
    rw [copyRootAt, copyRootAt, e, TL.root_seen fun l z => (TL.at_of ..).trans ((h.lab s _ l z).trans (TL.at_of ..).symm)]
  have a := fun x => shown_rows (σ := (mix g.1.2.2 g.2.1).1) (σ' := (mix g'.1.2.2 g'.2.1).1) 0 (protocol honest.first).model hashes.1 x h.off (root 0 _ rfl)
    fun k z => by rw [h.fst]; cases k <;> first | rfl | exact absurd rfl (z _ _)
  have b := fun part (e : (protocol honest.first).safeguard = some part) x => shown_rows (σ := (mix g.1.2.2 g.2.1).2) (σ' := (mix g'.1.2.2 g'.2.1).2) 1 part hashes.2 x h.off
    (root 1 _ (by simp [copyShape, e])) fun k z => by rw [h.fst]; cases k <;> first | rfl | exact absurd rfl (z _ _)
  exact ⟨congrArg (ranged _) (congrArg₂ (Kept.mk · · string hashes.1) (elim_same _ _ fun x _ => (a x).1) (elim_same _ _ fun part e => elim_same _ _ fun x _ => (b part e x).1)),
    congrArg₂ (· ++ ·) (elim_same _ _ fun x _ => (a x).2) (elim_same _ _ fun part e => elim_same _ _ fun x _ => (b part e x).2)⟩

variable {admits sizes} (small : honest.Small admits sizes) (starts : honest.Starts secrets string) (covers : Covers keys (protocol honest.first).model.copies sizes.oracles)
include small starts covers

theorem shelved_at (ok : okAt honest keys secrets string g) : let file := fileAt honest keys secrets string g
    let o := cutAt (fun _ _ => ∅) (honest.offline honest.first secrets string (coinsAt honest g.2.2) g.1.1)
    Shelved honest file.result.2.2 (shelfAt honest keys secrets string g) secrets string (coinsAt honest g.2.2) g.1.1 ∧
      noTrees file.result.2.2.kept = keptJ (protocol honest.first) string g.2.2 (mix g.1.2.2 g.2.1) o g.1.2.1 ∧ file.now.Perm (nowJ (protocol honest.first) g.2.2 (mix g.1.2.2 g.2.1) o g.1.2.1) := by
  obtain ⟨-, files, now, on⟩ := both_shown (protocol honest.first) string g.2.2 (mix g.1.2.2 g.2.1) g.1.2.1 (honest.committers honest.first secrets g.1.1) covers
    (fit_of honest string secrets small starts ok.1 _) ok.2
  have all := fun mode c a (b : c ≤ (protocol mode).model.copies) => (congrArg (fun x : Σ p : Protocol T.Weights Safeguard Verdict, p.Committers => OnShelf x.1 string x.2 (coinsAt honest g.2.2) _ _ _ c)
    (small.oneRelease mode secrets g.1.1)).mpr (on c a ((congrArg (·.1.model.copies) (small.oneRelease mode secrets g.1.1) :) ▸ b))
  exact ⟨⟨rfl, rfl, rfl, fun mode c a b => (all mode c a b).1, fun mode c a b => (all mode c a b).2.1, fun mode c a b => (all mode c a b).2.2⟩, files, now⟩

/-- **Twins publish the same.** -/
theorem Tw.files (h : Tw honest P g g') (ok : okAt honest keys secrets string g) :
    noTrees (fileAt honest keys secrets string g').result.2.2.kept = noTrees (fileAt honest keys secrets string g).result.2.2.kept ∧
      ∀ e, e ∈ (fileAt honest keys secrets string g').now ↔ e ∈ (fileAt honest keys secrets string g).now := by
  obtain ⟨-, a, b⟩ := shelved_at small starts covers ok
  obtain ⟨-, a', b'⟩ := shelved_at small starts covers (h.ok ok)
  rw [h.coins, show g'.1.1 = g.1.1 from congrArg (·.1) h.fst, show g'.1.2.1 = g.1.2.1 from congrArg (·.2.1) h.fst] at a' b'
  exact ⟨a'.trans ((h.shown ..).1.trans a.symm), fun e => b'.mem_iff.trans (by rw [(h.shown (string := string) ..).2]; exact b.mem_iff.symm)⟩

end FlashProve.Compiler.Twin2
