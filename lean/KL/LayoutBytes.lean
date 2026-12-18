-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LayoutBytes.lean: the bytes of a layout. No two layouts have the same. -/
import KL.Bridge
namespace KL.Bridge
open Spec FlashProve

/-- Bytes that show where they end. -/
class Coded (α : Type) where
  code : α → List UInt8
  apart : ∀ {a b x y}, code a ++ x = code b ++ y → a = b ∧ x = y
export Coded (code)
theorem code_inj {α : Type} [Coded α] {a b : α} (h : code a = code b) : a = b := (Coded.apart (x := []) (y := []) (by simpa using h)).1
/-- Seven bits a byte, the lowest first. -/
def sevens (n : ℕ) : List UInt8 := if n < 128 then [n.toUInt8] else (128 + n % 128).toUInt8 :: sevens (n / 128)
theorem sevens_apart (a : ℕ) : ∀ {b x y}, sevens a ++ x = sevens b ++ y → a = b ∧ x = y := by
  induction a using Nat.strongRecOn with | _ a ih =>
  intro b x y h
  rw [sevens.eq_1 a, sevens.eq_1 b] at h
  split_ifs at h <;> obtain ⟨k, h⟩ := List.cons.inj h <;> replace k := congrArg UInt8.toNat k <;> simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat'] at k
  exacts [⟨by omega, h⟩, by omega, by omega, (ih _ (by omega) h).imp_left (by omega)]
instance : Coded ℕ := ⟨sevens, sevens_apart _⟩
instance {α β : Type} [Coded α] [Coded β] : Coded (α × β) := ⟨fun q => code q.1 ++ code q.2, fun h => by
  rw [List.append_assoc, List.append_assoc] at h; obtain ⟨a, h⟩ := Coded.apart h; exact (Coded.apart h).imp_left (Prod.ext a)⟩
instance {α : Type} [Coded α] : Coded (List α) := ⟨fun l => code l.length ++ l.flatMap code, fun {a b x y} h => by
  rw [List.append_assoc, List.append_assoc] at h; obtain ⟨n, k⟩ := Coded.apart h; clear h; have h := k; clear k
  induction a generalizing b with
  | nil => cases b; exacts [⟨rfl, h⟩, by cases n]
  | cons u a ih =>
    cases b; · cases n
    simp only [List.flatMap_cons, List.append_assoc] at h; obtain ⟨rfl, k⟩ := Coded.apart h; exact (ih (Nat.succ.inj n) k).imp_left (congrArg _)⟩
@[reducible] def Coded.via {α β : Type} [Coded β] (f : α → β) (h : f.Injective) : Coded α := ⟨(code <| f ·), fun k => (Coded.apart k).imp_left (h ·)⟩
instance : Coded ℤ := .via (fun z => (z.toNat, (-z).toNat)) fun a b h => by simp only [Prod.mk.injEq] at h; omega
instance : Coded String := .via (·.toList.map Char.toNat) fun _ _ h => String.toList_inj.1 (List.map_injective_iff.2 (fun _ _ => Char.toNat_inj.1) h)
instance : Coded Var := .via (fun v => (v.top, v.name)) fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa using h
instance : Coded Aff := .via (fun a => (a.c, a.ms)) fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa using h
instance : Coded Head := .via (β := List ℕ) (fun | .leaf a => [0, a] | .power a => [1, a] | .vec k => [2, k.1, k.2] | .pow k i => [3, k.1, k.2, i] | .bit k j => [4, k.1, k.2, j] | .tie n => [5, n])
  fun a b h => by cases a <;> cases b <;> simp_all [Prod.ext_iff]
instance : Coded Term := .via (fun t => (t.coef, t.bound, t.fs)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by simpa using h
instance : Coded Nm := .via (fun n => (n.kind.ctorIdx, n.layer, n.key)) fun ⟨a, _, _⟩ ⟨b, _, _⟩ h => by cases a <;> cases b <;> simp_all [Kind.ctorIdx]
instance : Coded Entry := .via (fun x => (x.n, x.groups, x.body)) fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by simpa using h

/-- Each branch's tensors of one kind. -/
def Layout.only (L : Layout) (kind : Kind) : List (List Entry) := L.laid.map (·.filter (·.n.kind = kind))
/-- All that a commitment's reading rests on: the code, rows and tail, the number of branches, their tensors, and for the weights the word. -/
def Layout.bytes (L : Layout) (kind : Kind) (C : Code) (rows tail branches : ℕ) : List UInt8 :=
  code ([C.n, C.len, C.e, C.slack, C.skip, rows, tail, branches], L.only kind, if kind = .weight then L.word else [])
variable {p : ℕ} [Big p] {L L' : Layout} {kind : Kind}
theorem tensors_only (h : L.only kind = L'.only kind) (d) (s : List ℕ → ZMod p) : tensors kind (L.laid.getD d []) s = tensors kind (L'.laid.getD d []) s := by
  have a (L : Layout) : tensors kind (L.laid.getD d []) s = tensors kind ((L.only kind).getD d []) s := by
    funext i key l
    rw [Layout.only, show [] = List.filter (fun x : Entry => x.n.kind = kind) [] from rfl, List.getD_map]
    simp only [tensors, read, List.find?_filter]
    congr 3; funext x; by_cases c : x.n = ⟨kind, i, key⟩ <;> simp [c]
  rw [a, a, h]
theorem Layout.bytes_inj {C C' r r' t t' b b'} (h : L.bytes kind C r t b = L'.bytes kind C' r' t' b') : C = C' ∧ r = r' ∧ t = t' ∧ b = b' ∧ L.only kind = L'.only kind ∧ (kind = .weight → L.word = L'.word) := by
  have := code_inj h
  simp only [Prod.mk.injEq, List.cons.injEq] at this
  exact ⟨by cases C; cases C'; simp_all, this.1.2.2.2.2.2.1, this.1.2.2.2.2.2.2.1, this.1.2.2.2.2.2.2.2.1, this.2.1, fun k => by simpa [k] using this.2.2⟩
theorem Layout.bytes_apart {C C' r r' t t' b b' x y} (h : L.bytes kind C r t b ++ x = L'.bytes kind C' r' t' b' ++ y) :
    (C = C' ∧ r = r' ∧ t = t' ∧ b = b' ∧ L.only kind = L'.only kind ∧ (kind = .weight → L.word = L'.word)) ∧ x = y := (Coded.apart h).imp_left fun k => bytes_inj (congrArg code k)
end KL.Bridge
