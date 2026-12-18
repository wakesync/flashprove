-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What a register of the machine holds. Nothing here, in Op/, Lower/ or Sound/ depends on the Rust. -/
import KL.Iop
import KL.WordMade
import KL.ThirdField
namespace FV
open HashCore.F128
open FlashProve.Compiler (Bytes)

/-- The verifier's prime field. -/
abbrev Z := ZMod p128
/-- The rings in which the verifier computes. In Op/, late h is the integers modulo 2 h + 1. A late prime is drawn anew for each proof,
so in Lower/ the number is that of the register which holds the modulus, and Base.on looks it up. G has 2 ^ 127 elements, and L their logarithms. -/
inductive Base | F | E | late (n : ℕ) | G | L
deriving DecidableEq, Repr, Inhabited, Hashable
@[reducible] def Base.K : Base → Type | .F => Z | .E => KL.E | .late h => ZMod (2 * h + 1) | .G => KL.Gf | .L => ZMod KL.ell
@[reducible] noncomputable instance (priority := low) Base.ring : (R : Base) → CommRing R.K
  | .F => (inferInstance : CommRing Z) | .E => (inferInstance : CommRing KL.E) | .late h => (inferInstance : CommRing (ZMod (2 * h + 1)))
  | .G => (inferInstance : CommRing KL.Gf) | .L => (inferInstance : CommRing (ZMod KL.ell))
/-- The element that a word of 128 bits stands for. -/
noncomputable def Base.ofWord : (R : Base) → ℕ → R.K
  | .F, n => (n : Z) | .E, n => (⟨.ofNat n, .ofNat (n / 2 ^ 64)⟩ : KL.Ef)
  | .late h, n => (n : ZMod (2 * h + 1)) | .G, n => KL.Gf.ofNat n | .L, n => (n : ZMod KL.ell)
theorem Base.ofWord_zero (R : Base) : R.ofWord 0 = 0 := by cases R <;> first | exact Nat.cast_zero | rfl
theorem Base.ofWord_one (R : Base) : R.ofWord 1 = 1 := by cases R <;> first | exact Nat.cast_one | rfl
/-- The points at which code words are evaluated. -/
noncomputable def Base.point : (R : Base) → ℕ → R.K | .F, i => KL.Word.point i | .E, i => KL.Bin.point i | _, _ => 0

/-- The transcript between two steps. The proof's bytes first..pos are read but not yet hashed, and the last step gave got. -/
structure Transcript where
  (state : Bytes) (first pos : ℕ) (got : Bytes)

/-- An instruction that Lean's verifier would refuse gives none. -/
inductive Val
  | none | prime (l : List Z) | binary (l : List KL.E) | ofBytes (l : Bytes) | numbers (l : List ℕ) | transcript (t : Transcript)
  /-- Residues modulo 2 h + 1. -/
  | residues (h : ℕ) (l : List ℕ)
  | third (l : List KL.Gf) | logs (l : List (ZMod KL.ell))
instance : Inhabited Val := ⟨.none⟩
namespace Val
def fs : Val → List Z | .prime l => l | _ => []
def es : Val → List KL.E | .binary l => l | _ => []
def bytes : Val → Bytes | .ofBytes l => l | .transcript t => t.got | _ => []
def nats : Val → List ℕ | .numbers l => l | _ => []
def rs : Val → List ℕ | .residues _ l => l | _ => []
def gs : Val → List KL.Gf | .third l => l | _ => []
def ls : Val → List (ZMod KL.ell) | .logs l => l | _ => []
/-- The modulus is 2 half + 1, and under 2 ^ 126. -/
def half (v : Val) : ℕ := (match v with | .residues h _ => h | _ => 0) % 2 ^ 125
theorem half_lt (v : Val) : v.half < 2 ^ 125 := Nat.mod_lt _ (by norm_num)
@[simp] theorem fs_prime (l) : (prime l).fs = l := rfl
@[simp] theorem es_binary (l) : (binary l).es = l := rfl
@[simp] theorem bytes_ofBytes (l) : (ofBytes l).bytes = l := rfl
@[simp] theorem bytes_transcript (t) : (transcript t).bytes = t.got := rfl
@[simp] theorem nats_numbers (l) : (numbers l).nats = l := rfl

/-! Entries, which are 0 past the end. -/
def f (v : Val) (i : ℕ) : Z := v.fs.getD i 0
noncomputable def e (v : Val) (i : ℕ) : KL.E := v.es.getD i 0
def byte (v : Val) (i : ℕ) : ℕ := (v.bytes.getD i 0).toNat
def bit (v : Val) (i : ℕ) : ℕ := v.byte (i / 8) / 2 ^ (i % 8) % 2
def nat (v : Val) (i : ℕ) : ℕ := v.nats.getD i 0
noncomputable def tab (v : Val) : (R : Base) → ℕ → R.K
  | .F => v.f | .E => v.e | .G => (v.gs.getD · 0) | .L => (v.ls.getD · 0)
  | .late h => fun i => (v.rs.getD i 0 : ZMod (2 * h + 1))
@[simp] theorem tab_F (v : Val) : v.tab .F = v.f := rfl
@[simp] theorem tab_E (v : Val) : v.tab .E = v.e := rfl
theorem byte_lt (v : Val) (i) : v.byte i < 256 := UInt8.toNat_lt _

/-- The table g 0, ..., g (n - 1). -/
def table : (R : Base) → ℕ → (ℕ → R.K) → Val
  | .F, n, g => .prime ((List.range n).map g) | .E, n, g => .binary ((List.range n).map g)
  | .late h, n, g => .residues h ((List.range n).map fun i => ZMod.val (g i))
  | .G, n, g => .third ((List.range n).map g) | .L, n, g => .logs ((List.range n).map g)
theorem tab_table {R n i} (g) (h : i < n) : (table R n g).tab R i = g i := by cases R <;> simp [table, tab, f, e, rs, gs, ls, h]
theorem f_table {n i} (g) (h : i < n) : (table .F n g).f i = g i := tab_table (R := .F) g h
theorem e_table {n i} (g) (h : i < n) : (table .E n g).e i = g i := tab_table (R := .E) g h
end Val

/-- The number of a register. -/
abbrev Reg := ℕ
/-- The values of all registers. -/
abbrev Values := Reg → Val
@[reducible] def Base.on (R : Base) (ν : Values) : Base := match R with | .F => .F | .E => .E | .late q => .late (ν q).half | .G => .G | .L => .L
end FV
