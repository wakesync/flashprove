-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A late claim inside the claim over the prime. -/
import Modular.Logic
noncomputable section
open scoped Classical
namespace Readable.Direct
namespace Mod
variable [Setting] {α β γ : Type} {ω : World}
def State.start (s : Direct.State) : State := { s with known := 0, terms := 0, aged := 0, gains := [] }
def State.Empty (t : State) : Prop := t.terms = 0 ∧ t.aged = 0
def State.back (t : State) (s : Direct.State) : Direct.State := { s with count := t.count, unread := t.unread, opened := t.opened, pending := t.pending }
theorem State.fine_start (s) : (State.start s).Fine := fun _ => by simpa [start] using show Lin (0 : Values → F) from Lin.zero
theorem State.worth_start (s μ) : (State.start s).worth μ = 0 := by simp [start, worth]
theorem State.Empty.worth {t : State} (h : t.Empty) (μ) : t.worth μ = t.known := by simp [State.worth, h.1, h.2]
/-- m runs modulo q, and its result has a meaning over the prime. -/
def Hands [Direct.Sem α β] (ω : World) (m : P α) (v : V β) : Prop := @Acts _ _ _ (.of α) ω m v
theorem returns [Sem α γ] [Direct.Sem α β] {m : P α} {v : V γ} (f : γ → β) (h : den ω m v) (g : ∀ ω (a : α) b, den ω a b → Direct.den ω a (f b)) :
    Hands ω m (f <$> v) := fun _ le _ _ _ _ _ _ _ means run go => h _ le _ _ _ _ _ _ _ means run fun _ l _ _ d => go _ l _ _ (g _ _ _ d)
end Mod
variable [Setting] {α β : Type} {ω : World} {q : LeafV} {s : State}
@[reducible] def lateAt (modulus : Values) (number : ℕ) : Mod.Setting := { modulus, number }
def V.modulo (q : LeafV) (v : ∀ n, @Mod.V (lateAt q n) β) : V β := fun k s => .any fun l => letI := lateAt q l.sum
  v l.sum (fun b t => if t.Empty then k b (t.back s) else .fail) (.start s)
theorem den_modulo [Sem α β] {x : Leaf} {m : P α} {v} (h : den ω x q) (g : ∀ n, @Mod.Hands (lateAt q n) _ _ _ ω m (v n)) :
    den ω (modulo x m) (V.modulo q v) := by
  intro ω le s st a s' k last result means run go
  ran [modulo] at run; obtain ⟨two, one, _, t, run, terms, older, rfl, rfl⟩ := run
  let _ := lateAt q x.id; have h := Sem.mono le h
  have := fun k a => g x.id ω le _ (.start st) _ _ k last result a run
  refine .any [x.id] (this _ ⟨?_, _, ⟨rfl, rfl, Nat.le_add_left ..⟩, ⟨rfl, two, h.2.1.2.1, h.2.2⟩, ⟨[], .nil, rfl⟩,
    fun _ => ⟨[], .nil, fun _ => rfl⟩, ⟨[], rfl, rfl, .nil⟩, one, rfl⟩ fun ω' l b u d ⟨n, z, i⟩ => ?_)
  · exact { means with plain := ⟨rfl, means.plain.2.1, means.plain.2.2.1, rfl, means.plain.2.2.2.2⟩, reached _ := rfl
                       known := ⟨[], .nil, rfl⟩, terms _ := ⟨[], .nil, fun _ => rfl⟩ }
  have none {T : Terms} {w : ℕ × ℕ →₀ _} (e : T.isEmpty) (h : ∀ k, Mod.Sums ω' (T.getD k #[]).toList (w k)) : w = 0 := Finsupp.ext fun k => by
    obtain ⟨_, d, v⟩ := h k; rw [Assoc.getD, T.isEmpty_iff.1 e] at d; cases d; exact funext fun y => (v y).symm
  have aged : u.aged = 0 := by
    obtain ⟨p, -, v, d⟩ := i.older; rw [i.late.1] at older
    refine v ▸ List.sum_eq_zero (List.forall_mem_map.2 fun y c => ?_)
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem c
    rw [show p[j].2 = 0 from none (List.all_eq_true.1 older _ (List.getElem_mem _)) (d.get (d.length_eq ▸ lt) lt).2, smul_zero]
  rw [if_pos ⟨none terms i.terms, aged⟩]
  exact go _ l _ _ d { n with
    reached := means.reached, known := means.known.imp fun _ => .imp_left (Sem.mono l)
    terms k := (means.terms k).imp fun _ => .imp_left (Sem.mono l) }
theorem wp_modulo [Judge] {v : ∀ n, @Mod.V (lateAt q n) β} {Q} (h : ∀ n, letI := lateAt q n
    wp (v n) (.start s) fun b t => t.Empty → Q b (t.back s)) : wp (V.modulo q v) s Q :=
  fun _ _ a => Judge.any fun _ => h _ _ _ fun _ _ u => holds_ite fun e => a _ _ (u e)
omit [Setting] in
/-- The claim over the prime is as it was. -/
theorem State.Fine.back [Mod.Setting] {s : State} {t : Mod.State} (h : s.Fine) (count : s.count ≤ t.count) (pending : t.pending = s.pending) :
    Gains s (t.back s) 0 := by rw [Mod.State.back, pending]; exact (h.more count).to_at _ _
end Readable.Direct
