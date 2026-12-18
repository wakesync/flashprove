-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The honest prover fills new regions. -/
import Direct.InRegions
import Direct.HonestStageKit
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open List
variable [Setting] {A : Aim} {a : Spot'} {g : Aside} {r : Hid → F}
theorem hp_inRegions {tables hashed} (st : a.Stands g r) (rows : a.w.1.Open (· < a.s.count)) (ok : Enter tables g.base) :
    hp A (inRegions.V tables hashed) a.w a.L fun out w L => ∃ new s, w = All.withO ({ a.w.1 with regions := new ++ a.w.1.regions }, a.w.2) a.o s ∧
      a.Till g ⟨w, L, a.ν⟩ g r ∧ Quartered a.w.1.regions new a.w.2.b a.s.count hashed tables out := by
  let _ := A.judge; obtain ⟨_, _, fine⟩ := st.1.sure.shape
  refine on_inRegions st.1.plain.1 st.1.base fine.state.1 ok (⟨[], _, rfl, st.till, ·⟩) fun new s out gains h d => hp_ghost ⟨new, s, rfl, ?_, d⟩
  have tab i x : (a.L.mind.pages new).tabs x i = (new.find? (·.id = i)).elim (a.θ x i) (·.gather (a.θ x)) := by simp [Mind.pages, Mind.tabs]; rfl
  have t := st.newTables gains (f := Mind.pages new) (fun n m => Function.update_of_ne (by rintro rfl; simp at m) ..)
    (fun i lt => funext fun x => (tab i x).trans (by rw [find?_eq_none.2 fun R m => by simpa using (lt.trans_le (d.fresh R m).1).ne']; rfl))
    (fun x y e => funext fun i => by rw [tab, tab, show a.θ x = a.θ y from st.1.tables x y e]) rows
  refine t.trans (t.2.books ⟨h, forall_mem_append.2 ⟨fun R m x => (tab ..).trans ?_, t.2.1.plain.2⟩⟩ (fun _ _ => id) ⟨rfl, rfl⟩)
  have mem {R} (m : R ∈ new) := mem_append_right a.w.1.regionCopies (mem_append_left a.w.1.regions m)
  rw [(find_one fun _ u _ v p q => one_region h.apart (mem u) (mem v) (mem_cons.2 (.inl (of_decide_eq_true p).symm))
    (mem_cons.2 (.inl (of_decide_eq_true q).symm))).2 ⟨m, by simp⟩]
  exact (Fine.gather_congr (h.each R (mem m)).1 (forall_mem_map.2 fun u k => t.1.tables _ ((ok.own (h.each R (mem m)).1.classed u ((d.fresh R m).2.2.1 k)).2.trans_le st.1.base) x)).symm
end Readable.Direct
