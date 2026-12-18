-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The declarations between stages with houses, for every judge. -/
import Floats.Taken
import Mixed.RunTwins
import Mixed.Letting
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy.Ho
open List Bfloat Direct.Ho
variable [Setting] [Unclassed] [Bfloat] {s : Floats.V × Lodging.V} {d : Descent.V} {w : All} {x z : Plan.V} {S : Sites.V} {r : Relation.V} {rooted loose : List ℕ}
theorem wp_declaring' [Judge] {α β} {m : XV α} {f : α → XV β} {P Q} (h : Gives (m S r) w.2.s.count P) (g : ∀ y n, w.2.s.count ≤ n → P y n →
    wp (declaring (f y.1.1)) ((y.1.2, y.2), s, d, w.more w.2.d.links n) Q) : wp (declaring (m >>= f)) ((S, r), s, d, w) Q := fun goal k a =>
  h.wp (C := fun y t => ∃ n, _ ∧ _ ∧ t = _) (fun _ n u v => ⟨n, u, v, rfl⟩) goal _ fun y _ ⟨n, u, v, e⟩ => e ▸ g y n u v goal k a
theorem wp_declaring [Judge] {β} {m : XV β} {P Q} (h : Gives (m S r) w.2.s.count P) (g : ∀ y n, w.2.s.count ≤ n → P y n →
    Q y.1.1 ((y.1.2, y.2), s, d, w.more w.2.d.links n)) : wp (declaring m) ((S, r), s, d, w) Q :=
  wp_state.2 (wp_bind (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (wp_lift (h.wp fun y n a b => by exact wp_pure (g y n a b))))))))))
variable {X : Bill} (R : X.Ready) [Judge]
include R
variable (B : X.Book S r w)
include B
theorem wp_completed (T : X.Staged rooted loose x) : wp (declaring (Plan.completed.V x)) ((S, r), s, d, w) fun y p => ∃ S' r' n numbers,
    p = ((S', r'), s, d, w.more w.2.d.links n) ∧ w.2.s.count ≤ n ∧ Completed x S r w.2.s.count n y.1 numbers ∧ y.2 = ids S.copies ∧
    (ids (r.tables ++ numbers)).Nodup ∧ X.Book S' r' p.2.2.2 ∧ r'.tables = [] ∧ S'.copies = [] ∧ S'.named = S.named ∧ S'.all = S.all := by
  refine wp_declaring (gives_completed R.plated T B.between (fun i m => (R.here T i m).trans_le B.count) (forall_mem_map.2 fun t m u => ?_)) ?_
  · obtain ⟨y, u, e⟩ := mem_map.1 u; exact (R.low.2.1 y u).not_ge (e ▸ B.seconds t m)
  rintro ⟨⟨y, _⟩, r'⟩ n le ⟨⟨numbers, C⟩, e, b, none, _, rfl⟩
  refine ⟨_, _, n, numbers, rfl, le, C, e, ?_, ⟨b, B.count.trans le, by simp [show r'.tables = [] from none], B.sites, B.named, B.sub, B.short⟩, none, rfl, rfl, rfl⟩
  rw [ids, map_append]
  exact nodup_append.2 ⟨B.between.numbered.1, C.nodup, forall_mem_map.2 fun t m => forall_mem_map.2 fun u k =>
    ((B.between.numbered.2 t m).trans_le (C.tables u k).2.2.1).ne⟩
theorem wp_takeCopies {closing ks} {P : Copy.V → Ruled.V → Prop} (ok : w.2.d.Ok)
    (of : ∀ k ∈ ks, 0 < w.2.d.queries.size ∧ k.From w.last (w.2.d.queries.size - 1) ∧ (s.2.bits = none → k.Of w.last.toFolded.tables w.last.g (w.2.d.queries.size - 1)) ∧ k.whole.id < w.2.s.count ∧
      ∀ y ∈ closing, some y.id = k.source.map (·.id) → X.Origin k y ∧ P k y) (J : List Copy.V → Sites.V → Relation.V → Prop) (start : J [] S r)
    (step : ∀ done k S r n y far σ c z more S' r', k ∈ ks → X.Origin k y ∧ P k y → J done S r → Between X.all S r n → w.2.s.count ≤ n ∧ n ≤ z.id →
      Copied X.first X.all y far σ c z more → LeadingBy w.last k y c.toGrid far σ → c.toGrid.table = k.whole →
      S'.all = more ++ S.all ∧ S'.copies = S.copies ++ [c] ∧ r'.tables = r.tables ++ [z] → J (done ++ [k]) S' r') :
    wp (takeCopies.V closing ks) ((S, r), s, d, w) fun _ p => ∃ S' r' links n, p = ((S', r'), s, d, w.more links n) ∧ w.2.s.count ≤ n ∧
      p.2.2.2.2.d.Ok ∧ w.2.d.links ⊆ links ∧ X.Book S' r' p.2.2.2 ∧ J ks S' r' := by
  refine wp_forM (fun ks p => ∃ S' r' links n, p = ((S', r'), s, d, w.more links n) ∧ w.2.s.count ≤ n ∧
    p.2.2.2.2.d.Ok ∧ w.2.d.links ⊆ links ∧ X.Book S' r' p.2.2.2 ∧ J ks S' r') ⟨_, _, _, _, rfl, le_rfl, ok, Subset.refl _, B, start⟩ ?_
  rintro done k rest _ rfl ⟨S, r, links, n, rfl, le, ok, sub, B, j⟩
  have m : k ∈ done ++ k :: rest := by simp
  obtain ⟨pos, F, O, lt, src⟩ := of k m
  refine wp_elim (fun _ => by wp_step) fun y e => ?_
  have o := src y (mem_of_find?_eq_some e) (of_decide_eq_true (find?_some e :)); obtain ⟨⟨u, free, card, its⟩, -⟩ := id o
  have G := (R.plated.tables y u).1
  have last := Nat.sub_one_lt pos.ne'
  refine wp_then (P := fun z p => ∃ q n', n ≤ n' ∧ p = ((S, r), s, d, w.more (z.1.2.toP :: links) n') ∧ (w.more (z.1.2.toP :: links) n').2.d.Ok ∧ z.2 = [] ∧
    q.stage = w.2.d.queries.size - 1 ∧ z.1.1.table = k.whole ∧ Links w.last z.1.2 q z.1.1 y.toGrid ∧ z.1.1.card = y.toGrid.card ∧
    ∃ far σ, Leads z.1.2 z.1.1 y.toGrid far σ ∧ LeadingBy w.last k y z.1.1 far σ) (wp_lift (wp_either (fun e => wp_map (wp_lift (wp_lift (wp_mono
      (wp_linkOf ok last (O e) its G.grid) ?_)))) fun _ => wp_lift (wp_lift (wp_lift (wp_lift (wp_mono (wp_housedLink ok last F its free G (card ▸ R.cards)) ?_)))))) ?_
  · rintro ⟨t, link⟩ _ ⟨q, n', le', rfl, ok', one, whole, L⟩
    obtain ⟨card', far, σ, leads, leading⟩ := L.leads (card ▸ R.cards) (ok.1 _ (get_mem last)) (O e) its one whole G
    exact ⟨q, n', le', rfl, ok', rfl, (Of.mem (O e) (one ▸ mem_singleton_self _)).2.1, whole, L, card', far, σ, leads, leading.by (O e)⟩
  · rintro _ _ ⟨q, n', le', rfl, z⟩; exact ⟨q, n', le', rfl, z⟩
  rintro ⟨⟨t, link⟩, _⟩ _ ⟨q, n', le', rfl, ok', rfl, stage, whole, L, card', far, σ, leads, leading⟩
  obtain ⟨old, all, high⟩ := B.sites; have count := B.count
  dsimp only at *
  refine wp_declaring' (w := w.more _ n') (gives_copySites R.plated u free (card'.trans card) (B.between.later le') ?_ leads ?_) ?_
  · rw [all, Site.on.V, filter_append, filter_eq_nil_iff.2 fun v c => by simpa using ((R.low.2.1 y u).trans_le (high v c)).ne']; rfl
  · exact forall_mem_cons.2 ⟨whole ▸ lt.trans_le (le.trans le'), forall_mem_map.2 fun v c => (R.low.2.1 v c).trans_le (count.trans le')⟩
  rintro ⟨⟨c, _⟩, _⟩ n'' le'' ⟨z, more, g, C, rfl, new, rfl, rfl, b⟩
  refine fun _ _ a => a _ _ ⟨_, _, _, n'', rfl, le.trans (le'.trans le''), ok', Subset.trans sub (subset_cons_self ..), ⟨b _, count.trans (le'.trans le''),
    forall_mem_append.2 ⟨B.seconds, forall_mem_singleton.2 (count.trans (le'.trans new))⟩, ⟨more ++ old, by simp [all], forall_mem_append.2
      ⟨fun v c => C.its v c ▸ count.trans (le'.trans new), high⟩⟩, forall_mem_cons.2 ⟨.inr ⟨q, c.toGrid, y.toGrid, ?_⟩, B.named⟩, Subset.trans B.sub (subset_cons_self ..),
      forall_mem_cons.2 ⟨.inr fun θ η i => by rw [← val_atom, leads.val θ η i]; split; exacts [⟨2 ^ 133, by norm_num; decide +kernel⟩, ⟨0, by simp⟩], B.short⟩⟩,
    step _ _ _ _ _ _ _ _ _ _ _ _ _ m o j B.between ⟨le, le'.trans new⟩ C leading whole ⟨rfl, rfl, rfl⟩⟩
  rw [stage]; exact ⟨last, L⟩
end Readable.Direct.Dy.Ho
