-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The proofs of TopTwin.lean. -/
import FV.Gen.Funs
import FV.Lower.Twin
import FV.Proof.Guarantee
import KL.FinalRequestRoot
import KL.FinalRootOnceExit
namespace FV.Twin
open KL.Klv
open KL.Hash (blake)
open Quick.Run (L)
open FlashProve.Compiler (number)

theorem mark_eq : KL.Bond.main = KL.Shell.start (@KL.Bond.run ⟨Note.twinMark⟩) := rfl

open Aeneas Aeneas.Std Result Tie in
theorem verify_spec (programs own root) (given : fv.files.Batch) : fv.twin.verify programs own root given ⦃ _ =>
    given.clients.val.length = 1 ∧ ∃ head head' last, fv.once.check programs.weights.deref own = .ok head ∧ fv.once.check programs.safeguard.deref root = .ok head' ∧
      fv.batch.unlisted programs.batch.deref head.deref head'.deref given = .ok last ⦄ok := by
  unfold fv.twin.verify
  ob o_assert _ => _ one
  ob o_any _ => head first
  ob o_any _ => head' second
  ob o_any _ => last third
  exact fun _ _ => ⟨by scalar_tac, _, _, _, first, second, third⟩

theorem bind_some {α β : Type} {x : KL.File.Cur α} {f : α → KL.File.Cur β} {o r} (h : (x >>= f) o = some r) : ∃ a, x o = some a ∧ f a.1 a.2 = some r :=
  Option.bind_eq_some_iff.1 h
theorem takeL_some {f n o a} (h : KL.File.takeL f n o = some a) : a = (((L f).drop o).take n, o + n) := by
  obtain ⟨_, e, ⟨⟩⟩ := bind_some h
  obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
  simp [KL.File.L_cut]

theorem receipt_slot {V H slots masks} {q : _ × KL.File.Tests V} {prompt output f} (h : (KL.File.receipt H slots masks q prompt output f).isSome) :
    number (((L f).drop 1).take 4) < slots := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨_, h, -⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, form, h⟩ := bind_some h; cases takeL_some form
  obtain ⟨_, slot, h⟩ := bind_some h; cases takeL_some slot
  iterate 4 obtain ⟨_, -, h⟩ := bind_some h
  obtain ⟨_, path, -⟩ := bind_some h
  obtain ⟨_, under, -⟩ := bind_some path
  by_contra other
  rw [guard, if_neg (by simpa using other)] at under; cases under

/-- On a twin's file, a yes of Klv.onSealed is the answer of Kept.run. -/
theorem run_eq {k : Kept} (bare : k.papers.root = []) (whole : k.papers.lists = []) {c c' f links places client evidence} :
    let said := onSealed false (some (k, k.heads false c c' f links (k.papers.lists.isEmpty ∧ links = (none, none)))) f.batch places [client] evidence
    said.1 = [true] → k.run false c c' f none (some links) [client] evidence = said := by
  have heads : k.heads false c c' f links (k.papers.lists.isEmpty ∧ links = (none, none)) = k.heads false c c' f links false := by
    by_cases p : k.papers.lists.isEmpty ∧ links = (none, none); swap; rw [decide_eq_false p]
    rw [decide_eq_true p, p.2]
    simp only [Kept.heads, if_true, Bool.false_eq_true, if_false, KL.Cards.Packed.unlinked (q := once _ false _ _ _) fun _ k => if_neg k]
  have rooted : k.papers.rooted = id := funext fun _ => by simp [Papers.rooted, bare]
  rw [heads]
  simp only [onSealed, onOpened, Option.map_some, rooted, Option.map_id, id, Option.filter_some, List.isEmpty_iff.2 whole]
  cases places
  · intro; rfl
  · simp

attribute [local irreducible] readKept blake in
theorem agrees {sealed own root given} {programs : fv.files.Programs}
    (lowers : lowerTwin sealed = .ok ⟨file programs.weights, file programs.safeguard, file programs.batch⟩)
    (yes : fv.twin.verify programs own root given = .ok ()) : ∃ client, given.clients.val = [client] ∧
      KL.Bond.onKept false false root.commitment own.commitment ⟨given.shared own root, (own.link.map file, root.link.map file), client.asked.client, [file client.opening]⟩
        (blake false sealed) sealed = true := by
  obtain ⟨single, head, head', _, one, two, three⟩ := verify_spec _ _ _ _ _ yes
  obtain ⟨client, single⟩ := List.length_eq_one_iff.1 single
  unfold lowerTwin at lowers
  split at lowers; swap; cases lowers
  rename_i form
  obtain ⟨k, read, -, accepts⟩ := Guarantee.lowered lowers
  obtain ⟨-, places, found, -, said, met, -⟩ := (accepts _ _ _ _ _ one two).1 three
  simp only [read, Option.all_some, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at form
  obtain ⟨receipt, opening⟩ := met client (single ▸ .head _)
  have slot : client.asked.veiled.slot = 0 := Nat.lt_one_iff.1 (form.2 ▸ receipt_slot (Option.isSome_of_mem receipt))
  replace said := said [client.asked.client] [file client.opening]
  have all : clients k.papers true (some found) [client.asked.client] = [true] := congrArg (fun x : Option Unit => [x.isSome]) receipt
  have each : readingsBy k.papers (some found) [file client.opening] = some [(0, client.asked.veiled.bits)] := by
    rw [Desk.Opens, slot, show client.asked.veiled.opening = file client.opening from rfl] at opening
    simp [readingsBy, show SlotsRead.all = true from rfl, readings, KL.File.allShownBits, Task.spawn, opening]; simp [form.2]
  rw [all, each] at said
  have run := (run_eq form.1.1 form.1.2 (f := given.shared own root) (congrArg Prod.fst said)).trans said
  refine ⟨client, single, ?_⟩
  simp only [KL.Bond.onKept, if_true, read, Option.any_some, KL.Bond.order, Bool.false_eq_true, if_false, Prod.swap, run, Option.bind_some]
  rw [show number (((L client.asked.client.2.2).drop 1).take 4) = 0 from slot]; rfl

attribute [local irreducible] KL.Main.pinOf KL.Main.papers KL.Entry.stated KL.Entry.further KL.Bond.hashed KL.Klv.keepOn in
/-- klo keep's statement and tokens needn't be klv keep's. -/
theorem other_words {setup : KL.Final.Setup} {pin texts statement tokens statement' tokens' certificates twinPin twinTexts note kept} (read : setup.Read pin texts statement tokens)
    (keeps : KL.Bond.keepTold statement' tokens' certificates pin twinPin texts twinTexts note = some kept) :
    KL.Bond.keepTold statement tokens certificates pin twinPin texts twinTexts note = some kept := by
  unfold KL.Bond.keepTold at keeps ⊢
  obtain e | ⟨_, a, y⟩ := KL.Bond.onTexts_hashed false statement' tokens' certificates pin twinPin texts twinTexts none _; · rw [e] at keeps; cases keeps
  cases read.read.1.symm.trans a
  obtain e | ⟨u, c, T, B, b, d, q, s, k, e⟩ := KL.Bond.onTexts_eq false statement' tokens' certificates pin twinPin texts twinTexts none _ <;> rw [e] at keeps; · cases keeps
  cases read.read.1.symm.trans b
  obtain ⟨q', s'⟩ : ∃ q', KL.Bond.statement statement tokens setup.schedules (KL.Bridge.laidBy (KL.Main.laidOf texts)) = some q' := by
    have st := read.stated; rw [read.read.2]; unfold KL.Bond.statement; split
    · exact ⟨_, rfl⟩
    · rw [if_neg ‹_›] at st; rw [← st.2]; obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 st.1; rw [hx]; exact ⟨_, rfl⟩
  refine Eq.trans ?_ keeps
  simp only [KL.Bond.onTexts, KL.Main.pinned, u, c, b, d, y, if_true, s', Option.elim_some]
  exact if_pos ⟨nofun, k.2⟩
end FV.Twin
