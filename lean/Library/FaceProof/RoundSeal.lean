-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundSeal.lean: what a slot holds in a log: it is one thing, stays as it is, and is what an accepted client brings.
-/
import FaceProof.RoundLink

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {X : Bytes → List Dig} {h : Hash} {L H : Log} {form : PromptForm} {Fits : List Token → Prop} {slots n slot : ℕ}
  {root : Dig}

/-- What Regular.words gives of a request that passes a test. -/
def Words (form : PromptForm) (Fits : List Token → Prop) (prompt output : List Token) : Prop :=
  form.Parses Fits ∧ Fits prompt ∧ ∀ word ∈ (form.text prompt).length :: output.length :: form.text prompt ++ output, word < 2 ^ 32

/-- The length of the head with which the bytes begin. -/
def headLength (form : PromptForm) (Fits : List Token → Prop) (x : Bytes) : ℕ :=
  if e : ∃ p, Fits p ∧ form.head p <+: x then (form.head e.choose).length else 0

/-- The seal of the reply in the seal of a request with masks of length n: behind the head of the prompt. -/
def replyAt (form : PromptForm) (Fits : List Token → Prop) (n : ℕ) (x : Bytes) : Dig :=
  digAt x (40 + n + headLength form Fits (x.drop (40 + n)))

theorem PromptForm.Parses.head_eq (parses : form.Parses Fits) {p p' : List Token} {x : Bytes} (f : Fits p) (f' : Fits p')
    (a : form.head p <+: x) (b : form.head p' <+: x) : form.head p = form.head p' :=
  (List.prefix_or_prefix_of_prefix a b).elim (parses.head _ _ f f') fun c => (parses.head _ _ f' f c).symm

theorem PromptForm.Parses.headLength_eq (parses : form.Parses Fits) {p : List Token} (f : Fits p) (rest : Bytes) :
    headLength form Fits (form.head p ++ rest) = (form.head p).length := by
  have e : ∃ q, Fits q ∧ form.head q <+: form.head p ++ rest := ⟨p, f, List.prefix_append ..⟩
  rw [headLength, dif_pos e, parses.head_eq e.choose_spec.1 f e.choose_spec.2 (List.prefix_append ..)]

theorem tagged_inj {u : ℕ} (hu : u < 128) {a b : Bytes} (e : tagged u a = tagged u b) : a = b := by
  rw [← unH_tagged hu a, e, unH_tagged hu]

theorem littleEndian_inj {k m n : ℕ} (hm : m < 256 ^ k) (hn : n < 256 ^ k) (e : littleEndian k m = littleEndian k n) : m = n :=
  le_inj hm hn (littleEndian_eq ▸ e)

theorem flat_inj : ∀ {a b : List Token} {c d : Bytes}, a.length = b.length → (∀ w ∈ a, w < 2 ^ 32) → (∀ w ∈ b, w < 2 ^ 32) →
    a.flatMap (littleEndian 4) ++ c = b.flatMap (littleEndian 4) ++ d → a = b ∧ c = d
  | [], [], _, _, _, _, _, e => ⟨rfl, e⟩
  | x :: a, y :: b, _, _, l, ha, hb, e => by
    simp only [List.flatMap_cons, List.append_assoc] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp [length_littleEndian])
    obtain ⟨p, q⟩ := flat_inj (Nat.succ.inj l) (fun w m => ha w (List.mem_cons_of_mem _ m))
      (fun w m => hb w (List.mem_cons_of_mem _ m)) e2
    exact ⟨by rw [p, littleEndian_inj (k := 4) (ha x List.mem_cons_self) (hb y List.mem_cons_self) e1], q⟩

theorem words_inj {a b : List Token} {c d : Bytes} (ha : ∀ w ∈ a.length :: a, w < 2 ^ 32) (hb : ∀ w ∈ b.length :: b, w < 2 ^ 32)
    (e : wordBytes a ++ c = wordBytes b ++ d) : a = b ∧ c = d := by
  simp only [wordBytes, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp [length_littleEndian])
  exact flat_inj (littleEndian_inj (k := 4) (ha _ List.mem_cons_self) (hb _ List.mem_cons_self) e1)
    (fun w m => ha w (List.mem_cons_of_mem _ m)) (fun w m => hb w (List.mem_cons_of_mem _ m)) e2

theorem Words.text {p o : List Token} (w : Words form Fits p o) : ∀ x ∈ (form.text p).length :: form.text p, x < 2 ^ 32 := by
  have a := w.2.2
  simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append] at a ⊢
  exact ⟨a.1, a.2.2.1⟩

theorem Words.output {p o : List Token} (w : Words form Fits p o) : ∀ x ∈ o.length :: o, x < 2 ^ 32 := by
  have a := w.2.2
  simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append] at a ⊢
  exact ⟨a.2.1, a.2.2.2⟩

theorem prompt_inj {p o p' o' : List Token} {c d : Bytes} (w : Words form Fits p o) (w' : Words form Fits p' o')
    (s : form.head p ++ c = form.head p' ++ d) : c = d ∧ (form.text p = form.text p' → form.sealed p = form.sealed p') := by
  have e := w.1.head_eq w.2.1 w'.2.1 (List.prefix_append _ c) (s ▸ List.prefix_append _ d)
  exact ⟨List.append_cancel_left (e ▸ s), w.1.sealed _ _ w.2.1 w'.2.1 e⟩

/-- The input of the seal of a request. -/
def sealInput (form : PromptForm) (salt : Bytes) (reply : Dig) (prompt : List Token) (e : Sealed) : Bytes :=
  tagged 6 (salt ++ e.masks ++ form.head prompt ++ reply.bytes ++ wordBytes (form.text prompt) ++ wordBytes e.output)

theorem replyAt_seal {salt : Bytes} {reply : Dig} {p : List Token} {e : Sealed} (w : Words form Fits p e.output) (l : salt.length = 40)
    (m : e.masks.length = n) : replyAt form Fits n (sealInput form salt reply p e) = reply := by
  have a : (salt ++ e.masks).length = 40 + n := by rw [List.length_append, l, m]
  rw [replyAt, sealInput, List.append_assoc, List.append_assoc, tagged_digAt 6 _ _ _ ?_ (Dig.length_bytes _), Dig.ofBytes_bytes]
  obtain ⟨z, q, -⟩ := hInput_eq 6 (salt ++ e.masks ++ form.head p ++ (reply.bytes ++ (wordBytes (form.text p) ++ wordBytes e.output)))
  rw [List.length_append, a, tagged_eq, q, List.append_assoc, List.append_assoc, List.drop_left' a, w.1.headLength_eq w.2.1]

/-- What the input with this answer holds after its salt. -/
def behind (L : Log) (d : Dig) (salt : ℕ) : Bytes := (unH ((pre d L).getD [])).drop salt

theorem behind_eq (good : Good X H) {u : ℕ} (hu : u < 128) {salt b : Bytes} {d : Dig} (m : (tagged u (salt ++ b), d) ∈ H)
    (l : salt.length = n) : behind H d n = b := by
  rw [behind, good.pre m, Option.getD_some, unH_tagged hu, List.drop_left' l]

/-- The slot under the root holds e, with masks of length n. -/
def SealedAt (form : PromptForm) (Fits : List Token → Prop) (slots n : ℕ) (L : Log) (root : Dig) (slot : ℕ) (e : Sealed) : Prop :=
  ∃ prompt, (Words form Fits prompt e.output ∧ e.prompt = form.sealed prompt) ∧ e.masks.length = n ∧ ∃ v y salt reply, salt.length = 40 ∧
    down L root (Nat.clog 2 slots) slots slot = some v ∧ pre v L = some y ∧
    pre (name y) L = some (sealInput form salt reply prompt e) ∧ e.replyMask = behind L reply 40 ∧
    e.verdictMasks = behind L (digAt y 64) 32

theorem SealedAt.unique {e e' : Sealed} (a : SealedAt form Fits slots n L root slot e) (b : SealedAt form Fits slots n L root slot e') :
    e = e' := by
  obtain ⟨_, ⟨w, u⟩, m, v, y, salt, reply, l, d, p, s, r, t⟩ := a
  obtain ⟨_, ⟨w', u'⟩, m', v', y', salt', reply', l', d', p', s', r', t'⟩ := b
  obtain rfl := Option.some.inj (d.symm.trans d')
  obtain rfl := Option.some.inj (p.symm.trans p')
  have q := Option.some.inj (s.symm.trans s')
  obtain rfl : reply = reply' := by rw [← replyAt_seal (reply := reply) w l m, q, replyAt_seal w' l' m']
  have q2 := r.trans r'.symm
  have q7 := t.trans t'.symm
  have q := tagged_inj (by omega) q
  simp only [List.append_assoc] at q
  obtain ⟨-, q⟩ := List.append_inj q (l.trans l'.symm)
  obtain ⟨q1, q⟩ := List.append_inj q (m.trans m'.symm)
  obtain ⟨q, q3⟩ := prompt_inj w w' q
  obtain ⟨q4, q⟩ := words_inj w.text w'.text (List.append_cancel_left q)
  obtain ⟨q5, -⟩ := words_inj (c := []) (d := []) w.output w'.output (by rw [q])
  have q6 := u.trans ((q3 q4).trans u'.symm)
  cases e; cases e'; simp only at q1 q2 q5 q6 q7; rw [q1, q2, q5, q6, q7]

theorem sealedAt_stable (good : Good X H) (s : L <:+ H) (m : root ∈ seen X L)
    (six : ∀ y, use y = 6 → replyAt form Fits n y ∈ X y) : SealedAt form Fits slots n H root = SealedAt form Fits slots n L root := by
  funext slot e
  refine propext (exists_congr fun prompt => and_congr_right fun w => and_congr_right fun lm => exists₄_congr fun v y salt reply =>
    and_congr_right fun l => ?_)
  rw [good.down_stable s m]
  refine and_congr_right fun d => ?_
  rw [good.pre_stable s (down_seen m d)]
  refine and_congr_right fun p => ?_
  rw [good.pre_stable s (seen_place (pre_some p) (name_mem y))]
  refine and_congr_right fun q => ?_
  have := six (sealInput form salt reply prompt e) (use_tagged (by omega) _)
  rw [replyAt_seal w.1 l lm] at this
  unfold behind
  rw [good.pre_stable s (seen_place (pre_some q) (extra_mem this)),
    good.pre_stable s (seen_place (pre_some p) (digAt_mem y (i := 2) (by omega)))]

/-- What the slot holds. -/
def sealedAt (form : PromptForm) (Fits : List Token → Prop) (slots n : ℕ) (L : Log) (root : Dig) (slot : ℕ) : Sealed :=
  if e : ∃ e, SealedAt form Fits slots n L root slot e then e.choose else ⟨[], [], [], [], []⟩

theorem SealedAt.eq {e : Sealed} (a : SealedAt form Fits slots n L root slot e) : sealedAt form Fits slots n L root slot = e := by
  have x : ∃ e, SealedAt form Fits slots n L root slot e := ⟨e, a⟩
  rw [sealedAt, dif_pos x]
  exact x.choose_spec.unique a

theorem sealed_stable (good : Good X H) (s : L <:+ H) (m : root ∈ seen X L)
    (six : ∀ y, use y = 6 → replyAt form Fits n y ∈ X y) : sealedAt form Fits slots n H root = sealedAt form Fits slots n L root := by
  funext slot
  simp only [sealedAt, sealedAt_stable good s m six]

end FlashProve.Compiler
