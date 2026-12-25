import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Compress
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Passages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A05_Tagged
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Amplifier

open Specs.JointGeometry.Amplifier
open Relation (ReflTransGen)

open private joined_iff_rtc reverse_walk lowerState_ne_b tag_ne_b lowerState_ne_c
  step_append inside lift_step counted_single counted_add
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Compress
open private state_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Passages

noncomputable section

private theorem length_add {α : Type*} (u v : Word α) :
    Word.length (u + v) = Word.length u + Word.length v := by
  exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private theorem length_letter {α : Type*} (a : α) (n : ℕ) :
    Word.length (Finsupp.single a n) = n :=
  Finsupp.sum_single_index rfl

private theorem length_lift {α β : Type*} (e : α ↪ β) (w : Word α) :
    Word.length (w.embDomain e) = Word.length w := by
  simp [Specs.JointGeometry.WordDefs.length, Finsupp.sum_embDomain]

theorem taggedSizeBounds : TaggedSizeBounds := by
  intro r
  refine ⟨(taggedAlphabet_card r).trans (Nat.mul_comm _ _), taggedRules_length r, ?_⟩
  induction r with
  | zero =>
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    simp [length_letter, length_add]
  | succ r ih =>
    intro p hp
    change p ∈ liftRules (taggedLower r) (taggedRules r) ++ taggedTopRules r at hp
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      simpa only [length_lift] using ih q hq
    · change p ∈ linkRules _ _ _ ++ List.ofFn _ at h
      rcases List.mem_append.mp h with h | h
      · simp only [Specs.JointGeometry.Amplifier.linkRules, List.mem_cons, List.not_mem_nil,
          or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [length_add, length_letter]
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
        simp [length_add, length_letter]

private theorem counted_state {r : ℕ} {w : Word (TaggedAlphabet r)} (hw : Counted r w)
    (t : Fin 2) : w (lowerState r t) = 0 := by
  by_contra h
  obtain ⟨j, hj⟩ := hw _ h
  exact lowerState_ne_b t j hj

private theorem counted_tag {r : ℕ} {w : Word (TaggedAlphabet r)} (hw : Counted r w)
    (i : Fin 4) : w (taggedTop r (c i)) = 0 := by
  by_contra h
  obtain ⟨j, hj⟩ := hw _ h
  exact tag_ne_b i j hj

private theorem endpoint_context {r : ℕ} {t u : Fin 2} {i j : Fin 4}
    {w d : Word (TaggedAlphabet r)} (hw : Counted r w)
    (h : endpoint r t i w = endpoint r u j d) : t = u ∧ i = j ∧ w = d := by
  classical
  have ht : t = u := by
    by_contra hne
    have hv := congrArg (fun q : Word (TaggedAlphabet r) => q (lowerState r u)) h
    have hs : lowerState r t ≠ lowerState r u := fun e => hne ((taggedStates r).injective e)
    simp [endpoint, Finsupp.add_apply, hs, counted_state hw,
      (lowerState_ne_c u i).symm, (lowerState_ne_c u j).symm] at hv
    omega
  have hi : i = j := by
    by_contra hne
    have hv := congrArg (fun q : Word (TaggedAlphabet r) => q (taggedTop r (c j))) h
    have hc : taggedTop r (c i) ≠ taggedTop r (c j) := by
      intro h'
      exact hne (Sum.inl.inj (Sum.inr.inj (congrArg Prod.snd h')))
    simp [endpoint, Finsupp.add_apply, hc, counted_tag hw,
      lowerState_ne_c t j, lowerState_ne_c u j] at hv
    omega
  subst u j
  exact ⟨rfl, rfl, add_left_cancel h⟩

private theorem endpoint_step_zero {t : Fin 2} {i : Fin 4}
    {w z : Word (TaggedAlphabet 0)} (hw : Counted 0 w)
    (h : Word.Step (taggedRules 0) (endpoint 0 t i w) z) :
    (t = 0 ∧ z = endpoint 0 1 i (w + Finsupp.single (taggedTop 0 (b i)) 2)) ∨
    (t = 1 ∧ ∃ v, Counted 0 v ∧ w = v + Finsupp.single (taggedTop 0 (b i)) 2 ∧
      z = endpoint 0 0 i v) := by
  obtain ⟨p, hp, a, h⟩ := h
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · change endpoint 0 t i w = endpoint 0 0 j a at h₁
    obtain ⟨ht, rfl, rfl⟩ := endpoint_context hw h₁
    change z = (letter (lowerState 0 1) + letter (taggedTop 0 (c i)) +
      Finsupp.single (taggedTop 0 (b i)) 2) + w at h₂
    exact Or.inl ⟨ht, by rw [h₂, endpoint]; abel⟩
  · change endpoint 0 t i w =
      (letter (lowerState 0 1) + letter (taggedTop 0 (c j)) +
        Finsupp.single (taggedTop 0 (b j)) 2) + a at h₁
    rw [add_assoc] at h₁
    obtain ⟨ht, rfl, he⟩ := endpoint_context hw h₁
    have ha : Counted 0 a := by
      intro x hx
      apply hw x
      rw [he, Finsupp.add_apply]
      omega
    exact Or.inr ⟨ht, a, ha, he.trans (add_comm _ _), h₂⟩

private theorem tagged_zero : TaggedEndpoints 0 := by
  change _ ∧ _
  constructor
  · intro i w _
    apply joined_iff_rtc.mpr
    apply ReflTransGen.single
    refine ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, w, Or.inl ⟨rfl, ?_⟩⟩
    change _ = (letter (lowerState 0 1) + letter (taggedTop 0 (c i)) +
      Finsupp.single (taggedTop 0 (b i)) 2) + w
    unfold endpoint
    abel
  · intro t i w z hw hz h
    let p : Word (TaggedAlphabet 0) := Finsupp.single (taggedTop 0 (b i)) 2
    change _ ∨ (t = 0 ∧ z = endpoint 0 1 i (w + p)) ∨
      (t = 1 ∧ ∃ v, Counted 0 v ∧ w = v + p ∧ z = endpoint 0 0 i v)
    have hc := joined_iff_rtc.mp h
    clear h hz
    induction hc with
    | refl => exact Or.inl rfl
    | tail _ hs ih =>
      rcases ih with he | ⟨ht, he⟩ | ⟨ht, v, hv, he, he'⟩
      · rw [he] at hs
        exact Or.inr (endpoint_step_zero hw hs)
      · rw [he] at hs
        rcases endpoint_step_zero (counted_add hw (counted_single i 2)) hs with
          ⟨hne, _⟩ | ⟨_, v, _, hcounts, rfl⟩
        · contradiction
        · exact Or.inl (by rw [ht, add_right_cancel hcounts])
      · rw [he'] at hs
        rcases endpoint_step_zero hv hs with ⟨_, hz⟩ | ⟨hne, _⟩
        · exact Or.inl (by rw [hz, ht, he])
        · contradiction

open Specs.JointGeometry.Amplifier.Passages
  (endS endF HasSums sums taggedEncode taggedLevelEmbedding IsTaggedFrame
    VisibleLetter UpperCountsAndTags upperLetter stateLetter)

private theorem compressed_step (r : ℕ) (x y : Word (TaggedAlphabet (r + 1))) :
    Word.Step (taggedCompressedRules r) x y ↔
      Word.Step (Specs.JointGeometry.Amplifier.Passages.taggedCompressedRules r) x y := by
  have hmacro : liftRules (taggedLower r) (shortcutRules r) =
      Specs.JointGeometry.Amplifier.Passages.macroRules (exponent r)
        (fun a => taggedLower r (taggedTop r a)) := by
    simp [Specs.JointGeometry.Amplifier.liftRules, shortcutRules,
      Specs.JointGeometry.Amplifier.Passages.macroRules, endpoint,
      Finsupp.embDomain_add, Finsupp.embDomain_single]
    exact ⟨rfl, rfl⟩
  unfold taggedCompressedRules Specs.JointGeometry.Amplifier.Passages.taggedCompressedRules
  change Word.Step (liftRules (taggedLower r) (shortcutRules r) ++ taggedTopRules r) x y ↔ _
  rw [hmacro, step_append, step_append, or_comm]

private theorem next_joined {r : ℕ} (ih : TaggedEndpoints r)
    {t : Fin 2} {a z : Word (TaggedAlphabet (r + 1))}
    (ha : ∀ x, a x ≠ 0 → x ∉ Set.range (taggedLower r) ∧
       x ∉ Set.range (taggedStates (r + 1)))
    (hz : HasState (r + 1) z) :
    Word.Joined (taggedRules (r + 1)) (letter (lowerState (r + 1) t) + a) z ↔
      Word.Joined (Specs.JointGeometry.Amplifier.Passages.taggedCompressedRules r)
        (letter (lowerState (r + 1) t) + a) z := by
  obtain ⟨compress, expand⟩ := taggedCompression_base ih
  constructor
  · rintro ⟨vertices, hv⟩
    obtain ⟨kept, hk, _⟩ := compress t a z vertices ha hz hv
    exact joined_iff_rtc.mpr (ReflTransGen.mono
      (fun a b h => (compressed_step r a b).mp h) _ _ (joined_iff_rtc.mp ⟨kept, hk⟩))
  · intro h
    obtain ⟨kept, hk⟩ := joined_iff_rtc.mpr (ReflTransGen.mono
      (fun a b h => (compressed_step r a b).mpr h) _ _ (joined_iff_rtc.mp h))
    obtain ⟨vertices, hv, _⟩ := expand _ _ kept hk
    exact ⟨vertices, hv⟩

private theorem endpoint_support {r : ℕ} (i : Fin 4)
    {w : Word (TaggedAlphabet (r + 1))} (hw : Counted (r + 1) w) :
    ∀ x, (letter (taggedTop (r + 1) (c i)) + w) x ≠ 0 →
      x ∉ Set.range (taggedLower r) ∧ x ∉ Set.range (taggedStates (r + 1)) := by
  intro x hx
  have upper (a : LevelLetter) : taggedTop (r + 1) a ∉ Set.range (taggedLower r) := by
    rintro ⟨y, hy⟩
    have hn := congrArg (fun z : TaggedAlphabet (r + 1) => z.1.val) hy
    change y.1.val = r + 1 at hn
    exact (Nat.ne_of_lt y.1.isLt) hn
  by_cases he : x = taggedTop (r + 1) (c i)
  · subst x
    exact ⟨upper _, fun ⟨t, ht⟩ => lowerState_ne_c t i ht⟩
  · have hwx : w x ≠ 0 := by
      simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne he] using hx
    obtain ⟨j, rfl⟩ := hw x hwx
    exact ⟨upper _, fun ⟨t, ht⟩ => lowerState_ne_b t j ht⟩

private abbrev meterLetter (i : Fin 4) : VisibleLetter UpperCountsAndTags :=
  upperLetter (.inl i)

private theorem encode_endpoint (r : ℕ) (i : Fin 4)
    (frame : Word (VisibleLetter UpperCountsAndTags)) (t : Fin 2) (n : ℕ) :
    taggedEncode r i frame 0 (if t = 0 then endS n else endF n) =
      endpoint (r + 1) t i
        (frame.embDomain (taggedLevelEmbedding r) +
          Finsupp.single (taggedTop (r + 1) (b i)) n) := by
  fin_cases t <;>
    simp [taggedEncode, Specs.JointGeometry.Amplifier.Passages.taggedConfigWord,
      Specs.JointGeometry.Amplifier.Passages.configWord, endS, endF,
      Specs.JointGeometry.Amplifier.Passages.boxWord,
      Specs.JointGeometry.Amplifier.Passages.counterWord,
      Specs.JointGeometry.Amplifier.Passages.meterWord,
      Specs.JointGeometry.Amplifier.Passages.taggedCatalyst,
      Specs.JointGeometry.Amplifier.Passages.Box.state,
      Specs.JointGeometry.Amplifier.Passages.Box.tag,
      Finsupp.embDomain_add, Finsupp.embDomain_single, endpoint] <;>
    change letter (lowerState (r + 1) _) +
      Finsupp.single (taggedTop (r + 1) (b i)) n +
      letter (taggedTop (r + 1) (c i)) + _ = _ <;> abel

private theorem encode_frame (r : ℕ) (i : Fin 4) {w : Word (TaggedAlphabet (r + 1))}
    (hw : Counted (r + 1) w) :
    ∃ (frame : Word (VisibleLetter UpperCountsAndTags)) (v : Word (TaggedAlphabet (r + 1)))
      (m : ℕ), IsTaggedFrame i frame ∧ Counted (r + 1) v ∧
      frame.embDomain (taggedLevelEmbedding r) = v ∧
      w = v + Finsupp.single (taggedTop (r + 1) (b i)) m := by
  classical
  let e := taggedLevelEmbedding r
  let k := taggedTop (r + 1) (b i)
  let v := w.erase k
  have hv : Counted (r + 1) v := by
    intro x hx
    by_cases he : x = k
    · subst x
      simp [v] at hx
    · exact hw x (by simpa [v, Finsupp.erase_ne he] using hx)
  have hv' (x) (hx : x ∉ Set.range e) : v x = 0 := by
    by_contra h
    obtain ⟨j, rfl⟩ := hv x h
    exact hx ⟨meterLetter j, rfl⟩
  let frame := inside e v
  have hsplit : frame.embDomain e = v := by
    ext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hx
      simp [frame]
    · rw [Finsupp.embDomain_of_notMem_range _ _ _ hx, hv' _ hx]
  have hother (x : VisibleLetter UpperCountsAndTags) (hx : ∀ j, x ≠ meterLetter j) :
      frame x = 0 := by
    change v (e x) = 0
    by_contra h
    obtain ⟨j, hj⟩ := hv _ h
    exact hx j (e.injective hj)
  refine ⟨frame, v, w k, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, hv, hsplit, ?_⟩
  · intro j
    exact hother _ (by intro l h; cases h)
  · intro j
    exact hother _ (by intro l h; cases h)
  · intro j
    exact hother _ (by intro l h; cases h)
  · intro j hj
    have he : j = Sum.inl i := (show Sum.inl i = j from by simpa using hj).symm
    subst j
    change v k = 0
    simp [v]
  · intro j
    exact hother _ (by intro l h; cases h)
  · exact (Finsupp.erase_add_single k w).symm

private theorem encode_has_state {r i frame x} (hf : IsTaggedFrame i frame)
    (h : HasState (r + 1) (taggedEncode r i frame 0 x)) :
    x.box = .S ∨ x.box = .F := by
  obtain ⟨t, ht⟩ := h
  have hs (j : Fin 4) :
      taggedEncode r i frame 0 x (taggedLevelEmbedding r (stateLetter j)) =
        if x.box.state = j then 1 else 0 := by
    rw [taggedEncode, add_zero, Finsupp.embDomain_apply_self, Finsupp.add_apply, hf.1.1]
    simp [Specs.JointGeometry.Amplifier.Passages.taggedConfigWord,
      Specs.JointGeometry.Amplifier.Passages.taggedCatalyst, Finsupp.add_apply,
      upperLetter, stateLetter, Finsupp.single_eq_of_ne]
    exact state_apply (some (Sum.inl i : UpperCountsAndTags)) x j
  fin_cases t
  · change taggedEncode r i frame 0 x (taggedLevelEmbedding r (stateLetter 0)) ≠ 0 at ht
    rw [hs] at ht
    cases hx : x.box <;> simp_all [Specs.JointGeometry.Amplifier.Passages.Box.state]
  · change taggedEncode r i frame 0 x (taggedLevelEmbedding r (stateLetter 1)) ≠ 0 at ht
    rw [hs] at ht
    cases hx : x.box <;> simp_all [Specs.JointGeometry.Amplifier.Passages.Box.state]

private theorem endpoint_has_state (r : ℕ) (t : Fin 2) (i : Fin 4)
    (w : Word (TaggedAlphabet r)) : HasState r (endpoint r t i w) := by
  refine ⟨t, ?_⟩
  simp [endpoint, Finsupp.add_apply, (lowerState_ne_c t i).symm]

private theorem tagged_succ (r : ℕ) (ih : TaggedEndpoints r) : TaggedEndpoints (r + 1) := by
  have endpoints (i : Fin 4) (w : Word (TaggedAlphabet (r + 1))) (hw : Counted (r + 1) w) :
      let power := Finsupp.single (taggedTop (r + 1) (b i)) (exponent (r + 1))
      Word.Joined (taggedRules (r + 1)) (endpoint (r + 1) 0 i w)
        (endpoint (r + 1) 1 i (w + power)) ∧
      ∀ t z, HasState (r + 1) z →
        Word.Joined (taggedRules (r + 1)) (endpoint (r + 1) t i w) z →
        z = endpoint (r + 1) t i w ∨
        (t = 0 ∧ z = endpoint (r + 1) 1 i (w + power)) ∨
        (t = 1 ∧ ∃ w', Counted (r + 1) w' ∧ w = w' + power ∧
          z = endpoint (r + 1) 0 i w') := by
    obtain ⟨frame, v, m, hf, hv, he, hwv⟩ := encode_frame r i hw
    let q := taggedTop (r + 1) (b i)
    let cargo := fun n => v + Finsupp.single q n
    let point := fun t n => endpoint (r + 1) t i (cargo n)
    let cfg := fun (t : Fin 2) n => if t = 0 then endS n else endF n
    let encode := taggedEncode r i frame 0
    have henc (t n) : encode (cfg t n) = point t n := by
      change taggedEncode r i frame 0 (if t = 0 then endS n else endF n) = _
      rw [encode_endpoint, he]
    have hc (n) : Counted (r + 1) (cargo n) := counted_add hv (counted_single i n)
    have reduce (t n z) (hz : HasState (r + 1) z) :
        Word.Joined (taggedRules (r + 1)) (point t n) z ↔
          ∃ y, Specs.JointGeometry.Amplifier.Passages.Joined (exponent r) true (cfg t n) y ∧ encode y = z := by
      have h := next_joined ih (endpoint_support i (hc n)) hz (t := t)
      simp only [← add_assoc] at h
      change Word.Joined (taggedRules (r + 1)) (point t n) z ↔
        Word.Joined (Specs.JointGeometry.Amplifier.Passages.taggedCompressedRules r)
          (point t n) z at h
      rw [h, ← henc]
      exact Passages.taggedLevelJoined r i frame 0 (cfg t n) z hf (fun _ => rfl)
    have hcount (n k) : cargo (n + k) = cargo n + Finsupp.single q k := by
      simp only [cargo, Finsupp.single_add, add_assoc]
    dsimp only
    change w = cargo m at hwv
    rw [hwv, exponent_succ]
    change Word.Joined _ (point 0 m) (endpoint (r + 1) 1 i
      (cargo m + Finsupp.single q (exponent r ^ 2))) ∧ _
    constructor
    · rw [← hcount]
      apply (reduce 0 m _ (endpoint_has_state _ _ _ _)).mpr
      refine ⟨endF (m + exponent r ^ 2), ?_, henc 1 _⟩
      exact (Passages.taggedEndpoints (exponent r) m _).1.mpr rfl
    · intro t z hz hj
      obtain ⟨y, hy, rfl⟩ := (reduce t m z hz).mp hj
      have hs : HasSums (exponent r) (cfg t m) := by
        fin_cases t <;> simp [cfg, HasSums, sums, endS, endF]
      have hout := Passages.joinedSums hy hs
      have hbox := encode_has_state hf hz
      have hy' : y = endS y.upper ∨ y = endF y.upper := by
        rcases y with ⟨box, n1, n2, n3, n4, k⟩
        rcases hbox with h | h <;> change box = _ at h <;> subst box <;>
          simp_all [HasSums, sums, endS, endF]
      generalize hny : y.upper = n at hy'
      rcases hy' with rfl | rfl
      · have he' := henc 0 n
        change encode (endS n) = point 0 n at he'
        rw [he']
        fin_cases t
        · have h := (Passages.taggedEndpoints (exponent r) m n).2.2.1.mp hy
          exact Or.inl (congrArg (point 0) h.symm)
        · have h := (Passages.taggedEndpoints (exponent r) n m).2.1.mp hy
          exact Or.inr (Or.inr ⟨rfl, cargo n, hc n, by rw [h, hcount], rfl⟩)
      · have he' := henc 1 n
        change encode (endF n) = point 1 n at he'
        rw [he']
        fin_cases t
        · have h := (Passages.taggedEndpoints (exponent r) m n).1.mp hy
          refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          change endpoint (r + 1) 1 i (cargo n) = _
          rw [h, hcount]
        · have h := (Passages.taggedEndpoints (exponent r) m n).2.2.2.mp hy
          exact Or.inl (congrArg (point 1) h.symm)
  exact ⟨fun i w hw => (endpoints i w hw).1,
    fun t i w z hw => (endpoints i w hw).2 t z⟩

theorem allTaggedEndpoints : AllTaggedEndpoints := by
  intro r
  induction r with
  | zero => exact tagged_zero
  | succ r ih => exact tagged_succ r ih

private theorem joined_with_passive {α β : Type*} (rules : List (Word α × Word α))
    (x : Word α) (a : Word β) (z : Word (α ⊕ β)) :
    let lift := fun w : Word α => w.embDomain Function.Embedding.inl +
      a.embDomain Function.Embedding.inr
    Word.Joined (withPassiveRules β rules) (lift x) z ↔
      ∃ y, Word.Joined rules x y ∧ lift y = z := by
  let lift := fun w : Word α => w.embDomain Function.Embedding.inl +
    a.embDomain Function.Embedding.inr
  have hf (j : α) : a.embDomain Function.Embedding.inr (Sum.inl j) = 0 := by
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨k, hk⟩
    cases hk
  change Word.Joined _ (lift x) z ↔ ∃ y, Word.Joined rules x y ∧ lift y = z
  constructor
  · intro h
    have hc := joined_iff_rtc.mp h
    clear h
    induction hc with
    | refl => exact ⟨x, joined_iff_rtc.mpr .refl, rfl⟩
    | tail _ hed ih =>
      obtain ⟨w, hw, rfl⟩ := ih
      obtain ⟨y, hy, rfl⟩ := (Passages.liftedStep _ rules w _ _ hf).mp hed
      exact ⟨y, joined_iff_rtc.mpr ((joined_iff_rtc.mp hw).tail hy), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact joined_iff_rtc.mpr ((joined_iff_rtc.mp hy).lift lift
      fun _ _ h => lift_step _ _ h)

theorem taggedPassiveEndpoints : TaggedPassiveEndpoints := by
  intro r β t i w a z hw hz
  dsimp only
  have hlift := joined_with_passive (taggedRules r) (endpoint r t i w) a z
  refine hlift.trans ?_
  have ih := allTaggedEndpoints r
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hstate : HasState r y := by
      obtain ⟨u, hu⟩ := hz
      refine ⟨u, ?_⟩
      simpa [Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ (Sum.inl (lowerState r u))
        (show Sum.inl (lowerState r u) ∉ Set.range (Function.Embedding.inr (α := TaggedAlphabet r)
          (β := β)) by rintro ⟨k, hk⟩; cases hk)] using hu
    rcases ih.2 t i w y hw hstate hy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, w', hw', he, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, w', hw', he, rfl⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, w', hw', he, rfl⟩)
    · exact ⟨_, joined_iff_rtc.mpr .refl, rfl⟩
    · exact ⟨_, ih.1 i w hw, rfl⟩
    · exact ⟨_, joined_iff_rtc.mpr (reverse_walk
        (joined_iff_rtc.mp (he ▸ ih.1 i w' hw'))), rfl⟩

end
end JointGeometry.Amplifier
