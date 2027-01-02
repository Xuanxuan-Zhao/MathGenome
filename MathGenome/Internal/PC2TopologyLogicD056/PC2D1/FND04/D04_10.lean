import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_10

namespace PC2D1.FND04.D04_10

open Modal Paths
universe u v

private theorem translate {AP : Type v} [Finite AP] (s : Trace AP) (i : ℕ)
    (A : LTL AP) (n : ℕ) :
    Holds (fun k => s (i + k)) n A ↔ Holds s (i + n) A := by
  induction A generalizing n with
  | «until» A B ha hb =>
    rw [Holds, Holds]
    constructor
    · rintro ⟨j, hj, hB, hA⟩
      refine ⟨i + j, by omega, (hb j).mp hB, ?_⟩
      intro k hk hkj
      have h := (ha (k - i)).mp (hA (k - i) (by omega) (by omega))
      rwa [show i + (k - i) = k by omega] at h
    · rintro ⟨j, hj, hB, hA⟩
      refine ⟨j - i, by omega, (hb _).mpr ?_, ?_⟩
      · rwa [show i + (j - i) = j by omega]
      · intro k hk hkj
        exact (ha _).mpr (hA (i + k) (by omega) (by omega))
  | _ => simp only [Holds, *, Nat.add_assoc]

theorem suffix :
    ∀ {AP : Type v} [Finite AP] (s : Trace AP) (A : LTL AP) (i : ℕ),
    Holds s i A ↔ Holds (fun n => s (i + n)) 0 A := by
  intro AP _ s A i
  exact (translate s i A 0).symm

theorem untilLeast :
    ∀ {AP : Type v} [Finite AP] (s : Trace AP) (A B : LTL AP),
    pos s (.until A B) = pos s B ∪ (pos s A ∩ shift (pos s (.until A B))) ∧
    ∀ S : Set ℕ, pos s B ∪ (pos s A ∩ shift S) ⊆ S → pos s (.until A B) ⊆ S := by
  intro AP _ s A B
  constructor
  · apply Set.ext
    intro i
    change Holds s i (.until A B) ↔ Holds s i B ∨ Holds s i A ∧ Holds s (i+1) (.until A B)
    rw [Holds, Holds]
    constructor
    · rintro ⟨j, hj, hb, ha⟩
      by_cases h : i = j
      · exact .inl (h.symm ▸ hb)
      · exact .inr ⟨ha i (by omega) (by omega), j, by omega, hb,
          fun k hk => ha k (by omega)⟩
    · rintro (hb | ⟨hi, j, hj, hb, ha⟩)
      · exact ⟨i, le_rfl, hb, by intro k hk hki; omega⟩
      · refine ⟨j, by omega, hb, ?_⟩
        intro k hk hkj
        by_cases h : k = i
        · exact h.symm ▸ hi
        · exact ha k (by omega) hkj
  · intro S hs i hi
    change Holds s i (.until A B) at hi
    rw [Holds] at hi
    obtain ⟨j, hj, hb, ha⟩ := hi
    induction hj using Nat.decreasingInduction with
    | self => exact hs (.inl hb)
    | of_succ i hij ih =>
      exact hs (.inr ⟨ha i le_rfl hij, ih (fun k hk => ha k (by omega))⟩)

private theorem tailTruth {AP : Type v} [Finite AP] (s : Trace AP)
    (A : LTL AP) (i : ℕ) : Holds s i A.always ↔ ∀ j, i ≤ j → Holds s j A := by
  simp [LTL.always, LTL.eventually, Holds]

theorem alwaysGreatest :
    ∀ {AP : Type v} [Finite AP] (s : Trace AP) (A : LTL AP),
    pos s A.always = pos s A ∩ shift (pos s A.always) ∧
    ∀ S : Set ℕ, S ⊆ pos s A ∩ shift S → S ⊆ pos s A.always := by
  intro AP _ s A
  constructor
  · apply Set.ext
    intro i
    change Holds s i A.always ↔ Holds s i A ∧ Holds s (i+1) A.always
    rw [tailTruth, tailTruth]
    constructor
    · exact fun h => ⟨h i le_rfl, fun j hj => h j (by omega)⟩
    · rintro ⟨hi, h⟩ j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · exact hi
      · exact h j hlt
  · intro S hs i hi
    apply (tailTruth s A i).mpr
    intro j hj
    have h : j ∈ S := by
      induction hj with
      | refl => exact hi
      | step _ ih => exact (hs ih).2
    exact (hs h).1

theorem inclusion :
    ∀ {AP : Type v} [Finite AP] (F : Frame.{u}) (label : F.W → Set AP)
    (I : Set F.W) (A : LTL AP),
    Universal F label I A ↔ InitialTraces F label I ⊆ Language A := by
  intro AP _ F label I A
  constructor
  · rintro h _ ⟨π, hp, hi, rfl⟩
    exact h π hp hi
  · intro h π hp hi
    exact h ⟨π, hp, hi, rfl⟩

private def branch (b : Bool) : ℕ → fork.W
  | 0 => none
  | _ + 1 => some b

private theorem path (b : Bool) : IsPath fork (branch b) := by
  intro i
  cases i with
  | zero => exact fun h => nomatch (show some b = none from h)
  | succ => rfl

theorem branching :
    ∀ {AP : Type v} [Finite AP] (p : AP),
    Universal fork (mark p) {none} (.disj (.next (.atom p)) (.next (.neg (.atom p)))) ∧
    ¬ Universal fork (mark p) {none} (.next (.atom p)) ∧
    ¬ Universal fork (mark p) {none} (.next (.neg (.atom p))) := by
  intro AP _ p
  refine ⟨?_, ?_, ?_⟩
  · intro π _ _
    simp only [Holds]
    exact Classical.em _
  · intro h
    have e := h (branch false) (path false) rfl
    simp only [Holds, LabelTrace, branch, mark, Set.mem_ofPred_eq] at e
    cases e.1
  · intro h
    have e := h (branch true) (path true) rfl
    simp only [Holds, LabelTrace, branch, mark, Set.mem_ofPred_eq] at e
    exact e ⟨rfl, trivial⟩

end PC2D1.FND04.D04_10
