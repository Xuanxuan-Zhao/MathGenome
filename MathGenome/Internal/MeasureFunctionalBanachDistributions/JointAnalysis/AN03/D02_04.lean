import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D02_02
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.Real.Cardinality

open Set MeasureTheory
namespace JointAnalysis.AN03.D02_04
open D02_01
universe u

@[instance_reducible] private def layers (I : Type u) : MeasurableSpace (Bool × I) where
  MeasurableSet' A := {i : I | ¬ ((false, i) ∈ A ↔ (true, i) ∈ A)}.Countable
  measurableSet_empty := by simp
  measurableSet_compl A h := by
    exact h.mono fun _ hi he => hi (not_congr he)
  measurableSet_iUnion A h := by
    apply (countable_iUnion h).mono
    intro i hi
    by_contra hn
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hn
    exact hi (by simp only [mem_iUnion, hn])

theorem twoLayers (I : Type u) [Uncountable I] :
    ∃ (_m : MeasurableSpace (Bool × I)) (μ : Measure (Bool × I)),
      (∀ A, MeasurableSet A ↔ {i : I | ¬ ((false, i) ∈ A ↔ (true, i) ∈ A)}.Countable) ∧
      (∀ A, MeasurableSet A → μ A = ↑({i : I | (false, i) ∈ A}.encard)) ∧
      μ.IsComplete ∧ localizable μ ∧ ¬ locallyDetermined μ ∧ ¬ strictlyLocalizable μ := by
  let domain : MeasurableSpace I := ⊤
  let space : MeasurableSpace (Bool × I) := layers I
  let f : I → Bool × I := fun i => (false, i)
  let μ := Measure.map f Measure.count
  have mass {A : Set (Bool × I)} (m : MeasurableSet A) :
      μ A = Measure.count (f ⁻¹' A) := Measure.map_apply Measurable.of_discrete m
  have meas (A : Set (Bool × I)) :
      MeasurableSet A ↔ {i : I | ¬ ((false, i) ∈ A ↔ (true, i) ∈ A)}.Countable := Iff.rfl
  have complete : μ.IsComplete := by
    apply (C01_01.complete_iff μ).mpr
    rintro A ⟨N, sub, m, hz⟩
    rw [mass m, Measure.count_eq_zero_iff] at hz
    have no (i : I) : (false, i) ∉ N := by
      change i ∉ f ⁻¹' N
      rw [hz]
      exact notMem_empty i
    apply (meas A).mpr
    apply Set.Countable.mono _ ((meas N).mp m)
    intro i hi he
    apply hi
    exact ⟨fun h => (no i (sub h)).elim, fun h => (no i (he.mpr (sub h))).elim⟩
  have loc : localizable μ := by
    have order {A B : Set (Bool × I)} (a : MeasurableSet A) (b : MeasurableSet B) :
        essentialLE μ A B ↔ f ⁻¹' A ⊆ f ⁻¹' B := by
      rw [essentialLE, mass (a.diff b), Measure.count_eq_zero_iff, preimage_sdiff,
        sdiff_eq_empty]
    constructor
    · apply (D02_01.semifinite_iff μ).mpr
      intro A a ha
      rw [mass a] at ha
      obtain ⟨i, hi⟩ := Measure.count_ne_zero_iff.mp (show
        Measure.count (f ⁻¹' A) ≠ 0 by simp [ha])
      have m : MeasurableSet ({f i} : Set (Bool × I)) := by
        rw [meas]
        simp [f]
      have one : μ {f i} = 1 := by
        rw [mass m, show f ⁻¹' {f i} = {i} by ext j; simp [f]]
        exact Measure.count_singleton' MeasurableSet.of_discrete
      exact ⟨_, singleton_subset_iff.mpr hi, m, by simp [one], by simp [one]⟩
    intro A hA
    let J := ⋃ E ∈ A, f ⁻¹' E
    let G : Set (Bool × I) := Prod.snd ⁻¹' J
    have m : MeasurableSet G := by simp [meas, G]
    have first : f ⁻¹' G = J := rfl
    refine ⟨G, m, fun E he => (order (hA E he) m).mpr ?_, fun H mh upper =>
      (order m mh).mpr ?_⟩
    · rw [first]
      exact subset_iUnion₂_of_subset E he Subset.rfl
    · rw [first]
      exact iUnion₂_subset fun E he => (order (hA E he) mh).mp (upper E he)
  have failure : ¬ locallyDetermined μ := by
    intro h
    let H : Set (Bool × I) := {x | x.1 = false}
    have m : MeasurableSet H := by
      apply h.2
      intro F mF hf
      rw [mass mF, Measure.count_apply_lt_top' MeasurableSet.of_discrete] at hf
      simpa [meas, H, f, preimage] using hf.countable
    exact (not_countable_univ (α := I)) (by simpa [meas, H] using m)
  exact ⟨layers I, μ, meas, fun A m => (mass m).trans
    (Measure.count_apply MeasurableSet.of_discrete), complete, loc, failure,
    fun h => failure (D02_02.locallyDetermined_of_strictlyLocalizable μ h)⟩

theorem existsExample :
    ∃ (X : Type) (_m : MeasurableSpace X) (μ : Measure X),
      μ.IsComplete ∧ localizable μ ∧ ¬ strictlyLocalizable μ := by
  obtain ⟨m, μ, _, _, hc, hl, _, hs⟩ := twoLayers ℝ
  exact ⟨_, m, μ, hc, hl, hs⟩

end JointAnalysis.AN03.D02_04
