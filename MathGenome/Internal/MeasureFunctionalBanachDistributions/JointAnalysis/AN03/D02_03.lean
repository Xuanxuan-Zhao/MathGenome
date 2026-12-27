import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D02_01
import MathGenome.Internal.RealAnalysis.D11.Ch20.EndpointSurjectivityFailure

open Set MeasureTheory
open Specs.D11.Ch20.EndpointSurjectivityFailure (Point μ positive)
namespace JointAnalysis.AN03.D02_03
open D02_01

private theorem countingOnAllSets {X : Type} [MeasurableSpace X] [Uncountable X]
    (hall : ∀ E : Set X, MeasurableSet E) :
    strictlyLocalizable (Measure.count : Measure X) ∧ ¬ SigmaFinite (Measure.count : Measure X) := by
  constructor
  · refine ⟨X, fun x => {x}, fun x => ⟨hall _, (Measure.count_apply_lt_top' (hall _)).mpr
      (finite_singleton x)⟩, ?_, ?_, fun E => ⟨fun _ _ => hall _, fun _ => hall E⟩, ?_⟩
    · intro i j hij
      exact disjoint_singleton.mpr hij
    · ext x
      simp
    · intro E hE
      rw [Measure.count, Measure.sum_apply _ hE]
      apply tsum_congr
      intro x
      change Measure.dirac x E = Measure.count (E ∩ {x})
      rw [Measure.dirac_apply' _ hE]
      by_cases hx : x ∈ E
      · rw [indicator_of_mem hx, inter_eq_self_of_subset_right (singleton_subset_iff.mpr hx),
          Measure.count_singleton' (hall _)]
        rfl
      · simp [hx, inter_singleton_eq_empty.mpr hx]
  · intro hs
    obtain ⟨E, hE, hu⟩ := (sigmaFinite_iff _).mp hs
    have hc : (univ : Set X).Countable := hu ▸ countable_iUnion fun n =>
      ((Measure.count_apply_lt_top' (hE n).1).mp (hE n).2).countable
    exact not_countable (countable_univ_iff.mp hc)

theorem fullCounting :
    letI : MeasurableSpace ℝ := ⊤
    strictlyLocalizable (Measure.count : Measure ℝ) ∧ ¬ SigmaFinite (Measure.count : Measure ℝ) := by
  let : MeasurableSpace ℝ := ⊤
  exact countingOnAllSets (X := ℝ) (fun _ => trivial)

open D11.Ch20.EndpointSurjectivityFailure in
theorem restrictedCounting :
    D11.Ch20.PairingNormEndpoint.semifinite μ ∧ ¬ localizable μ := by
  constructor
  · intro E hE
    exact (D11.Ch20.EndpointSurjectivityFailure.semifinite E hE).trans
      (iSup_congr fun A => iSup_comm)
  intro hl
  have le_iff (E F : Set Point) : essentialLE μ E F ↔ E ⊆ F :=
    (only_empty_null _).trans sdiff_eq_empty
  let A : Set (Set Point) := (fun x => {x}) '' positive
  have hm : ∀ E ∈ A, MeasurableSet E := by
    rintro _ ⟨x, _, rfl⟩
    exact measurableSet_singleton x
  obtain ⟨G, hG, hu, hmin⟩ := hl.2 A hm
  apply positive_nonmeasurable
  have heq : G = positive := by
    ext x
    constructor
    · intro hx
      by_contra hn
      have hb : ∀ E ∈ A, essentialLE μ E {x}ᶜ := by
        rintro _ ⟨y, hy, rfl⟩
        apply (le_iff _ _).mpr
        exact singleton_subset_iff.mpr (show y ≠ x from fun h => hn (h ▸ hy))
      exact ((le_iff _ _).mp (hmin _ (measurableSet_singleton x).compl hb) hx) rfl
    · intro hx
      exact (le_iff _ _).mp (hu {x} ⟨x, hx, rfl⟩) (mem_singleton x)
  exact heq ▸ hG

end JointAnalysis.AN03.D02_03
