import MathGenome.Internal.RealAnalysis.D11.Ch19.CzeroDuality
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_03
import Mathlib.Analysis.Normed.Operator.Basic

open MeasureTheory Set
open scoped ZeroAtInfty
open D11.Ch18 D11.Ch19
universe u
namespace JointAnalysis.AN03.FiniteRadonDual
open JointAnalysis.AN03.C03_03

local instance {X : Type u} [TopologicalSpace X] : MeasurableSpace X := borel X

theorem real_duality :
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
    ∃ T : SignedMeasure X →ₗ[ℝ] (C₀(X, ℝ) →L[ℝ] ℝ),
      (∀ (ν : SignedMeasure X) (f : C₀(X, ℝ)),
        ∃ hf : signedIntegrable ν (f : X → ℝ),
          T ν f = signedIntegral ν f hf) ∧
      (∀ ν, isRadon ν.variation → ‖T ν‖ = (ν.variation univ).toReal) ∧
      (∀ L : C₀(X, ℝ) →L[ℝ] ℝ,
        ∃! ν : SignedMeasure X, isRadon ν.variation ∧ T ν = L) := by
  intro X _ _ _
  obtain ⟨T, happly, hnorm, _, hrepr⟩ := CzeroDuality.real_duality X
  refine ⟨T, happly, fun ν hν => hnorm ν ((signedRadon_iff_variation ν).mpr hν), ?_⟩
  intro L
  obtain ⟨ν, ⟨hν, he⟩, hu⟩ := hrepr L
  refine ⟨ν, ⟨(signedRadon_iff_variation ν).mp hν, he⟩, ?_⟩
  exact fun η hη => hu η ⟨(signedRadon_iff_variation η).mpr hη.1, hη.2⟩

theorem complex_duality :
  ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X],
    ∃ T : ComplexMeasure X →ₗ[ℂ] (C₀(X, ℂ) →L[ℂ] ℂ),
      (∀ (ν : ComplexMeasure X) (f : C₀(X, ℂ)),
        ∃ hf : complexIntegrable ν (f : X → ℂ),
          T ν f = complexIntegral ν f hf) ∧
      (∀ ν, isRadon ν.variation → ‖T ν‖ = (ν.variation univ).toReal) ∧
      (∀ L : C₀(X, ℂ) →L[ℂ] ℂ,
        ∃! ν : ComplexMeasure X, isRadon ν.variation ∧ T ν = L) := by
  intro X _ _ _
  obtain ⟨T, happly, hnorm, _, hrepr⟩ := CzeroDuality.complex_duality X
  refine ⟨T, happly, fun ν hν => hnorm ν ((complexRadon_iff_variation ν).mpr hν), ?_⟩
  intro L
  obtain ⟨ν, ⟨hν, he⟩, hu⟩ := hrepr L
  refine ⟨ν, ⟨(complexRadon_iff_variation ν).mp hν, he⟩, ?_⟩
  exact fun η hη => hu η ⟨(complexRadon_iff_variation η).mpr hη.1, hη.2⟩

end JointAnalysis.AN03.FiniteRadonDual
