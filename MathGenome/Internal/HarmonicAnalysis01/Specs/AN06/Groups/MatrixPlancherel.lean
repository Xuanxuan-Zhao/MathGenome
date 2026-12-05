import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.MatrixFourierData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.PeterWeyl

namespace AN06.Groups.MatrixPlancherelSpecs

open Filter
open scoped ENNReal Topology
open MatrixFourierSpecs

universe u

/-- The integral matrix transform is unitary in the weighted Hilbert coordinates.
Its inverse sums the trace expressions over finite sets of whole blocks. -/
def unitaryProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    ∃ F : CompactL2 G ≃ₗᵢ[ℂ] MatrixHilbertSum G,
      (∀ f, (F f : CoefficientIndex G → ℂ) = scaledEntriesValue (matrixFourierL2Value f)) ∧
      (∀ f, toMatricesValue (F f) = matrixFourierL2Value f) ∧
      ∀ a : MatrixHilbertSum G,
        Tendsto (fun s : Finset (UnitaryDual G) =>
          compactContinuousToLp G 2 (finiteInverseValue (toMatricesValue a) s))
          atTop (𝓝 (F.symm a))

/-- The integral transform has summable dimension-weighted Hilbert–Schmidt squares. -/
def parsevalProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (f : CompactL2 G),
    Summable (fun π : UnitaryDual G =>
      (π.dim : ℝ) * hilbertSchmidtSqValue (matrixFourierL2Value f π)) ∧
    ‖f‖ ^ 2 = ∑' π : UnitaryDual G,
      (π.dim : ℝ) * hilbertSchmidtSqValue (matrixFourierL2Value f π)

/-- Inversion in Haar L² over finite sets directed by inclusion. -/
def inversionL2Prop : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (f : CompactL2 G),
    Tendsto (fun s : Finset (UnitaryDual G) =>
      compactContinuousToLp G 2 (finiteInverseValue (matrixFourierL2Value f) s)) atTop (𝓝 f)

end AN06.Groups.MatrixPlancherelSpecs
