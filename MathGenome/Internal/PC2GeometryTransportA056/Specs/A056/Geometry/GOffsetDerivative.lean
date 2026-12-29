import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData
import Mathlib.Analysis.Calculus.FDeriv.Basic

open MeasureTheory
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.GOffsetDerivativeSpec

def offsetDerivative : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ι : Type} [Fintype ι] (u : ι → V) (a : ι → ℝ),
    2 ≤ Module.finrank ℝ V → Function.Injective u → (∀ i, ‖u i‖ = 1) →
    Bornology.IsBounded (rowPolyhedron u a) → (interior (rowPolyhedron u a)).Nonempty →
    let A := fun i => volume.real
      {y : (ℝ ∙ u i)ᗮ | (y : V) + a i • u i ∈ rowPolyhedron u a}
    HasFDerivAt (fun b => volume.real (rowPolyhedron u b))
      (∑ i, A i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) a ∧
    (Module.finrank ℝ V : ℝ) * volume.real (rowPolyhedron u a) = ∑ i, a i * A i

end A056.Geometry.GOffsetDerivativeSpec
