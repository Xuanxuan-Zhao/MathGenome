import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Topology.EMetricSpace.Lipschitz

open MeasureTheory TopologicalSpace
open scoped NNReal Topology ContDiff

namespace A056.RademacherPartSpec

/-- The columns of the Fréchet derivative in orthonormal coordinates give
the weak partials. Test functions are smooth ambient zero extensions. -/
def rademacherPart : Prop :=
  ∀ {d q : ℕ} {U : Set (E d)} (hU : IsOpen U) {f : E d → E q},
    LocallyLipschitzOn U f →
    (∀ᵐ x ∂volume.restrict U, DifferentiableAt ℝ f x) ∧
    (∀ (i : Fin q) (j : Fin d),
      LocallyIntegrableOn (fun x => f x i) U volume ∧
      LocallyIntegrableOn
        (fun x => fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ j) i) U volume ∧
      ∀ φ : TestFunction (⟨U, hU⟩ : Opens (E d)) ℝ ⊤,
        (∫ x in U, fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ j) i * φ x) =
          -(∫ x in U, f x i * fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j))) ∧
    (∀ (x : E d) (V : Set (E d)) (L : ℝ≥0), V ∈ 𝓝 x →
      LipschitzOnWith L f V → ‖fderiv ℝ f x‖ ≤ L)

end A056.RademacherPartSpec
