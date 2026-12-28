import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.Inertia
import Mathlib.Topology.OpenPartialHomeomorph.Defs

open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.Symmetry.Model
open Filter Topology

namespace Specs.FourVolumeAnalysis.AN02

def signedSquares_inertia : Prop :=
  ∀ {n : ℕ} (U : Set (E n)) (f : E n → ℝ) (a : E n),
    IsOpen U → a ∈ U → ContDiffOn ℝ 2 f U → fderiv ℝ f a = 0 →
    (hessian f a).det ≠ 0 →
    ∀ (χ : OpenPartialHomeomorph (E n) (E n)), a ∈ χ.source →
    ContDiffOn ℝ 1 χ χ.source → ContDiffOn ℝ 1 χ.symm χ.target →
    ∀ (ε : Fin n → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) →
    ∀ c : ℝ, (∀ᶠ x in 𝓝 a, f x = c + ∑ i, ε i * (χ x i)^2) →
    {i | 0 < ε i}.ncard = sigPos (hessian f a).toQuadraticForm' ∧
    {i | ε i < 0}.ncard = sigNeg (hessian f a).toQuadraticForm'

end Specs.FourVolumeAnalysis.AN02
