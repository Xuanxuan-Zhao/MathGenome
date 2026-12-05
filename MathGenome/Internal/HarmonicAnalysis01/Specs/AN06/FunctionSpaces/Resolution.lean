import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DyadicPieces

/-! # The inhomogeneous dyadic resolution of the identity -/

open Filter
open scoped BigOperators Topology

namespace Specs.AN06.FunctionSpaces

open Specs.AN06.Fourier

/-- The sum of the pieces from zero through J is the multiplier of the dilated cutoff. -/
def sumDyadicPieceEqMultiplierType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (J : ℕ) (f : Tempered.Distribution d),
    (∑ j ∈ Finset.range (J + 1), dyadicPiece χ j f) =
      Tempered.multiplier (fun ξ : Euclidean d => (χ (((2 : ℝ) ^ J)⁻¹ • ξ) : ℂ)) f

/-- Multiplication by the dilated cutoff converges to the identity on each Schwartz test. -/
def dyadicCutoffSchwartzTendstoType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (ψ : Schwartz d),
    Tendsto (fun J : ℕ =>
      SchwartzMap.smulLeftCLM ℂ (fun ξ : Euclidean d => (χ (((2 : ℝ) ^ J)⁻¹ • ξ) : ℂ)) ψ)
      atTop (𝓝 ψ)

/-- The finite dyadic sums reconstruct every tempered distribution in the topology of
pointwise convergence on Schwartz tests. -/
def sumDyadicPieceTendstoType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (f : Tempered.Distribution d),
    Tendsto (fun J : ℕ => ∑ j ∈ Finset.range (J + 1), dyadicPiece χ j f) atTop (𝓝 f)

end Specs.AN06.FunctionSpaces
