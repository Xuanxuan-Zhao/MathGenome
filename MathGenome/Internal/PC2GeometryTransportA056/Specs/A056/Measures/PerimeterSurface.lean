import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ReducedGraphs

open MeasureTheory
open scoped RealInnerProductSpace
namespace A056

/-- Surface representation in the open domain. The ambient pushforward may
have infinite mass near the frontier, so finiteness is asserted inside Ω. -/
def perimeterSurfaceSpec : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {Ω s : Set (E n)}, IsOpen Ω →
    HasLocallyFinitePerimeter Ω s → ∀ {μ : Measure Ω} {ν : Ω → E n},
    IsOutwardPolar s μ ν →
    (∀ᵐ x ∂μ, x.val ∈ reducedBoundary μ ν ∧ ν x = reducedNormal μ ν x.val) ∧
    (∀ K : Set (E n), IsCompact K → K ⊆ Ω →
      H (n-1 : ℕ) (reducedBoundary μ ν ∩ K) < ⊤) ∧
    μ.map Subtype.val ≪ (H (n-1 : ℕ)).restrict (reducedBoundary μ ν) ∧
    μ.map Subtype.val = (H (n-1 : ℕ)).restrict (reducedBoundary μ ν) ∧
    ∀ᵐ x ∂(H (n-1 : ℕ)).restrict (reducedBoundary μ ν),
      ∃ P : G n (n-1), HasApproxTangent (reducedBoundary μ ν) x P ∧
        (planeSubspace P : Set (E n)) = {z | ⟪z, reducedNormal μ ν x⟫ = 0} ∧
        ∀ Q : G n (n-1), HasApproxTangent (reducedBoundary μ ν) x Q → Q = P

end A056
