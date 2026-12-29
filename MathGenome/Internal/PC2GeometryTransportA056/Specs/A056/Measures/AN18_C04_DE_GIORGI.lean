import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterSurface

open MeasureTheory
open scoped RealInnerProductSpace
namespace A056

def deGiorgiSpec : Prop :=
  ∀ {n : ℕ} [NeZero n] {Ω s : Set (E n)}, IsOpen Ω →
    HasLocallyFinitePerimeter Ω s → ∀ {μ : Measure Ω} {ν : Ω → E n},
    IsOutwardPolar s μ ν →
    CountablyRectifiable (n-1) (reducedBoundary μ ν) ∧
    (∀ᵐ x ∂(H (n-1 : ℕ)).restrict (reducedBoundary μ ν),
      ∃ P : G n (n-1), HasApproxTangent (reducedBoundary μ ν) x P ∧
        (planeSubspace P : Set (E n)) = {z | ⟪z, reducedNormal μ ν x⟫ = 0} ∧
        ∀ Q : G n (n-1), HasApproxTangent (reducedBoundary μ ν) x Q → Q = P) ∧
    μ.map Subtype.val = (H (n-1 : ℕ)).restrict (reducedBoundary μ ν) ∧
    ∀ X, IsBVTest Ω X →
      (∫ x in s, divergence X x ∂euclideanVolume n) =
        ∫ x in reducedBoundary μ ν, ⟪X x, reducedNormal μ ν x⟫ ∂H (n-1 : ℕ)

end A056
