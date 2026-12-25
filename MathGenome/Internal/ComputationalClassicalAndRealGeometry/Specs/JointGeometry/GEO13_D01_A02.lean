import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LocalLift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Normalization

open Set JointGeometry.Nash
open Specs.JointGeometry.RealAffine

namespace Specs.GEO13_D01_A02

/-- The normalization lifts the inclusion to a Nash diffeomorphism onto an open
subset of the nonsingular real locus. The polynomial representatives of the
normalization projection can be chosen in any affine presentation. -/
def NashNormalizationLift : Prop :=
  ∀ {n d : ℕ} {M : Set (Euclidean n)}, IsAffineNashManifoldOfDim M d →
    IsConnected M →
    let W := zariskiClosure (coordinates n '' M)
    let A := coordRing W
    ∃ hA : IsDomain A, letI := hA
    (∃ (m : ℕ) (π : Poly m →ₐ[ℝ] normalization A), Function.Surjective π) ∧
    ∀ (m : ℕ) (π : Poly m →ₐ[ℝ] normalization A), Function.Surjective π →
      let X := zeroLocus (RingHom.ker π.toRingHom : Set (Poly m))
      let R := {y : Euclidean m | ∃ hy : coordinates m y ∈ X,
        isNonsingularAt (⟨coordinates m y, hy⟩ : X)}
      ∃ (P : Fin n → Poly m) (O : Set (Euclidean m)), IsOpen O ∧
        (∀ j, π (P j) = normalizationMap A
          (Ideal.Quotient.mk (vanishingIdeal W) (MvPolynomial.X j))) ∧
        ∃ e : M ≃ (R ∩ O : Set (Euclidean m)),
          IsNashDiffeomorphism e ∧
          ∀ y, (e.symm y).val = polynomialMap P y.val

end Specs.GEO13_D01_A02
