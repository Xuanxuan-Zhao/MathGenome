import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ChartTaylor
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

namespace Specs.GEO13_NashDimension

open JointGeometry.Nash
open Specs.GEO13_ChartTaylor Specs.JointGeometry.RealAffine

/-- The real Zariski closure of a connected affine Nash manifold has the same
dimension. The centered ambient coordinates of its Nash charts give
transcendence bases of the fraction field of its coordinate ring. -/
def NashDimension : Prop :=
  ∀ {n d : ℕ} {M : Set (Euclidean n)},
    IsAffineNashManifoldOfDim M d → IsConnected M →
    let W := zariskiClosure (coordinates n '' M)
    let A := coordRing W
    let mk : Poly n →+* A := Ideal.Quotient.mk (vanishingIdeal W)
    IsDomain A ∧ ringKrullDim A = (d : WithBot ℕ∞) ∧
      Algebra.trdeg ℝ (FractionRing A) = (d : Cardinal) ∧
      ∀ (p : M) (c : CenteredChart (d := d) M p),
        IsTranscendenceBasis ℝ (fun i =>
          algebraMap A (FractionRing A) (mk
            (MvPolynomial.X (c.indices i) -
              MvPolynomial.C (coordinates n p.val (c.indices i)))))

end Specs.GEO13_NashDimension
