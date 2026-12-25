import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Completion
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_NashDimension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Normalization

namespace Specs.GEO13_CompletedLift

open JointGeometry.Nash IsLocalRing
open Specs.GEO13_ChartTaylor Specs.JointGeometry.RealAffine Specs.JointGeometry.Completion

/-- The normalization point and its completed chart. The basis consists of the
classes of the original parameters pulled back along the normalization. -/
structure Lift {A : Type} [CommRing A] [Algebra ℝ A] [IsDomain A] {d : ℕ}
    (p : realPoints A) (T : A →ₐ[ℝ] Series d) (t : Fin d → A) where
  substitution : normalization A →ₐ[ℝ] Series d
  substitution_extends : substitution.comp (normalizationMap A) = T
  point : realPoints (normalization A)
  point_apply : ∀ b, point b = MvPowerSeries.constantCoeff (substitution b)
  point_over : normalizationProjection point = p
  completion : completedLocalRingAt point ≃ₐ[ℝ] Series d
  completion_extends : ∀ b,
    completion (algebraMap (localRingAt point) (completedLocalRingAt point)
      (algebraMap (normalization A) (localRingAt point) b)) = substitution b
  regular : IsRegularLocalRing (localRingAt point)
  basis : Module.Basis (Fin d) (ResidueField (localRingAt point)) (CotangentSpace (localRingAt point))
  basis_apply : ∀ i, ∃ h : algebraMap (normalization A) (localRingAt point)
      (normalizationMap A (t i)) ∈ maximalIdeal (localRingAt point),
    basis i = toCotangentSpace (localRingAt point) ⟨_, h⟩

/-- The algebraic completion argument applies to the actual Taylor substitution
at every point and every centered coordinate chart of the connected manifold. -/
def CompletedLift : Prop :=
  ∀ {n d : ℕ} {M : Set (Euclidean n)}, IsAffineNashManifoldOfDim M d →
    IsConnected M → ∀ (p : M) (c : CenteredChart (d := d) M p),
    let W := zariskiClosure (coordinates n '' M)
    let A := coordRing W
    let mk : Poly n →+* A := Ideal.Quotient.mk (vanishingIdeal W)
    let wp : W := ⟨coordinates n p.val, fun _P hP =>
      (Ideal.mem_iInf.mp hP) ⟨coordinates n p.val, Set.mem_image_of_mem _ p.property⟩⟩
    let t : Fin d → A := fun i =>
      mk (MvPolynomial.X (c.indices i) - MvPolynomial.C (coordinates n p.val (c.indices i)))
    ∃ hA : IsDomain A, letI := hA
    ∃ T : A →ₐ[ℝ] Series d,
      Function.Injective T ∧
      (∀ P : Poly n, IsTaylorSeries
        (fun x => MvPolynomial.eval (coordinates n (c.param x)) P) (T (mk P))) ∧
      (∀ i, T (t i) = MvPowerSeries.X i) ∧
      Nonempty (Lift (evalPoint wp) T t)

end Specs.GEO13_CompletedLift
