import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.QcIntegration
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Maps

open Set MeasureTheory

namespace YeChenII.DeformSpec

open DiskSpec CoefficientSpec QcSpec QcIntegrationSpec RatdefsSpec DegreeDefsSpec
open TransitionSpec

/-- The weak equation in any univalent holomorphic plane parametrization. -/
def beltrami_in_local_coordinate_type : Prop :=
  ∀ {U : Set S} {V : Set ℂ} {β : SphereCoefficient U} {H : S → S} {Y : ℂ → S},
    SphereWeakBeltrami U β H → PlaneSphereUnivalentOn V Y → MapsTo Y V U →
    PlaneSphereWeakBeltrami V (planeSphereBeltramiPull Y β) (H ∘ Y)

/-- A local holomorphic change with invariant coefficient gives a conformal conjugate. -/
def invariant_beltrami_conjugate_on_type : Prop :=
  ∀ {k : ℝ} {p q : Fin 3 → S} {β : SphereCoefficient univ} {H : S ≃ₜ S}
    {U : Set S} {f : S → S},
    k < 1 → (∀ᵐ x ∂sphericalArea, ‖β x‖ ≤ k) → NormalizedBeltramiSolution p q β H →
    SphereUnivalentOn U f →
    (sphereBeltramiPull f β =ᵐ[sphericalArea.restrict U] β) →
    SphereHolomorphicOn (H '' U) (H ∘ f ∘ H.symm)

/-- The degree and all pointwise multiplicities of the rational map are preserved. -/
def invariant_beltrami_rational_conjugate_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {k : ℝ} {p q : Fin 3 → S} {β : SphereCoefficient univ}
    {H : S ≃ₜ S},
    k < 1 → (∀ᵐ x ∂sphericalArea, ‖β x‖ ≤ k) → NormalizedBeltramiSolution p q β H →
    sphereCoefficientInvariant f.val β →
    SphereHolomorphicOn (H '' (univ \ criticalSet univ f.val)) (H ∘ f.val ∘ H.symm) ∧
    ∃ g : Rat d, g.val = H ∘ f.val ∘ H.symm ∧
      ∀ x, localDegree g.val (H x) = localDegree f.val x

/-- A plane period is taken to a nonzero translation in the straightened coordinate. -/
def beltrami_conjugates_period_type : Prop :=
  ∀ {k : ℝ} {p q : Fin 3 → S} {β : SphereCoefficient univ} {H : S ≃ₜ S} {a : ℂ},
    k < 1 → (∀ᵐ x ∂sphericalArea, ‖β x‖ ≤ k) → NormalizedBeltramiSolution p q β H →
    H sphereInfty = sphereInfty → a ≠ 0 →
    (∀ᵐ z ∂planeArea, β (sphereFinite (z + a)) = β (sphereFinite z)) →
    ∃ b : ℂ, b ≠ 0 ∧ ∀ z,
      H (sphereFinite (z + a)) = sphereFinite (finiteChart (H (sphereFinite z)) + b)

/-- With three prescribed fixed points, the solution for the zero coefficient is identity. -/
def normalized_zero_beltrami_type : Prop :=
  ∀ {p : Fin 3 → S} {H : S ≃ₜ S},
    NormalizedBeltramiSolution p p (0 : SphereCoefficient univ) H →
    (H : S → S) = id

end YeChenII.DeformSpec
