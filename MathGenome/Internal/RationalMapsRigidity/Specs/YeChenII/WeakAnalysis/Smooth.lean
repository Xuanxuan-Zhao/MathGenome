import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.NonzeroDerivative
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Mobius
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Orientation

open Set Filter MeasureTheory
open scoped Topology ContDiff
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.SmoothSpec

open DiskSpec QcSpec CoefficientSpec NonzeroDerivativeSpec MobiusSpec OrientationSpec

abbrev SphereSmooth_type := (S → S) → Prop
abbrev PositiveSphereJacobian_type := (S → S) → Prop
abbrev SmoothSphereBeltrami_type := (ℂ → ℂ) → (S → S) → Prop

/-- Smoothness in each pair of standard conformal charts on its valid domain. -/
def SphereSmooth (F : S → S) : Prop :=
  Continuous F ∧ ∀ c d : SphereCoordinate,
    ContDiffOn ℝ ∞ (sphereMapIn F c d) (sphereMapCoordinateDomain univ F c d)

def PositiveSphereJacobian (F : S → S) : Prop :=
  ∀ c d : SphereCoordinate, ∀ z ∈ sphereMapCoordinateDomain univ F c d,
    0 < (fderiv ℝ (sphereMapIn F c d) z).det

/-- The pointwise Beltrami equation in all valid conformal chart pairs.
The coefficient is written as its finite representative, with value zero at infinity. -/
def SmoothSphereBeltrami (β : ℂ → ℂ) (F : S → S) : Prop :=
  SphereSmooth F ∧ ∀ c d : SphereCoordinate, ∀ z ∈ sphereMapCoordinateDomain univ F c d,
    planeDbar (sphereMapIn F c d) z =
      sphereCoefficientIn c (fun x => OnePoint.elim x 0 β) z *
        planeDz (sphereMapIn F c d) z

/-- The reciprocal expression extended by the coordinate value for infinity. -/
def reciprocalExtension (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else (H z⁻¹)⁻¹

def reciprocalExtension_type := (ℂ → ℂ) → ℂ → ℂ

def reciprocal_extension_type : Prop :=
  ∀ H : ℂ → ℂ, (∃ R > (0 : ℝ), DifferentiableOn ℂ H {z | R < ‖z‖}) →
    Decays (fun z => H z - z) →
    AnalyticAt ℂ (reciprocalExtension H) 0 ∧
      HasDerivAt (reciprocalExtension H) 1 0

def reciprocal_extension_local_inverse_type : Prop :=
  ∀ {H : ℂ → ℂ}, (∃ R > (0 : ℝ), DifferentiableOn ℂ H {z | R < ‖z‖}) →
    Decays (fun z => H z - z) →
    ∃ e : ℂ → ℂ, AnalyticAt ℂ e 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), e (reciprocalExtension H z) = z) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), reciprocalExtension H (e z) = z)

def global_diffeomorphism_type : Prop :=
  ∀ F : S → S, SphereSmooth F → PositiveSphereJacobian F →
    (∃ x y : S, F ⁻¹' {y} = {x}) →
    ∃ G : S ≃ₜ S, (G : S → S) = F ∧ SphereSmooth G.symm ∧ OrientationPreserving G

/-- The sphere extension of the Cauchy transform solution from the plane resolvent. -/
def ExtendsPrincipalSolution (β : ℂ → ℂ) (G : S → S) : Prop :=
  ∃ (u : MultiplierL2Spec.PlaneL2) (f : ℂ → ℂ),
    ResolventSpec.Solves MultiplierL2Spec.beurling β β u ∧ f =ᵐ[planeArea] u ∧
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (∀ z, G (sphereFinite z) = sphereFinite (z + CauchyKernelSpec.transform f z)) ∧
    G sphereInfty = sphereInfty ∧
    AnalyticAt ℂ (sphereMapIn G .reciprocal .reciprocal) 0 ∧
    HasDerivAt (sphereMapIn G .reciprocal .reciprocal) 1 0

/-- The principal solution is a smooth orientation-preserving sphere diffeomorphism. -/
def smooth_principal_solution_type : Prop :=
  ∀ (β : ℂ → ℂ) (k : ℝ), ContDiff ℝ ∞ β → HasCompactSupport β →
    (∀ z, ‖β z‖ ≤ k) → k < 1 →
    ∃ G : S ≃ₜ S, ExtendsPrincipalSolution β G ∧
      SmoothSphereBeltrami β G ∧ SphereSmooth G.symm ∧ OrientationPreserving G

/-- Möbius postcomposition implements any prescribed ordered normalization. -/
def smooth_normalized_solution_type : Prop :=
  ∀ (β : ℂ → ℂ) (k : ℝ), ContDiff ℝ ∞ β → HasCompactSupport β →
    (∀ z, ‖β z‖ ≤ k) → k < 1 →
    ∀ p q : Fin 3 → S, Function.Injective p → Function.Injective q →
    ∃ (G N : S ≃ₜ S),
      ExtendsPrincipalSolution β G ∧ SmoothSphereBeltrami β G ∧ SphereSmooth G.symm ∧ OrientationPreserving G ∧
      D12Complex.Mobius.IsMobiusTransformation (N : S → S) ∧
      NormalizedOnTriples p q (G.trans N) ∧
      SmoothSphereBeltrami β (G.trans N) ∧ SphereSmooth (G.trans N).symm ∧
      OrientationPreserving (G.trans N)

end YeChenII.SmoothSpec
