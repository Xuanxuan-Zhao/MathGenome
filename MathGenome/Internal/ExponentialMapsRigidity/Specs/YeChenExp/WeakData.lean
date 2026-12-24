import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch07.SphereHolomorphic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

noncomputable section

open MeasureTheory
open scoped ENNReal Topology ContDiff

namespace Specs.YeChenExp.WeakData

/-- Smooth real- or complex-valued tests with compact support contained in the open set.
The order `∞` allows smooth cutoffs. The larger order `ω` requires analyticity. -/
def IsWeakTest {𝕜 : Type} [RCLike 𝕜] (U : Set ℂ) (φ : ℂ → 𝕜) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- Local square integrability on a plane open set. -/
def LocallyL2On {𝕜 : Type} [RCLike 𝕜] (U : Set ℂ) (f : ℂ → 𝕜) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U → MemLp f 2 (Base.planeArea.restrict K)

/-- The distributional directional derivative is represented by a locally
integrable function. Pairings are complex bilinear. -/
def HasWeakPartialOn {𝕜 : Type} [RCLike 𝕜] (U : Set ℂ) (v : ℂ) (f g : ℂ → 𝕜) : Prop :=
  IsOpen U ∧ LocallyIntegrableOn f U Base.planeArea ∧
    LocallyIntegrableOn g U Base.planeArea ∧
    ∀ φ, IsWeakTest U φ →
      (∫ z in U, g z * φ z ∂Base.planeArea) =
        -(∫ z in U, f z * (fderiv ℝ φ z) v ∂Base.planeArea)

/-- Weak Cartesian derivatives in the positively oriented basis `1, I`. -/
def HasWeakGradientOn {𝕜 : Type} [RCLike 𝕜] (U : Set ℂ) (f dx dy : ℂ → 𝕜) : Prop :=
  LocallyL2On U f ∧ LocallyL2On U dx ∧ LocallyL2On U dy ∧
    HasWeakPartialOn U 1 f dx ∧ HasWeakPartialOn U Complex.I f dy

def SobolevOn {𝕜 : Type} [RCLike 𝕜] (U : Set ℂ) (f : ℂ → 𝕜) : Prop :=
  ∃ dx dy, HasWeakGradientOn U f dx dy

/-- The `∂` coefficient of a real differential, expressed using its two columns. -/
def wirtinger (x y : ℂ) : ℂ := (x - Complex.I * y) / 2

/-- The `∂̄` coefficient of a real differential, expressed using its two columns. -/
def wirtingerBar (x y : ℂ) : ℂ := (x + Complex.I * y) / 2

/-- Distributional `∂` for locally integrable functions. -/
def HasWeakDzOn (U : Set ℂ) (f g : ℂ → ℂ) : Prop :=
  IsOpen U ∧ LocallyIntegrableOn f U Base.planeArea ∧
    LocallyIntegrableOn g U Base.planeArea ∧
    ∀ φ, IsWeakTest U φ →
      (∫ z in U, g z * φ z ∂Base.planeArea) =
        -(∫ z in U, f z * wirtinger ((fderiv ℝ φ z) 1)
          ((fderiv ℝ φ z) Complex.I) ∂Base.planeArea)

/-- Distributional `∂̄` for locally integrable functions, with no assumption
about the individual weak real partial derivatives. -/
def HasWeakDbarOn (U : Set ℂ) (f g : ℂ → ℂ) : Prop :=
  IsOpen U ∧ LocallyIntegrableOn f U Base.planeArea ∧
    LocallyIntegrableOn g U Base.planeArea ∧
    ∀ φ, IsWeakTest U φ →
      (∫ z in U, g z * φ z ∂Base.planeArea) =
        -(∫ z in U, f z * wirtingerBar ((fderiv ℝ φ z) 1)
          ((fderiv ℝ φ z) Complex.I) ∂Base.planeArea)

/-- A sphere Beltrami coefficient represented by its finite coordinate function.
Measurability is taken with respect to the completed planar area. -/
abbrev SphereBeltramiCoefficient := ℂ → ℂ

def IsMeasurableBeltrami (β : SphereBeltramiCoefficient) : Prop :=
  AEMeasurable β Base.planeArea

def BeltramiBound (β : SphereBeltramiCoefficient) (k : ℝ) : Prop :=
  ∀ᵐ z ∂Base.planeArea, ‖β z‖ ≤ k

abbrev SphereChart := D12Complex.SphereCoordinate

abbrev sphereChart := D12Complex.sphereCoordinate

/-- Coefficient in the chosen source chart. At reciprocal zero, division
supplies an arbitrary representative of the immaterial point value. -/
def beltramiInChart : SphereChart → SphereBeltramiCoefficient → ℂ → ℂ
  | .finite, β => β
  | .reciprocal, β => Field.pullback (fun u : ℂ => u⁻¹) β

/-- Derivative of inversion at the finite coordinate `z`. -/
def reciprocalDerivative (z : ℂ) : ℂ := -(z ^ 2)⁻¹

/-- A sphere tangent field is specified by its finite coefficient and its
coefficient at infinity in the reciprocal coordinate. -/
structure SphereVectorField where
  finite : ℂ → ℂ
  atInfinity : ℂ

/-- On the overlap the tangent vector transforms by the derivative of inversion. -/
def vectorInChart : SphereChart → SphereVectorField → ℂ → ℂ
  | .finite, V => V.finite
  | .reciprocal, V => fun u => if u = 0 then V.atInfinity else -(u ^ 2) * V.finite u⁻¹

def ContinuousSphereVectorField (V : SphereVectorField) : Prop :=
  ∀ c, Continuous (vectorInChart c V)

def SobolevSphereVectorField (V : SphereVectorField) : Prop :=
  ∀ c, SobolevOn Set.univ (vectorInChart c V)

def VectorDbarEquation (V : SphereVectorField) (ν : SphereBeltramiCoefficient) : Prop :=
  ∀ c, HasWeakDbarOn Set.univ (vectorInChart c V) (beltramiInChart c ν)

def normalizationMark : ℂ := (2 * Real.pi : ℝ) * Complex.I

def NormalizedVectorField (V : SphereVectorField) : Prop :=
  V.finite 0 = 0 ∧ V.finite normalizationMark = 0 ∧ V.atInfinity = 0

/-- Valid source coordinates for a pair of sphere charts. -/
def chartMapDomain (H : Base.Sphere → Base.Sphere) (c d : SphereChart) : Set ℂ :=
  (sphereChart c).target ∩ (sphereChart c).symm ⁻¹' (H ⁻¹' (sphereChart d).source)

def chartMap (H : Base.Sphere → Base.Sphere) (c d : SphereChart) : ℂ → ℂ :=
  (sphereChart d) ∘ H ∘ (sphereChart c).symm

/-- Winding number one via a lift of the argument on the parameter interval.
The displacement must stay nonzero, including at the endpoints. -/
def HasPositiveUnitWinding (γ : ℝ → ℂ) : Prop :=
  let J := Set.Icc (0 : ℝ) 1
  (∀ t ∈ J, γ t ≠ 0) ∧
    ∃ θ : ℝ → ℝ, ContinuousOn θ J ∧ θ 1 - θ 0 = 2 * Real.pi ∧
      ∀ t ∈ J, (γ t / (‖γ t‖ : ℂ)) = Complex.exp ((θ t : ℂ) * Complex.I)

/-- A sphere homeomorphism preserves orientation when in each valid chart pair
the images of sufficiently small positive circles have index one about the
image of their center. -/
def OrientationPreserving (H : Base.Sphere ≃ₜ Base.Sphere) : Prop :=
  ∀ (c d : SphereChart) (x : ℂ), x ∈ chartMapDomain H c d →
    ∃ R > (0 : ℝ), Metric.closedBall x R ⊆ chartMapDomain H c d ∧
      ∀ r : ℝ, 0 < r → r ≤ R →
        HasPositiveUnitWinding (fun t =>
          chartMap H c d (x + (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) -
            chartMap H c d x)

def SolvesBeltramiOn (U : Set ℂ) (h β : ℂ → ℂ) : Prop :=
  ∃ dx dy, HasWeakGradientOn U h dx dy ∧
    ∀ᵐ z ∂Base.planeArea.restrict U,
      wirtingerBar (dx z) (dy z) = β z * wirtinger (dx z) (dy z)

def SolvesSphereBeltrami (H : Base.Sphere ≃ₜ Base.Sphere)
    (β : SphereBeltramiCoefficient) : Prop :=
  ∀ c d, SolvesBeltramiOn (chartMapDomain H c d) (chartMap H c d)
    (beltramiInChart c β)

def IsNormalizedBeltramiSolution (β : SphereBeltramiCoefficient)
    (H : Base.Sphere ≃ₜ Base.Sphere) : Prop :=
  OrientationPreserving H ∧
    H D12Complex.sphereInfty = D12Complex.sphereInfty ∧
    H (D12Complex.sphereFinite 0) = D12Complex.sphereFinite 0 ∧
    H (D12Complex.sphereFinite normalizationMark) = D12Complex.sphereFinite normalizationMark ∧
    SolvesSphereBeltrami H β

def sphericalScale (z : ℂ) : ℝ := 1 / (1 + ‖z‖ ^ 2)

/-- Squared Hilbert–Schmidt norm in the spherical metrics. The arguments
`p, q` are the complex-linear and complex-antilinear coefficients of the
differential between coordinates `z, w`. -/
def sphericalHilbertSchmidtSq (z w p q : ℂ) : ℝ :=
  (sphericalScale w / sphericalScale z) ^ 2 * (2 * (‖p‖ ^ 2 + ‖q‖ ^ 2))

/-- Spherical Dirichlet energy from weak or classical differential columns.
The finite chart covers the source up to a spherical null point. Choose
the reciprocal target chart at the target pole. -/
def sphericalDirichletEnergy (H : Base.Sphere → Base.Sphere)
    (dx dy : SphereChart → SphereChart → ℂ → ℂ) : ℝ≥0∞ := by
  classical
  exact ∫⁻ s in Base.finiteChart.source,
    let z := Base.finiteChart s
    let d : SphereChart := if H s = D12Complex.sphereInfty then .reciprocal else .finite
    let w := sphereChart d (H s)
    ENNReal.ofReal (sphericalHilbertSchmidtSq z w
      (wirtinger (dx .finite d z) (dy .finite d z))
      (wirtingerBar (dx .finite d z) (dy .finite d z))) ∂Base.sphericalArea

/-- A Sobolev sphere map with actual weak derivative columns in each chart pair
and the indicated spherical energy. -/
def HasSphereDirichletEnergy (H : Base.Sphere → Base.Sphere) (E : ℝ≥0∞) : Prop :=
  Continuous H ∧ ∃ dx dy : SphereChart → SphereChart → ℂ → ℂ,
    (∀ c d, HasWeakGradientOn (chartMapDomain H c d) (chartMap H c d) (dx c d) (dy c d)) ∧
    E = sphericalDirichletEnergy H dx dy

/-- Energy of a smooth sphere map, computed from its real chart derivatives. -/
def smoothSphericalDirichletEnergy (H : Base.Sphere → Base.Sphere) : ℝ≥0∞ :=
  sphericalDirichletEnergy H (fun c d z => (fderiv ℝ (chartMap H c d) z) 1)
    (fun c d z => (fderiv ℝ (chartMap H c d) z) Complex.I)

def reciprocal_beltrami_type : Prop :=
  ∀ (β : SphereBeltramiCoefficient) (u : ℂ), u ≠ 0 →
    beltramiInChart .reciprocal β u =
      β u⁻¹ * (starRingEnd ℂ (reciprocalDerivative u) / reciprocalDerivative u)

def sphericalHilbertSchmidtSq_columns_type : Prop :=
  ∀ z w x y : ℂ,
    sphericalHilbertSchmidtSq z w (wirtinger x y) (wirtingerBar x y) =
      (sphericalScale w / sphericalScale z) ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)

def sphericalHilbertSchmidtSq_source_inv_type : Prop :=
  ∀ z w p q : ℂ, z ≠ 0 →
    sphericalHilbertSchmidtSq z⁻¹ w (p * reciprocalDerivative z⁻¹)
      (q * starRingEnd ℂ (reciprocalDerivative z⁻¹)) =
    sphericalHilbertSchmidtSq z w p q

def sphericalHilbertSchmidtSq_target_inv_type : Prop :=
  ∀ z w p q : ℂ, w ≠ 0 →
    sphericalHilbertSchmidtSq z w⁻¹ (reciprocalDerivative w * p)
      (reciprocalDerivative w * q) =
    sphericalHilbertSchmidtSq z w p q

abbrev IsWeakTest_type := {𝕜 : Type} → [RCLike 𝕜] → Set ℂ → (ℂ → 𝕜) → Prop
abbrev LocallyL2On_type := {𝕜 : Type} → [RCLike 𝕜] → Set ℂ → (ℂ → 𝕜) → Prop
abbrev HasWeakPartialOn_type := {𝕜 : Type} → [RCLike 𝕜] → Set ℂ → ℂ → (ℂ → 𝕜) → (ℂ → 𝕜) → Prop
abbrev HasWeakGradientOn_type := {𝕜 : Type} → [RCLike 𝕜] → Set ℂ → (ℂ → 𝕜) → (ℂ → 𝕜) → (ℂ → 𝕜) → Prop
abbrev SobolevOn_type := {𝕜 : Type} → [RCLike 𝕜] → Set ℂ → (ℂ → 𝕜) → Prop
abbrev wirtinger_type := ℂ → ℂ → ℂ
abbrev wirtingerBar_type := ℂ → ℂ → ℂ
abbrev HasWeakDzOn_type := Set ℂ → (ℂ → ℂ) → (ℂ → ℂ) → Prop
abbrev HasWeakDbarOn_type := Set ℂ → (ℂ → ℂ) → (ℂ → ℂ) → Prop
abbrev SphereBeltramiCoefficient_type := Type
abbrev IsMeasurableBeltrami_type := SphereBeltramiCoefficient → Prop
abbrev BeltramiBound_type := SphereBeltramiCoefficient → ℝ → Prop
abbrev SphereChart_type := Type
abbrev SphereChart_value : SphereChart_type := SphereChart
abbrev sphereChart_type := SphereChart → PartialEquiv Base.Sphere ℂ
abbrev beltramiInChart_type := SphereChart → SphereBeltramiCoefficient → ℂ → ℂ
abbrev reciprocalDerivative_type := ℂ → ℂ
abbrev SphereVectorField_type := Type
abbrev SphereVectorField_value : SphereVectorField_type := SphereVectorField
abbrev vectorInChart_type := SphereChart → SphereVectorField → ℂ → ℂ
abbrev ContinuousSphereVectorField_type := SphereVectorField → Prop
abbrev SobolevSphereVectorField_type := SphereVectorField → Prop
abbrev VectorDbarEquation_type := SphereVectorField → SphereBeltramiCoefficient → Prop
abbrev normalizationMark_type := ℂ
abbrev NormalizedVectorField_type := SphereVectorField → Prop
abbrev chartMapDomain_type := (Base.Sphere → Base.Sphere) → SphereChart → SphereChart → Set ℂ
abbrev chartMap_type := (Base.Sphere → Base.Sphere) → SphereChart → SphereChart → ℂ → ℂ
abbrev HasPositiveUnitWinding_type := (ℝ → ℂ) → Prop
abbrev OrientationPreserving_type := (Base.Sphere ≃ₜ Base.Sphere) → Prop
abbrev SolvesBeltramiOn_type := Set ℂ → (ℂ → ℂ) → (ℂ → ℂ) → Prop
abbrev SolvesSphereBeltrami_type := (Base.Sphere ≃ₜ Base.Sphere) → SphereBeltramiCoefficient → Prop
abbrev IsNormalizedBeltramiSolution_type := SphereBeltramiCoefficient → (Base.Sphere ≃ₜ Base.Sphere) → Prop
abbrev sphericalScale_type := ℂ → ℝ
abbrev sphericalHilbertSchmidtSq_type := ℂ → ℂ → ℂ → ℂ → ℝ
abbrev sphericalDirichletEnergy_type := (Base.Sphere → Base.Sphere) →
  (SphereChart → SphereChart → ℂ → ℂ) → (SphereChart → SphereChart → ℂ → ℂ) → ℝ≥0∞
abbrev HasSphereDirichletEnergy_type := (Base.Sphere → Base.Sphere) → ℝ≥0∞ → Prop
abbrev smoothSphericalDirichletEnergy_type := (Base.Sphere → Base.Sphere) → ℝ≥0∞

end Specs.YeChenExp.WeakData
