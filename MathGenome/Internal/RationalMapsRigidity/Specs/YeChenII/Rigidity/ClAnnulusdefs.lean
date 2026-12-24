import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRotation
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClQuad
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClSection
import Mathlib.MeasureTheory.Integral.CircleIntegral

open D12Complex (sphereCoordinate)
open scoped BigOperators

noncomputable section

namespace YeChenII.ClAnnulusdefsSpec

open DiskSpec (S PlaneSphereHolomorphicOn SpherePlaneHolomorphicOn)
open RatdefsSpec (Rat ratIterate)
open ClRotationSpec (HasExactFatouPeriod roundAnnulus)
open DegreeDefsSpec (criticalSet degreeCoordinate)
open CoefficientSpec (SphereVectorField)
open ClQuadSpec (SphereQuadraticDifferential SphereOneForm sphereQuadraticContract)
open ClSectionSpec (SectionAlong holomorphicSections sphereDifferential sectionVectorField)

abbrev IsRotationAnnulusChart_type :=
  {d : ℕ} → Rat d → Set S → ℕ → ℝ → ℝ → (ℂ → S) → (S → ℂ) → ℂ → Prop

/-- The data of a chosen rotation conjugacy for a Fatou component of least period m. -/
def IsRotationAnnulusChart : IsRotationAnnulusChart_type :=
  fun f U m r R φ ψ multiplier =>
    HasExactFatouPeriod f U m ∧
      0 ≤ r ∧ r < R ∧
      PlaneSphereHolomorphicOn (roundAnnulus r R) φ ∧
      SpherePlaneHolomorphicOn U ψ ∧
      Set.MapsTo φ (roundAnnulus r R) U ∧
      Set.MapsTo ψ U (roundAnnulus r R) ∧
      Set.InvOn ψ φ (roundAnnulus r R) U ∧
      ‖multiplier‖ = 1 ∧ (∀ k : ℕ, 0 < k → multiplier ^ k ≠ 1) ∧
      ∀ z ∈ roundAnnulus r R, ratIterate f m (φ z) = φ (multiplier * z)

abbrev annulusCycleNext_type := {m : ℕ} → Fin m → Fin m

/-- Successor in the cyclic order of the components. -/
def annulusCycleNext : annulusCycleNext_type :=
  fun {m} j => ⟨(j.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

abbrev annulusCycleChart_type := {d m : ℕ} → Rat d → (ℂ → S) → Fin m → ℂ → S

/-- The transported parametrization φ_j = f^j ∘ φ₀. -/
def annulusCycleChart : annulusCycleChart_type :=
  fun f φ j => ratIterate f j.val ∘ φ

abbrev annulusCycleDomain_type := {d m : ℕ} → Rat d → (ℂ → S) → ℝ → ℝ → Fin m → Set S

/-- The image of the round annulus under the transported parametrization. -/
def annulusCycleDomain : annulusCycleDomain_type :=
  fun f φ r R j => annulusCycleChart f φ j '' roundAnnulus r R

abbrev annulusCycleInverse_type := {d m : ℕ} → Rat d → (ℂ → S) → ℝ → ℝ → Fin m → S → ℂ

/-- Invert the transported chart on its image using preimages in the round annulus. -/
def annulusCycleInverse : annulusCycleInverse_type :=
  fun f φ r R j => Function.invFunOn (annulusCycleChart f φ j) (roundAnnulus r R)

abbrev annulusCycleQuadratic_type :=
  ∀ {d m : ℕ} (f : Rat d) (φ : ℂ → S) (r R : ℝ) (j : Fin m),
    SphereQuadraticDifferential (annulusCycleDomain f φ r R j)

/-- The quadratic differential (dψ_j/ψ_j)² in the stored source chart. -/
def annulusCycleQuadratic : annulusCycleQuadratic_type :=
  fun f φ r R j => ⟨fun p =>
    let ψ := annulusCycleInverse f φ r R j
    let c := sphereCoordinate (degreeCoordinate p.val)
    (deriv (ψ ∘ c.symm) (c p.val) / ψ p.val) ^ 2⟩

abbrev annulusCircle_type := (ℂ → S) → ℝ → Set S

/-- The trace of a circle of positive radius s in the annular chart. -/
def annulusCircle : annulusCircle_type :=
  fun φ s => φ '' Metric.sphere (0 : ℂ) s

abbrev annulusCircleParam_type := (ℂ → S) → ℝ → ℝ → S

/-- Traverse the contour by increasing angle from 0 to 2π. -/
def annulusCircleParam : annulusCircleParam_type :=
  fun φ s => φ ∘ circleMap 0 s

abbrev annulusCircleLeft_type := (ℂ → S) → ℝ → ℝ → Set S
abbrev annulusCircleRight_type := (ℂ → S) → ℝ → ℝ → Set S

/-- The side to the left of the positive traversal, within the annular chart. -/
def annulusCircleLeft : annulusCircleLeft_type :=
  fun φ r s => φ '' roundAnnulus r s

/-- The side to the right of the positive traversal, within the annular chart. -/
def annulusCircleRight : annulusCircleRight_type :=
  fun φ s R => φ '' roundAnnulus s R

abbrev IsAnnulusContourRadius_type := {d : ℕ} → Rat d → ℕ → (ℂ → S) → ℝ → ℝ → ℝ → Prop

/-- A common interior radius for which every transported contour avoids the critical values. -/
def IsAnnulusContourRadius : IsAnnulusContourRadius_type :=
  fun f m φ r R s =>
    r < s ∧ s < R ∧ ∀ j : Fin m,
      Disjoint (annulusCircle (annulusCycleChart f φ j) s)
        (f.val '' criticalSet Set.univ f.val)

abbrev annulusTangentQuotient_type := ∀ {d : ℕ} (f : Rat d),
  SectionAlong f.val → SphereVectorField

/-- The vector field obtained by dividing a section along f by Df on the regular locus. -/
def annulusTangentQuotient : annulusTangentQuotient_type :=
  fun f Y => sectionVectorField (fun p => Y p / sphereDifferential f.val p)

abbrev annulusContourIntegral_type :=
  {U : Set S} → (ℂ → S) → ℝ → SphereOneForm U → ℂ

/-- Integrate the pullback of a one-form over the positively oriented parameter
circle. The contour lies in U in applications, and the coefficient outside U is
extended by zero. -/
def annulusContourIntegral : annulusContourIntegral_type := by
  classical
  exact fun {U} φ s ω => circleIntegral (fun z =>
    if h : φ z ∈ U then
      ω.coefficient ⟨φ z, h⟩ * deriv (sphereCoordinate (degreeCoordinate (φ z)) ∘ φ) z
    else 0) 0 s

abbrev annulusRotationFunctional_type :=
  ∀ {d : ℕ} (f : Rat d), ℕ → (ℂ → S) → ℝ → ℝ → ℝ → holomorphicSections f.val → ℂ

/-- The normalized sum of the integrals of Q_j contracted with the parameter
tangent divided by Df. The contours use an admissible common radius. -/
def annulusRotationFunctional : annulusRotationFunctional_type :=
  fun f m φ r R s Y =>
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∑ j : Fin m, annulusContourIntegral (annulusCycleChart f φ j) s
        (sphereQuadraticContract (annulusCycleQuadratic f φ r R j)
          (annulusTangentQuotient f Y.val))

end YeChenII.ClAnnulusdefsSpec
