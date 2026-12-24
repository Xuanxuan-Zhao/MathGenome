import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClQuad
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Maps

open D12Complex (SphereCoordinate sphereCoordinate)
open Set MeasureTheory
open scoped ENNReal BigOperators Topology

noncomputable section

namespace YeChenII.ClQuadCalcSpec

open ClQuadSpec DiskSpec DegreeDefsSpec CoefficientSpec GermSpec RatdefsSpec

/-- The quadratic order is invariant under a locally biholomorphic change of parameter. -/
def quadraticOrder_pull_chart_type : Prop :=
  ∀ (g q : ℂ → ℂ) (z : ℂ), AnalyticAt ℂ g z → deriv g z ≠ 0 →
    MeromorphicAt q (g z) →
    quadraticOrderAt (quadraticPull g q) z = quadraticOrderAt q (g z)

/-- The order in any standard chart containing the point gives the intrinsic order. -/
def sphereQuadraticOrder_in_chart_type : Prop :=
  ∀ {U : Set S} (q : SphereQuadraticDifferential U) (x : U) (c : SphereCoordinate),
    sphereQuadraticMeromorphic q → x.val ∈ (sphereCoordinate c).source →
    quadraticOrderAt (sphereDifferentialIn c q) (sphereCoordinate c x.val) =
      sphereQuadraticOrderAt q x

/-- The coefficient measures in overlapping coordinates correspond by transport. -/
def quadraticMeasure_chart_change_type : Prop :=
  ∀ (g q : ℂ → ℂ) (U : Set ℂ),
    MeasurableSet U → InjOn g U → (∀ z ∈ U, DifferentiableAt ℂ g z) →
    Measure.map g (quadraticMeasure U (quadraticPull g q)) =
      quadraticMeasure (g '' U) q

/-- These chart representatives give the same measure on the sphere chart source. -/
def sphereQuadraticMeasure_in_chart_type : Prop :=
  ∀ {U : Set S} (q : SphereQuadraticDifferential U) (c : SphereCoordinate),
    MeasurableSet U →
    Measure.map (sphereCoordinate c).symm
      (quadraticMeasure (sphereDifferentialDomain c U) (sphereDifferentialIn c q)) =
        (sphereQuadraticMeasure q).restrict (sphereCoordinate c).source

/-- Contraction with a vector field gives the one-form in either sphere coordinate. -/
def sphereQuadraticContract_in_chart_type : Prop :=
  ∀ {U : Set S} (q : SphereQuadraticDifferential U) (X : SphereVectorField)
    (c : SphereCoordinate) (z : ℂ),
    sphereDifferentialIn c (sphereQuadraticContract q X) z =
      quadraticContract (sphereDifferentialIn c q) (sphereVectorIn c X) z

/-- A change of source parameter on each inverse sheet leaves its pullback unchanged,
and changing the target parameter applies the quadratic law to the sum. -/
def quadraticPush_chart_change_type : Prop :=
  ∀ {ι : Type} (I : Finset ι) (b s : ι → ℂ → ℂ) (q : ι → ℂ → ℂ)
    (t : ℂ → ℂ) (z : ℂ),
    DifferentiableAt ℂ t z →
    (∀ i ∈ I, DifferentiableAt ℂ (b i) (t z)) →
    (∀ i ∈ I, DifferentiableAt ℂ (s i) (b i (t z))) →
    (∑ i ∈ I, quadraticPull (b i ∘ t) (quadraticPull (s i) (q i)) z) =
      quadraticPull t (fun w => ∑ i ∈ I, quadraticPull (s i ∘ b i) (q i) w) z

/-- Pullback by a local inverse is the fiber summand in the forward-derivative formula. -/
def quadraticPull_inverse_branch_type : Prop :=
  ∀ (f b q : ℂ → ℂ) (y : ℂ),
    DifferentiableAt ℂ f (b y) → DifferentiableAt ℂ b y →
    f ∘ b =ᶠ[𝓝 y] id →
    quadraticPull b q y = q (b y) / deriv f (b y) ^ 2

/-- The ramified order formula in plane coordinates. -/
def quadraticPull_order_type : Prop :=
  ∀ (g q : ℂ → ℂ) (z : ℂ), AnalyticAt ℂ g z → ¬ Filter.EventuallyConst g (𝓝 z) →
    MeromorphicAt q (g z) → quadraticOrderAt q (g z) ≠ ⊤ →
    quadraticOrderAt (quadraticPull g q) z =
      ((planeLocalDegree g z : ℕ) : WithTop ℤ) * quadraticOrderAt q (g z) +
      2 * (((planeLocalDegree g z : ℤ) - 1 : ℤ) : WithTop ℤ)

def sphereQuadraticPull_order_type : Prop :=
  ∀ {U V : Set S} (f : S → S) (q : SphereQuadraticDifferential V)
    (x : U) (h : MapsTo f U V),
    SphereHolomorphicOn U f → ComponentwiseNonconstant U f →
    sphereQuadraticMeromorphic q → sphereQuadraticOrderAt q ⟨f x, h x.property⟩ ≠ ⊤ →
    sphereQuadraticOrderAt (sphereQuadraticPull (U := U) f q) x =
      ((localDegree f x : ℕ) : WithTop ℤ) *
        sphereQuadraticOrderAt q ⟨f x, h x.property⟩ +
      2 * (((localDegree f x : ℤ) - 1 : ℤ) : WithTop ℤ)

/-- A holomorphic global quadratic differential on the sphere vanishes. -/
def sphereQuadraticHolomorphic_zero_type : Prop :=
  ∀ q : SphereQuadraticDifferential (univ : Set S),
    sphereQuadraticHolomorphic q → ∀ p, q.coefficient p = 0

/-- A rational pullback counts the degree in total quadratic area. -/
def sphereQuadraticPull_mass_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (q : SphereQuadraticDifferential (univ : Set S)),
    AEMeasurable (sphereDifferentialIn .finite q) planeArea →
    sphereQuadraticMeasure q univ < ⊤ →
    sphereQuadraticMeasure (sphereQuadraticPull (U := univ) f.val q) univ =
      (d : ℝ≥0∞) * sphereQuadraticMeasure q univ

/-- The quadratic pushforward is dominated by the ordinary transport of |q|. -/
def sphereQuadraticPush_measure_le_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (q : SphereQuadraticDifferential (univ : Set S))
    (finiteFiber : ∀ y : (univ : Set S), {x : (univ : Set S) | f.val x.val = y.val}.Finite),
    AEMeasurable (sphereDifferentialIn .finite q) planeArea →
    sphereQuadraticMeasure q univ < ⊤ →
    sphereQuadraticMeasure (sphereQuadraticPush f.val q finiteFiber) ≤
      Measure.map f.val (sphereQuadraticMeasure q)

end YeChenII.ClQuadCalcSpec
