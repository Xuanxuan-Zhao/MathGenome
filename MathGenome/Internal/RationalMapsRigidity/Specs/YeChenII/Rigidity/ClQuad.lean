import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coefficient
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Data.Set.Finite.Basic

open MeasureTheory
open D12Complex (SphereCoordinate sphereCoordinate)
open scoped BigOperators ENNReal Topology

noncomputable section

namespace YeChenII.ClQuadSpec

open DiskSpec CoefficientSpec

abbrev quadraticPull_type := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ

/-- Pull back the coefficient of a quadratic differential by a holomorphic coordinate map. -/
def quadraticPull : quadraticPull_type :=
  fun g q z => q (g z) * deriv g z ^ 2

abbrev quadraticTransitionOn_type := Set ℂ → (ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop

/-- The coefficient law on the overlap in the source coordinate of a chart transition. -/
def quadraticTransitionOn : quadraticTransitionOn_type :=
  fun U g qz qw => Set.EqOn qz (quadraticPull g qw) U

abbrev quadraticOrderAt_type := (ℂ → ℂ) → ℂ → WithTop ℤ

/-- The order of a meromorphic coefficient germ, with top for the zero germ. -/
def quadraticOrderAt : quadraticOrderAt_type := meromorphicOrderAt

abbrev quadraticMeasure_type := Set ℂ → (ℂ → ℂ) → Measure ℂ

/-- In the given coordinate the measure is Euclidean area with density |q|. -/
def quadraticMeasure : quadraticMeasure_type :=
  fun U q => (planeArea.restrict U).withDensity fun z => (‖q z‖₊ : ℝ≥0∞)

abbrev quadraticContract_type := (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ

/-- The coefficient of the one-form obtained by contracting with a vector field. -/
def quadraticContract : quadraticContract_type :=
  fun q X z => q z * X z

abbrev quadraticPhase_type := (ℂ → ℂ) → ℂ → ℂ

/-- The phase coefficient in a chart, used off the zeros and poles of q. -/
def quadraticPhase : quadraticPhase_type :=
  fun q z => star (q z) / (‖q z‖ : ℂ)

universe u

abbrev quadraticPush_type := {ι : Type u} → Finset ι → (ι → ℂ → ℂ) →
  (ℂ → ℂ) → ℂ → ℂ

/-- On a target neighborhood with inverse branches indexed by the finite set, sum
the pullbacks by those branches. The branches are taken in the indicated coordinates. -/
def quadraticPush : quadraticPush_type :=
  fun sheets invBranch q z => ∑ i ∈ sheets, quadraticPull (invBranch i) q z

/-- A covariant differential of degree k on a sphere subset. At finite points the
stored coefficient is in the finite chart. At infinity it is in the reciprocal chart.
Analytic and meromorphic regularity are properties of the resulting local coefficients. -/
structure SphereDifferential (k : ℕ) (U : Set S) where
  coefficient : U → ℂ

abbrev SphereDifferential_type := ℕ → Set S → Type
abbrev SphereDifferential_value : SphereDifferential_type := SphereDifferential

abbrev SphereQuadraticDifferential_type := Set S → Type
abbrev SphereQuadraticDifferential : SphereQuadraticDifferential_type := SphereDifferential 2

abbrev SphereOneForm_type := Set S → Type
abbrev SphereOneForm : SphereOneForm_type := SphereDifferential 1

abbrev sphereDifferentialOfCharts_type := {k : ℕ} → {U : Set S} →
  (ℂ → ℂ) → ℂ → SphereDifferential k U

/-- Assemble a differential from the finite coefficient and its reciprocal value at infinity. -/
def sphereDifferentialOfCharts : sphereDifferentialOfCharts_type :=
  fun q qInfty => ⟨fun p => OnePoint.elim p.val qInfty q⟩

abbrev sphereDifferentialRestrict_type := {k : ℕ} → {U V : Set S} →
  SphereDifferential k U → V ⊆ U → SphereDifferential k V

def sphereDifferentialRestrict : sphereDifferentialRestrict_type :=
  fun q h => ⟨fun p => q.coefficient ⟨p.val, h p.property⟩⟩

abbrev sphereDifferentialDomain_type := SphereCoordinate → Set S → Set ℂ

/-- The coordinate image of the part of U in the selected chart. Both charts have
target all of ℂ, so this is the preimage under the inverse chart. -/
def sphereDifferentialDomain : sphereDifferentialDomain_type :=
  fun c U => (sphereCoordinate c).symm ⁻¹' U

abbrev sphereDifferentialIn_type := {k : ℕ} → {U : Set S} →
  SphereCoordinate → SphereDifferential k U → ℂ → ℂ

/-- Coefficient in the selected chart. On the overlap, the reciprocal coefficient
uses the kth power of the derivative of w ↦ 1/w. Outside the coordinate domain the
function is extended by zero. -/
def sphereDifferentialIn : sphereDifferentialIn_type := by
  classical
  exact fun {k} {U} c q z =>
    if h : (sphereCoordinate c).symm z ∈ U then
      q.coefficient ⟨(sphereCoordinate c).symm z, h⟩ *
        (match c with
        | .finite => 1
        | .reciprocal => if z = 0 then 1 else -(z ^ 2)⁻¹) ^ k
    else 0

abbrev sphereQuadraticMeromorphic_type := {U : Set S} → SphereQuadraticDifferential U → Prop

def sphereQuadraticMeromorphic : sphereQuadraticMeromorphic_type :=
  fun {U} q => IsOpen U ∧ ∀ c,
    MeromorphicOn (sphereDifferentialIn c q) (sphereDifferentialDomain c U)

abbrev sphereQuadraticHolomorphic_type := {U : Set S} → SphereQuadraticDifferential U → Prop

def sphereQuadraticHolomorphic : sphereQuadraticHolomorphic_type :=
  fun {U} q => ∀ c, HolomorphicOn (sphereDifferentialDomain c U) (sphereDifferentialIn c q)

abbrev sphereQuadraticGermEq_type := {U : Set S} →
  SphereQuadraticDifferential U → SphereQuadraticDifferential U → Prop

/-- Equality of meromorphic differentials, expressed using punctured germs so that
a pole filler or a removable value in a totalized formula is immaterial. -/
def sphereQuadraticGermEq : sphereQuadraticGermEq_type :=
  fun {U} q r => ∀ c z, z ∈ sphereDifferentialDomain c U →
    sphereDifferentialIn c q =ᶠ[𝓝[≠] z] sphereDifferentialIn c r

/-- In the overlap, the reciprocal coefficient is the pullback of the finite
coefficient under inversion. -/
def sphereQuadratic_reciprocal_type : Prop :=
  ∀ {U : Set S} (q : SphereQuadraticDifferential U) {z : ℂ}, z ≠ 0 →
    sphereDifferentialIn .reciprocal q z =
      quadraticPull (fun w => w⁻¹) (sphereDifferentialIn .finite q) z

abbrev sphereDifferentialChart_type := S → SphereCoordinate

/-- The chart in which the coefficient is stored at the given point. -/
def sphereDifferentialChart : sphereDifferentialChart_type := by
  classical
  exact fun p => if p = sphereInfty then .reciprocal else .finite

abbrev sphereQuadraticOrderAt_type := {U : Set S} → SphereQuadraticDifferential U → U → WithTop ℤ

def sphereQuadraticOrderAt : sphereQuadraticOrderAt_type :=
  fun q p =>
    let c := sphereDifferentialChart p.val
    quadraticOrderAt (sphereDifferentialIn c q) (sphereCoordinate c p.val)

abbrev sphereQuadraticMeasure_type := {U : Set S} → SphereQuadraticDifferential U → Measure S

/-- Construct |q| in the finite chart. The omitted point has measure zero, as it
does for the area density in the reciprocal chart. -/
def sphereQuadraticMeasure : sphereQuadraticMeasure_type :=
  fun {U} q => Measure.map sphereFinite
    (quadraticMeasure (sphereDifferentialDomain .finite U) (sphereDifferentialIn .finite q))

abbrev sphereQuadraticContract_type := {U : Set S} →
  SphereQuadraticDifferential U → SphereVectorField → SphereOneForm U

def sphereQuadraticContract : sphereQuadraticContract_type :=
  fun q X => ⟨fun p =>
    q.coefficient p * OnePoint.elim p.val X.atInfinity X.finite⟩

abbrev sphereQuadraticPhase_type := {U : Set S} → SphereQuadraticDifferential U → S → ℂ

/-- The phase in the finite-coordinate representation of sphere Beltrami coefficients.
Values at poles are immaterial for meromorphic differentials. -/
def sphereQuadraticPhase : sphereQuadraticPhase_type :=
  fun q p => OnePoint.elim p 0 (quadraticPhase (sphereDifferentialIn .finite q))

abbrev planeSphereQuadraticPull_type := {U : Set S} →
  (ℂ → S) → SphereQuadraticDifferential U → ℂ → ℂ

/-- Pullback to a plane coordinate, using an available target chart at the point.
The formula is applied where the map lands in U. -/
def planeSphereQuadraticPull : planeSphereQuadraticPull_type :=
  fun f q z =>
    let c := sphereDifferentialChart (f z)
    quadraticPull (sphereCoordinate c ∘ f) (sphereDifferentialIn c q) z

abbrev sphereQuadraticPull_type := {U V : Set S} →
  (S → S) → SphereQuadraticDifferential V → SphereQuadraticDifferential U

/-- Pullback under a sphere map from U into V, computed in the stored source chart
and in a chart containing the image point. For meromorphic identities use
`sphereQuadraticGermEq` to accommodate cancellation at isolated singularities. -/
def sphereQuadraticPull : sphereQuadraticPull_type :=
  fun f q => ⟨fun p =>
    let c := sphereDifferentialChart p.val
    planeSphereQuadraticPull (f ∘ (sphereCoordinate c).symm) q (sphereCoordinate c p.val)⟩

abbrev sphereQuadraticPush_type := {U V : Set S} → (f : S → S) →
  SphereQuadraticDifferential U →
  (∀ y : V, {x : U | f x.val = y.val}.Finite) →
  SphereQuadraticDifferential V

/-- Pushforward at regular values in V, summing over the entire fiber in U.
On a regular sheet the inverse derivative is the reciprocal of the displayed
forward derivative in the two selected coordinates. -/
def sphereQuadraticPush : sphereQuadraticPush_type :=
  fun f q finiteFiber => ⟨fun y =>
    let d := sphereDifferentialChart y.val
    ∑ x ∈ (finiteFiber y).toFinset,
      let c := sphereDifferentialChart x.val
      q.coefficient x /
        deriv (sphereCoordinate d ∘ f ∘ (sphereCoordinate c).symm) (sphereCoordinate c x.val) ^ 2⟩

end YeChenII.ClQuadSpec
