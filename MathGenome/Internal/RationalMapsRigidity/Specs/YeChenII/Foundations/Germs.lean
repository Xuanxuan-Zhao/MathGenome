import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch05.LocalMappingNormalForm
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch05.IdentityTheorem
import Mathlib.Topology.DiscreteSubset

noncomputable section

namespace YeChenII.GermSpec

open Set Filter
open scoped Topology
open D12Complex
open DiskSpec (S sphericalDensity)

inductive Model where
  | plane
  | sphere

abbrev Model.Point : Model → Type
  | .plane => ℂ
  | .sphere => S

instance (M : Model) : TopologicalSpace M.Point := by
  cases M <;> exact inferInstanceAs (TopologicalSpace _)

instance (M : Model) : T2Space M.Point := by
  cases M <;> exact inferInstanceAs (T2Space _)

abbrev Model.Chart : Model → Type
  | .plane => Unit
  | .sphere => SphereCoordinate

def chart {M : Model} (c : M.Chart) : PartialEquiv M.Point ℂ :=
  match M with
  | .plane => PartialEquiv.refl ℂ
  | .sphere => sphereCoordinate c

def chosenChart : (M : Model) → M.Point → M.Chart
  | .plane, _ => ()
  | .sphere, x => DegreeDefsSpec.degreeCoordinate x

def Holomorphic : {M N : Model} → Set M.Point → (M.Point → N.Point) → Prop
  | .plane, .plane => DiskSpec.HolomorphicOn
  | .plane, .sphere => DiskSpec.PlaneSphereHolomorphicOn
  | .sphere, .plane => DiskSpec.SpherePlaneHolomorphicOn
  | .sphere, .sphere => DiskSpec.SphereHolomorphicOn

def coordinateMap {M N : Model} (c : M.Chart) (d : N.Chart) (f : M.Point → N.Point) :
    ℂ → ℂ := fun z => chart d (f ((chart c).symm z))

def degree {M N : Model} (f : M.Point → N.Point) (x : M.Point) : ℕ :=
  DegreeDefsSpec.localDegreeIn (chart (chosenChart M x)) (chart (chosenChart N (f x))) f x

def criticalPoints {M N : Model} (U : Set M.Point) (f : M.Point → N.Point) : Set M.Point :=
  {x ∈ U | 1 < degree f x}

def ComponentwiseNonconstant {X Y : Type} [TopologicalSpace X] (U : Set X) (f : X → Y) :
    Prop := ∀ x ∈ U, ¬ EqOn f (fun _ => f x) (connectedComponentIn U x)

def density : Model → ℂ → ℝ
  | .plane, _ => 1
  | .sphere, z => sphericalDensity z
/-- Plane coordinates use Euclidean length, sphere coordinates use spherical length. -/
def derivativeNorm : {M N : Model} → (M.Point → N.Point) → M.Point → ℝ
  | .plane, .plane, f, x => ‖deriv f x‖
  | .plane, .sphere, f, x => DiskSpec.planeSphericalDeriv f x
  | .sphere, .plane, f, x =>
      let c := chosenChart .sphere x
      ‖deriv (coordinateMap (M := .sphere) (N := .plane) c () f) (chart c x)‖ / sphericalDensity (chart c x)
  | .sphere, .sphere, f, x => DiskSpec.sphereSphericalDeriv f x

def chart_valid_type : Prop :=
  ∀ (M : Model) (x : M.Point), x ∈ (chart (chosenChart M x)).source

def holomorphic_iff_type : Prop :=
  ∀ {M N : Model} (U : Set M.Point) (f : M.Point → N.Point),
    Holomorphic U f ↔ IsOpen U ∧ ∀ x ∈ U, ContinuousAt f x ∧
      ∀ (c : M.Chart) (d : N.Chart), x ∈ (chart c).source → f x ∈ (chart d).source →
        HolomorphicGermAt (coordinateMap c d f) (chart c x)

def holomorphic_comp_type : Prop :=
  ∀ {M N P : Model} {U : Set M.Point} {V : Set N.Point}
    {f : M.Point → N.Point} {g : N.Point → P.Point},
    Holomorphic U f → Holomorphic V g → MapsTo f U V → Holomorphic U (g ∘ f)

def holomorphic_const_type : Prop :=
  ∀ {M N : Model} (U : Set M.Point) (y : N.Point),
    IsOpen U → Holomorphic U (fun _ => y)

def identity_type : Prop :=
  ∀ {M N : Model} {U A : Set M.Point} {f g : M.Point → N.Point} {x : M.Point},
    Holomorphic U f → Holomorphic U g → IsPreconnected U →
    A ⊆ U → x ∈ U → AccPt x (𝓟 A) → EqOn f g A → EqOn f g U

def removable_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point} {x : M.Point},
    IsOpen U → x ∈ U → Holomorphic (U \ {x}) f → ContinuousAt f x → Holomorphic U f

def bounded_removable_type : Prop :=
  ∀ (f : ℂ → ℂ) (x : ℂ), IsolatedSingularityAt f x →
    (∃ C : ℝ, ∀ᶠ z in 𝓝[≠] x, ‖f z‖ ≤ C) → RemovableSingularityAt f x

def plane_scalar_bridge_type : Prop :=
  ∀ (U : Set ℂ) (f : ℂ → S), DiskSpec.IsDomain U →
    (DiskSpec.PlaneSphereHolomorphicOn U f ↔
      ScalarMeromorphicOn U f ∨ EqOn f (fun _ => DiskSpec.sphereInfty) U)

def sphere_scalar_bridge_type : Prop :=
  ∀ (U : Set S) (f : S → S), IsOpen U → IsConnected U →
    (DiskSpec.SphereHolomorphicOn U f ↔
      ScalarMeromorphicOnSphere U f ∨ EqOn f (fun _ => DiskSpec.sphereInfty) U)

def degree_in_charts_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point} {x : M.Point}
    (c : M.Chart) (d : N.Chart), Holomorphic U f → x ∈ U →
    x ∈ (chart c).source → f x ∈ (chart d).source →
    DegreeDefsSpec.localDegreeIn (chart c) (chart d) f x = degree f x

/-- Both transitions to the standard chart at the point are holomorphic germs. -/
def ConformalChartAt {M : Model} (e : OpenPartialHomeomorph M.Point ℂ) (x : M.Point) : Prop :=
  let c := chart (chosenChart M x)
  x ∈ e.source ∧ HolomorphicGermAt (fun z => c (e.symm z)) (e x) ∧
    HolomorphicGermAt (fun z => e (c.symm z)) (c x)

def conformal_chart_change_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point} {x : M.Point}
    (e : OpenPartialHomeomorph M.Point ℂ) (k : OpenPartialHomeomorph N.Point ℂ),
    Holomorphic U f → x ∈ U → ConformalChartAt (M := M) e x →
    ConformalChartAt (M := N) k (f x) →
    HolomorphicGermAt (fun z => k (f (e.symm z))) (e x) ∧
      DegreeDefsSpec.localDegreeIn e.toPartialEquiv k.toPartialEquiv f x = degree f x

def power_normal_form_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point} {x : M.Point}
    (c : M.Chart) (d : N.Chart), Holomorphic U f → ComponentwiseNonconstant U f →
    x ∈ U → x ∈ (chart c).source → f x ∈ (chart d).source →
    ∃ (r : ℝ) (W : Set ℂ) (φ ψ : ℂ → ℂ),
      0 < r ∧ 0 < degree f x ∧ chart c x ∈ W ∧
      W ⊆ (chart c).target ∩ (chart c).symm ⁻¹' (U ∩ f ⁻¹' (chart d).source) ∧
      BiholomorphicPair W (Metric.ball 0 r) φ ψ ∧ φ (chart c x) = 0 ∧
      (∀ z ∈ W, coordinateMap c d f z - chart d (f x) = (φ z) ^ degree f x) ∧
      coordinateMap c d f '' W = Metric.ball (chart d (f x)) (r ^ degree f x) ∧
      (∀ w ∈ Metric.ball (chart d (f x)) (r ^ degree f x), w ≠ chart d (f x) →
        {z ∈ W | coordinateMap c d f z = w}.Finite ∧
        {z ∈ W | coordinateMap c d f z = w}.ncard = degree f x) ∧
      (∀ z ∈ W, coordinateMap c d f z = chart d (f x) ↔ z = chart c x)

def derivative_order_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point} {x : M.Point}
    (c : M.Chart) (d : N.Chart), Holomorphic U f → ComponentwiseNonconstant U f →
    x ∈ U → x ∈ (chart c).source → f x ∈ (chart d).source →
    analyticOrderAt (deriv (coordinateMap c d f)) (chart c x) =
      ((degree f x - 1 : ℕ) : ℕ∞) ∧
    (x ∈ criticalPoints U f ↔ deriv (coordinateMap c d f) (chart c x) = 0)

def degree_comp_type : Prop :=
  ∀ {M N P : Model} {U : Set M.Point} {V : Set N.Point}
    {f : M.Point → N.Point} {g : N.Point → P.Point} {x : M.Point},
    Holomorphic U f → Holomorphic V g → MapsTo f U V →
    ComponentwiseNonconstant U f → ComponentwiseNonconstant V g → x ∈ U →
    degree (g ∘ f) x = degree f x * degree g (f x)

def open_image_type : Prop :=
  ∀ {M N : Model} {U W : Set M.Point} {f : M.Point → N.Point},
    Holomorphic U f → ComponentwiseNonconstant U f → IsOpen W → W ⊆ U → IsOpen (f '' W)

def discrete_fibers_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point} (y : N.Point),
    Holomorphic U f → ComponentwiseNonconstant U f →
    IsDiscrete {x ∈ U | f x = y} ∧ {x ∈ U | f x = y}.Countable

def discrete_critical_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point},
    Holomorphic U f → ComponentwiseNonconstant U f →
    IsDiscrete (criticalPoints U f) ∧ (criticalPoints U f).Countable

def local_inverse_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point} {x : M.Point},
    Holomorphic U f → x ∈ U → degree f x = 1 →
    ∃ (W : Set M.Point) (V : Set N.Point) (g : N.Point → M.Point),
      x ∈ W ∧ f x ∈ V ∧ W ⊆ U ∧ Holomorphic W f ∧ Holomorphic V g ∧
      MapsTo f W V ∧ MapsTo g V W ∧ LeftInvOn g f W ∧ RightInvOn g f V

def derivative_norm_in_charts_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point} {x : M.Point}
    (c : M.Chart) (d : N.Chart), Holomorphic U f → x ∈ U →
    x ∈ (chart c).source → f x ∈ (chart d).source →
    derivativeNorm f x = ‖deriv (coordinateMap c d f) (chart c x)‖ *
      density N (chart d (f x)) / density M (chart c x)

/-- Distance in the source or target units used for the derivative norm. -/
def distance : (M : Model) → M.Point → M.Point → ℝ
  | .plane => dist
  | .sphere => DiskSpec.sphericalDist

def derivative_norm_distance_limit_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point} {x : M.Point},
    Holomorphic U f → x ∈ U →
    Tendsto (fun y => distance N (f y) (f x) / distance M y x)
      (𝓝[≠] x) (𝓝 (derivativeNorm f x))

def derivative_norm_comp_type : Prop :=
  ∀ {M N P : Model} {U : Set M.Point} {V : Set N.Point}
    {f : M.Point → N.Point} {g : N.Point → P.Point} {x : M.Point},
    Holomorphic U f → Holomorphic V g → MapsTo f U V → x ∈ U →
    derivativeNorm (g ∘ f) x = derivativeNorm g (f x) * derivativeNorm f x

end YeChenII.GermSpec
