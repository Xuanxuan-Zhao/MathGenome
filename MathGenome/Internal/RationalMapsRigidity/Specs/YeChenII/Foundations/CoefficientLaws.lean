import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coefficient
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Null
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section

open Set Filter MeasureTheory Function
open scoped Topology

namespace YeChenII.CoefficientLawsSpec

open DiskSpec CoefficientSpec GermSpec ChangeSpec

/-- The plane coordinate or the finite sphere coordinate. -/
def coefficientChart : (M : Model) → M.Chart
  | .plane => ()
  | .sphere => .finite

def coefficientChart_type := (M : Model) → M.Chart

/-- Finite-coordinate derivative, set to zero at an omitted pole. -/
def coefficientDeriv {M N : Model} (f : M.Point → N.Point) (x : M.Point) : ℂ := by
  classical
  exact if x ∈ (chart (coefficientChart M)).source ∧
      f x ∈ (chart (coefficientChart N)).source then
    deriv (coordinateMap (coefficientChart M) (coefficientChart N) f)
      (chart (coefficientChart M) x)
    else 0

def coefficientDeriv_type := ∀ {M N : Model}, (M.Point → N.Point) → M.Point → ℂ

def coefficientPull {M N : Model} (f : M.Point → N.Point) (v : N.Point → ℂ) :
    M.Point → ℂ :=
  fun x => beltramiPullValue (coefficientDeriv f x) (v (f x))

def coefficientPull_type := ∀ {M N : Model}, (M.Point → N.Point) → (N.Point → ℂ) → M.Point → ℂ

def coefficientPull_coordinates_type : Prop :=
  (∀ f v, coefficientPull (M := .plane) (N := .plane) f v = planeBeltramiPull f v) ∧
  (∀ f v, coefficientPull (M := .plane) (N := .sphere) f v = planeSphereBeltramiPull f v) ∧
  (∀ f v, coefficientPull (M := .sphere) (N := .sphere) f v = sphereBeltramiPull f v)

/-- Pullback commutes with a change of both source and target coordinates. -/
def pull_coordinate_change_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point} {x : M.Point}
    (c c' : M.Chart) (d d' : N.Chart) (v : ℂ),
    Holomorphic U f → x ∈ U →
    x ∈ (chart c).source → x ∈ (chart c').source →
    f x ∈ (chart d).source → f x ∈ (chart d').source →
    let a := deriv (coordinateMap c c' id) (chart c x)
    let b := deriv (coordinateMap d d' id) (chart d (f x))
    let D := deriv (coordinateMap c d f) (chart c x)
    let D' := deriv (coordinateMap c' d' f) (chart c' x)
    a ≠ 0 ∧ b ≠ 0 ∧
    beltramiPullValue D' (beltramiChange b v) = beltramiChange a (beltramiPullValue D v) ∧
    vectorPullValue D' (b * v) = a * vectorPullValue D v

def coefficientPull_measurable_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point},
    Holomorphic U f → AEMeasurable f ((area M).restrict U) ∧
      AEMeasurable (fun x => beltramiPullValue (coefficientDeriv f x) 1)
        ((area M).restrict U)

def coefficientPull_ae_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V : Set N.Point} {f : M.Point → N.Point}
    {v w : N.Point → ℂ},
    Holomorphic U f → ComponentwiseNonconstant U f → IsOpen V → MapsTo f U V →
    v =ᵐ[(area N).restrict V] w →
    coefficientPull f v =ᵐ[(area M).restrict U] coefficientPull f w

/-- The class pullback agrees with the pullback of any representative on the target. -/
def coefficientClassPull_ae_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V : Set N.Point} {f : M.Point → N.Point}
    (hf : AEMeasurable f ((area M).restrict U))
    (ha : AEMeasurable (fun x => beltramiPullValue (coefficientDeriv f x) 1)
      ((area M).restrict U))
    (ν : AEEqFun N.Point ℂ ((area N).restrict V)) (v : N.Point → ℂ),
    Holomorphic U f → ComponentwiseNonconstant U f → IsOpen V → MapsTo f U V →
    (ν : N.Point → ℂ) =ᵐ[(area N).restrict V] v →
    (weightedCoefficientPull f (fun x => beltramiPullValue (coefficientDeriv f x) 1) hf ha ν :
      M.Point → ℂ) =ᵐ[(area M).restrict U] coefficientPull f v

def coefficientPull_norm_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V : Set N.Point} {f : M.Point → N.Point}
    (v : N.Point → ℂ),
    Holomorphic U f → ComponentwiseNonconstant U f → IsOpen V → MapsTo f U V →
    (∀ᵐ x ∂(area M).restrict U, ‖coefficientPull f v x‖ = ‖v (f x)‖) ∧
    (∀ C : ℝ, (∀ᵐ y ∂(area N).restrict V, ‖v y‖ ≤ C) →
      ∀ᵐ x ∂(area M).restrict U, ‖coefficientPull f v x‖ ≤ C)

/-- Dividing by the modulus, with zero retained, commutes with pullback. -/
def coefficientPull_normalize_type : Prop :=
  ∀ {M N : Model} (f : M.Point → N.Point) (v : N.Point → ℂ) (x : M.Point),
    coefficientPull f (fun y => v y / (‖v y‖ : ℂ)) x =
      coefficientPull f v x / (‖coefficientPull f v x‖ : ℂ)

def coefficientPull_linear_type : Prop :=
  ∀ {M N : Model} (f : M.Point → N.Point) (u v : N.Point → ℂ) (a b : ℂ) (x : M.Point),
    coefficientPull f (fun y => a * u y + b * v y) x =
      a * coefficientPull f u x + b * coefficientPull f v x

def coefficientPull_comp_type : Prop :=
  ∀ {M N P : Model} {U : Set M.Point} {V : Set N.Point}
    {f : M.Point → N.Point} {g : N.Point → P.Point} (v : P.Point → ℂ),
    Holomorphic U f → ComponentwiseNonconstant U f → Holomorphic V g → MapsTo f U V →
    coefficientPull (g ∘ f) v =ᵐ[(area M).restrict U] coefficientPull f (coefficientPull g v)

def vectorPull_comp_type : Prop :=
  ∀ (f g X : ℂ → ℂ) (x : ℂ),
    DifferentiableAt ℂ f x → DifferentiableAt ℂ g (f x) →
    planeVectorPull (g ∘ f) X x = planeVectorPull f (planeVectorPull g X) x

/-- The coordinate chain law for vector fields, including in reciprocal charts. -/
def vectorPull_in_charts_comp_type : Prop :=
  ∀ {M N P : Model} {U : Set M.Point} {V : Set N.Point}
    {f : M.Point → N.Point} {g : N.Point → P.Point} {x : M.Point}
    (c : M.Chart) (d : N.Chart) (e : P.Chart) (v : ℂ),
    Holomorphic U f → Holomorphic V g → x ∈ U → f x ∈ V →
    x ∈ (chart c).source → f x ∈ (chart d).source → g (f x) ∈ (chart e).source →
    vectorPullValue (deriv (coordinateMap c e (g ∘ f)) (chart c x)) v =
      vectorPullValue (deriv (coordinateMap c d f) (chart c x))
        (vectorPullValue (deriv (coordinateMap d e g) (chart d (f x))) v)

def coefficientPull_iterate_type : Prop :=
  ∀ {M : Model} {U : Set M.Point} {f : M.Point → M.Point} {v : M.Point → ℂ},
    Holomorphic U f → ComponentwiseNonconstant U f → MapsTo f U U →
    coefficientPull f v =ᵐ[(area M).restrict U] v →
    ∀ n : ℕ, coefficientPull (f^[n]) v =ᵐ[(area M).restrict U] v

def coefficientPull_inverse_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {V : Set N.Point}
    {f : M.Point → N.Point} {g : N.Point → M.Point} (v : N.Point → ℂ),
    Holomorphic U f → Holomorphic V g →
    MapsTo g V U → RightInvOn g f V →
    coefficientPull g (coefficientPull f v) =ᵐ[(area N).restrict V] v

/-- The coefficient of the antiholomorphic derivative of a vector field. -/
def vectorDbar (X : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ X z 1 + Complex.I * fderiv ℝ X z Complex.I) / 2

def vectorDbar_type := (ℂ → ℂ) → ℂ → ℂ

/-- If Y is the vector field in the g-coordinate, its antiholomorphic derivative
transforms by the Beltrami coordinate law. -/
def vectorDbar_coordinate_change_type : Prop :=
  ∀ (g X Y : ℂ → ℂ) (z : ℂ),
    AnalyticAt ℂ g z → deriv g z ≠ 0 →
    DifferentiableAt ℝ X z → DifferentiableAt ℝ Y (g z) →
    (fun w => Y (g w)) =ᶠ[𝓝 z] (fun w => deriv g w * X w) →
    vectorDbar Y (g z) = beltramiChange (deriv g z) (vectorDbar X z)

/-- Coefficients encode angles modulo π by doubling the angle on the circle. -/
def lineAngle_type : Prop :=
  (∀ θ φ : ℝ, Circle.exp (2 * θ) = Circle.exp (2 * φ) ↔
    ∃ k : ℤ, θ = φ + k * Real.pi) ∧
  Surjective (fun θ : ℝ => Circle.exp (2 * θ)) ∧
  (∀ (a : ℂ) (θ : ℝ), a ≠ 0 →
    beltramiChange a (Circle.exp (2 * θ) : ℂ) =
      (Circle.exp (2 * (θ + a.arg)) : ℂ))

/-- The horizontal line pushes forward to the radial phase on the punctured target. -/
def squareLine_type : Prop :=
  (∀ z : ℂ, z ≠ 0 →
    beltramiChange (deriv (fun u : ℂ => u ^ 2) z) 1 =
      z ^ 2 / (‖z ^ 2‖ : ℂ) ∧
    planeBeltramiPull (fun u : ℂ => u ^ 2) (fun w => w / (‖w‖ : ℂ)) z = 1) ∧
  (∀ w : ℂ, w ≠ 0 → ∃ z : ℂ, z ≠ 0 ∧ z ^ 2 = w)

def realAffine_of_constantField_type : Prop :=
  ∀ {U : Set ℂ} {f : ℂ → ℂ} {v : ℂ},
    IsConnected U → Holomorphic (M := .plane) (N := .plane) U f → ComponentwiseNonconstant U f → v ≠ 0 →
    planeBeltramiPull f (fun _ => v) =ᵐ[planeArea.restrict U] (fun _ => v) →
    ∃ (a : ℝ) (b : ℂ), a ≠ 0 ∧ EqOn f (fun z => (a : ℂ) * z + b) U

end YeChenII.CoefficientLawsSpec
