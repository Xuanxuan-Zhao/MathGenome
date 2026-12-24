import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Germs
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace YeChenII.ChangeSpec

open GermSpec

def volume_coordinates_type : Prop :=
  MeasurePreserving Complex.orthonormalBasisOneI.repr DiskSpec.planeArea
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))

def abs_det_complex_type : Prop :=
  ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableAt ℂ f z →
    |(fderiv ℝ f z).det| = ‖deriv f z‖ ^ 2

def plane_change_type : Prop :=
  ∀ (f : ℂ → ℂ) (s : Set ℂ) (D : ℂ → ℂ →L[ℝ] ℂ),
    MeasurableSet s → InjOn f s → (∀ x ∈ s, HasFDerivWithinAt f (D x) s x) →
    MeasurableSet (f '' s) ∧
    (∀ g : ℂ → ℝ≥0∞,
      (∫⁻ y in f '' s, g y ∂DiskSpec.planeArea) =
        ∫⁻ x in s, ENNReal.ofReal |(D x).det| * g (f x) ∂DiskSpec.planeArea) ∧
    (∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℂ → F),
      (∫ y in f '' s, g y ∂DiskSpec.planeArea) =
        ∫ x in s, |(D x).det| • g (f x) ∂DiskSpec.planeArea)


-- The Borel structures below are the ones of the actual plane and sphere.
instance pointMeasurableSpace (M : Model) : MeasurableSpace M.Point := by
  cases M
  · exact inferInstanceAs (MeasurableSpace ℂ)
  · exact inferInstanceAs (MeasurableSpace DiskSpec.S)

def area (M : Model) : Measure M.Point :=
  match M with
  | .plane => DiskSpec.planeArea
  | .sphere => DiskSpec.sphericalArea

def area_type := (M : Model) → Measure M.Point

def chart_area_type : Prop :=
  ∀ {M : Model} (c : M.Chart) (s : Set ℂ),
    MeasurableSet s → s ⊆ (chart c).target →
    MeasurableSet ((chart c).symm '' s) ∧
    ∀ g : M.Point → ℝ≥0∞, Measurable g →
      (∫⁻ x in (chart c).symm '' s, g x ∂area M) =
        ∫⁻ z in s, ENNReal.ofReal (density M z ^ 2) * g ((chart c).symm z)
          ∂DiskSpec.planeArea

/-- Absolute real Jacobian in the source and target area units. -/
def chartJacobian {M N : Model} (c : M.Chart) (d : N.Chart)
    (f : M.Point → N.Point) (x : M.Point) : ℝ :=
  |(fderiv ℝ (coordinateMap c d f) (chart c x)).det| *
    (density N (chart d (f x)) / density M (chart c x)) ^ 2

def chartJacobian_type := {M N : Model} → M.Chart → N.Chart →
  (M.Point → N.Point) → M.Point → ℝ

def chartJacobian_eq_type : Prop :=
  ∀ {M N : Model} {f : M.Point → N.Point} {x : M.Point}
    (c c' : M.Chart) (d d' : N.Chart),
    x ∈ (chart c).source → x ∈ (chart c').source →
    f x ∈ (chart d).source → f x ∈ (chart d').source →
    ContinuousAt f x → DifferentiableAt ℝ (coordinateMap c d f) (chart c x) →
    DifferentiableAt ℝ (coordinateMap c' d' f) (chart c' x) ∧
      chartJacobian c' d' f x = chartJacobian c d f x

def jacobian {M N : Model} (f : M.Point → N.Point) (x : M.Point) : ℝ :=
  chartJacobian (chosenChart M x) (chosenChart N (f x)) f x

def jacobian_type := {M N : Model} → (M.Point → N.Point) → M.Point → ℝ

def holomorphic_jacobian_type : Prop :=
  ∀ {M N : Model} {U : Set M.Point} {f : M.Point → N.Point}
    {x : M.Point} (c : M.Chart) (d : N.Chart),
    Holomorphic U f → x ∈ U → x ∈ (chart c).source → f x ∈ (chart d).source →
    chartJacobian c d f x = derivativeNorm f x ^ 2

/-- Fiber cardinality, taking value infinity for an infinite fiber. -/
def fiberMultiplicity {X Y : Type} (s : Set X) (f : X → Y) (y : Y) : ℝ≥0∞ :=
  (s ∩ f ⁻¹' {y}).encard

def fiberMultiplicity_type := {X Y : Type} → Set X → (X → Y) → Y → ℝ≥0∞

/-- Count every sheet on the source set, with the given area factor. -/
def AreaFormula {M N : Model} (s : Set M.Point) (f : M.Point → N.Point)
    (J : M.Point → ℝ) : Prop :=
  Measurable (fiberMultiplicity s f) ∧
  ∀ g : N.Point → ℝ≥0∞, Measurable g →
    (∫⁻ x in s, ENNReal.ofReal (J x) * g (f x) ∂area M) =
      ∫⁻ y, fiberMultiplicity s f y * g y ∂area N

def AreaFormula_type :=
  {M N : Model} → Set M.Point → (M.Point → N.Point) → (M.Point → ℝ) → Prop

def chart_change_type : Prop :=
  ∀ {M N : Model} (c : M.Chart) (d : N.Chart)
    (s : Set M.Point) (f : M.Point → N.Point),
    MeasurableSet s → s ⊆ (chart c).source → MapsTo f s (chart d).source →
    InjOn f s → (∀ x ∈ s, DifferentiableAt ℝ (coordinateMap c d f) (chart c x)) →
    AreaFormula s f (chartJacobian c d f) ∧
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : N.Point → F),
      (∫ y in f '' s, g y ∂area N) =
        ∫ x in s, chartJacobian c d f x • g (f x) ∂area M

/-- Local injectivity and differentiability on actual coordinate neighborhoods.
The Jacobian is given by the chart expression on each such neighborhood. -/
def local_change_type : Prop :=
  ∀ {M N : Model} (U s : Set M.Point) (f : M.Point → N.Point) (J : M.Point → ℝ),
    IsOpen U → MeasurableSet s → s ⊆ U →
    (∀ x ∈ U, ∃ (V : Set M.Point) (c : M.Chart) (d : N.Chart),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∩ (chart c).source ∧
      MapsTo f V (chart d).source ∧ InjOn f V ∧
      ∀ z ∈ V, DifferentiableAt ℝ (coordinateMap c d f) (chart c z) ∧
        J z = chartJacobian c d f z) →
    AreaFormula s f J

/-- A local diffeomorphism supplies continuity, local injectivity and coordinate
differentiability. These are the properties needed for the area identity. -/
def smooth_area_type : Prop :=
  ∀ {M N : Model} (U s : Set M.Point) (f : M.Point → N.Point),
    IsOpen U → MeasurableSet s → s ⊆ U → ContinuousOn f U →
    (∀ x ∈ U, ∃ (V : Set M.Point) (c : M.Chart) (d : N.Chart),
      IsOpen V ∧ x ∈ V ∧ V ⊆ U ∩ (chart c).source ∧
      MapsTo f V (chart d).source ∧ InjOn f V ∧
      ∀ z ∈ V, DifferentiableAt ℝ (coordinateMap c d f) (chart c z)) →
    AreaFormula s f (jacobian f)

def smooth_integral_type : Prop :=
  ∀ {M N : Model} (U s : Set M.Point) (f : M.Point → N.Point),
    IsOpen U → MeasurableSet s → s ⊆ U → ContinuousOn f U → InjOn f s →
    (∀ x ∈ U, DifferentiableAt ℝ
      (coordinateMap (chosenChart M x) (chosenChart N (f x)) f)
      (chart (chosenChart M x) x)) →
    MeasurableSet (f '' s) ∧
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : N.Point → F),
      (∫ y in f '' s, g y ∂area N) =
        ∫ x in s, jacobian f x • g (f x) ∂area M

def holomorphic_area_type : Prop :=
  ∀ {M N : Model} {U s : Set M.Point} {f : M.Point → N.Point},
    Holomorphic U f → ComponentwiseNonconstant U f → MeasurableSet s → s ⊆ U →
    AreaFormula s f (fun x => derivativeNorm f x ^ 2)

def multiplicity_bound_type : Prop :=
  ∀ {M N : Model} {s : Set M.Point} {f : M.Point → N.Point} {J : M.Point → ℝ},
    AreaFormula s f J → ∀ (n : ℕ), (∀ y, (s ∩ f ⁻¹' {y}).encard ≤ n) →
    ∀ g : N.Point → ℝ≥0∞, Measurable g →
      (∫⁻ x in s, ENNReal.ofReal (J x) * g (f x) ∂area M) ≤
        n * ∫⁻ y in f '' s, g y ∂area N

/-- Extend the area formula from Borel subsets to the completed source measure. -/
def area_completion_type : Prop :=
  ∀ {M N : Model} {U s : Set M.Point} {f : M.Point → N.Point} {J : M.Point → ℝ},
    MeasurableSet U → s ⊆ U → NullMeasurableSet s (area M) →
    (∀ t ⊆ U, MeasurableSet t → AreaFormula t f J) →
    NullMeasurableSet (f '' s) (area N) ∧ AEMeasurable (fiberMultiplicity s f) (area N) ∧
    ∀ g : N.Point → ℝ≥0∞, Measurable g →
      (∫⁻ x in s, ENNReal.ofReal (J x) * g (f x) ∂area M) =
        ∫⁻ y, fiberMultiplicity s f y * g y ∂area N

end YeChenII.ChangeSpec
