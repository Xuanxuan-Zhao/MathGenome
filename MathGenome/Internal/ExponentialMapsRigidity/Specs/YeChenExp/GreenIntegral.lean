import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.JordanSides
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ChartRegionStokes
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral

noncomputable section

open Set MeasureTheory
open scoped ContDiff BigOperators

namespace Specs.YeChenExp.GreenIntegral

open P202Specs.PlanarRegionTopology (PlanarRegion IsInducedBoundaryOrientation)
open P202Specs.ChartRegionStokes (OneForm exteriorCoefficient boundaryIntegral bulkIntegral
  boundaryIntegrand)

/-- The coordinate form of Green's theorem for a form of class C¹. -/
def planarGreen_type : Prop :=
  ∀ (R : PlanarRegion) (U : Set P202Specs.PlanarRegionTopology.Plane) (eta : OneForm),
    IsOpen U → R.carrier ⊆ U → ContDiffOn ℝ 1 eta U →
    ∀ s : Fin R.boundaryCount → ℝ, IsInducedBoundaryOrientation R s →
      IntegrableOn (exteriorCoefficient eta) R.carrier ∧
      (∀ i, IntervalIntegrable (boundaryIntegrand eta (R.curve i)) volume 0 1) ∧
      bulkIntegral R eta = boundaryIntegral R eta s

abbrev ComplexForm := ℂ → ℂ →L[ℝ] ℝ

def curl (eta : ComplexForm) (z : ℂ) : ℝ :=
  fderiv ℝ eta z 1 Complex.I - fderiv ℝ eta z Complex.I 1

def fluxForm (V : ℂ → ℂ) : ComplexForm := fun z =>
  (V z).re • Complex.imCLM - (V z).im • Complex.reCLM

def divergence (V : ℂ → ℂ) (z : ℂ) : ℝ :=
  (fderiv ℝ V z 1).re + (fderiv ℝ V z Complex.I).im

def loopIntegral (eta : ComplexForm) (c : JordanSides.RegularJordanLoop) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    eta (JordanSides.lift c.curve t) (deriv (JordanSides.lift c.curve) t)

def circleFormIntegral (eta : ComplexForm) (b : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), eta (circleMap b r θ) (deriv (circleMap b r) θ)

def jordanGreen_type : Prop :=
  ∀ (c : JordanSides.RegularJordanLoop) (D E U : Set ℂ) (eta : ComplexForm),
    JordanSides.IsJordanSides c D E → IsOpen U → closure D ⊆ U →
    ContDiffOn ℝ 1 eta U → ∀ z ∈ D,
      (∫ x in D, curl eta x ∂Base.planeArea) =
        (Winding.winding c.traversal z : ℝ) * loopIntegral eta c

def jordanDivergence_type : Prop :=
  ∀ (c : JordanSides.RegularJordanLoop) (D E U : Set ℂ) (V : ℂ → ℂ),
    JordanSides.IsJordanSides c D E → IsOpen U → closure D ⊆ U →
    ContDiffOn ℝ 1 V U → ∀ z ∈ D,
      (∫ x in D, divergence V x ∂Base.planeArea) =
        (Winding.winding c.traversal z : ℝ) * loopIntegral (fluxForm V) c

/-- The area with the sign of the given traversal. -/
def signedJordanArea_type : Prop :=
  ∀ (c : JordanSides.RegularJordanLoop) (D E : Set ℂ),
    JordanSides.IsJordanSides c D E → ∀ z ∈ D,
      (∫ t in (0 : ℝ)..1,
        star (JordanSides.lift c.curve t) * deriv (JordanSides.lift c.curve) t /
          (2 * Complex.I)) =
        (Winding.winding c.traversal z : ℂ) * (Base.planeArea D).toReal

def exciseClosedDisks (D : Set ℂ) {n : ℕ} (p : Fin n → ℂ) (q : Fin n → ℝ) : Set ℂ :=
  D \ ⋃ i, Metric.closedBall (p i) (q i)

def excisedDisk (b : ℂ) (r : ℝ) {n : ℕ} (p : Fin n → ℂ) (q : Fin n → ℝ) : Set ℂ :=
  exciseClosedDisks (Metric.ball b r) p q

def InteriorCircularHoles (D : Set ℂ) {n : ℕ} (p : Fin n → ℂ) (q : Fin n → ℝ) : Prop :=
  (∀ i, 0 < q i ∧ Metric.closedBall (p i) (q i) ⊆ D) ∧
    Pairwise (fun i j => Disjoint (Metric.closedBall (p i) (q i))
      (Metric.closedBall (p j) (q j)))

def InteriorHoles (b : ℂ) (r : ℝ) {n : ℕ} (p : Fin n → ℂ) (q : Fin n → ℝ) : Prop :=
  InteriorCircularHoles (Metric.ball b r) p q

def excisedJordanGreen_type : Prop :=
  ∀ (c : JordanSides.RegularJordanLoop) (D E U : Set ℂ)
    (n : ℕ) (p : Fin n → ℂ) (q : Fin n → ℝ) (eta : ComplexForm),
    JordanSides.IsJordanSides c D E → InteriorCircularHoles D p q →
    IsOpen U → closure (exciseClosedDisks D p q) ⊆ U → ContDiffOn ℝ 1 eta U →
    ∀ z ∈ D, (∫ x in exciseClosedDisks D p q, curl eta x ∂Base.planeArea) =
      (Winding.winding c.traversal z : ℝ) * loopIntegral eta c -
        ∑ i, circleFormIntegral eta (p i) (q i)

def excisedJordanDivergence_type : Prop :=
  ∀ (c : JordanSides.RegularJordanLoop) (D E U : Set ℂ)
    (n : ℕ) (p : Fin n → ℂ) (q : Fin n → ℝ) (V : ℂ → ℂ),
    JordanSides.IsJordanSides c D E → InteriorCircularHoles D p q →
    IsOpen U → closure (exciseClosedDisks D p q) ⊆ U → ContDiffOn ℝ 1 V U →
    ∀ z ∈ D, (∫ x in exciseClosedDisks D p q, divergence V x ∂Base.planeArea) =
      (Winding.winding c.traversal z : ℝ) * loopIntegral (fluxForm V) c -
        ∑ i, circleFormIntegral (fluxForm V) (p i) (q i)

def excisedDiskGreen_type : Prop :=
  ∀ (n : ℕ) (b : ℂ) (r : ℝ) (p : Fin n → ℂ) (q : Fin n → ℝ)
    (U : Set ℂ) (eta : ComplexForm), 0 < r → InteriorHoles b r p q →
    IsOpen U → closure (excisedDisk b r p q) ⊆ U → ContDiffOn ℝ 1 eta U →
      (∫ z in excisedDisk b r p q, curl eta z ∂Base.planeArea) =
        circleFormIntegral eta b r - ∑ i, circleFormIntegral eta (p i) (q i)

def excisedDiskDivergence_type : Prop :=
  ∀ (n : ℕ) (b : ℂ) (r : ℝ) (p : Fin n → ℂ) (q : Fin n → ℝ)
    (U : Set ℂ) (V : ℂ → ℂ), 0 < r → InteriorHoles b r p q →
    IsOpen U → closure (excisedDisk b r p q) ⊆ U → ContDiffOn ℝ 1 V U →
      (∫ z in excisedDisk b r p q, divergence V z ∂Base.planeArea) =
        circleFormIntegral (fluxForm V) b r - ∑ i, circleFormIntegral (fluxForm V) (p i) (q i)

def circularMean (u : ℂ → ℝ) (b : ℂ) (t : ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * Real.pi), u (circleMap b (Real.exp t) θ)) / (2 * Real.pi)

def circularGradientFlux_type : Prop :=
  ∀ (u : ℂ → ℝ) (b : ℂ) (t : ℝ) (U : Set ℂ),
    IsOpen U → Metric.sphere b (Real.exp t) ⊆ U → ContDiffOn ℝ 1 u U →
    HasDerivAt (circularMean u b)
      (circleFormIntegral (fluxForm (gradient u)) b (Real.exp t) / (2 * Real.pi)) t

end Specs.YeChenExp.GreenIntegral
