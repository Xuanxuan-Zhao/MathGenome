import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtEndChart
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace YeChenII.RtFlatSpec

open RtEndChartSpec

/-- One representative per horizontal integer orbit. -/
def fundamentalStrip : Set ℂ := {z | 0 ≤ z.re ∧ z.re < 1}

def fundamentalStrip_type := Set ℂ

/-- The length factor in the exponential coordinate, for the cylinder metric
induced by Euclidean length in its translation coordinates. -/
def flatChartDensity (upper : Bool) (w : ℂ) : ℝ := ‖w * scale upper‖⁻¹

def flatChartDensity_type := Bool → ℂ → ℝ

/-- Representatives of a chart restriction of a cylinder. -/
def flatRepresentatives (upper : Bool) (a : ℝ) (b : Option ℝ) (E : Set ℂ) : Set ℂ :=
  (fundamentalStrip ∩ strip upper a b) ∩ chart upper ⁻¹' E

def flatRepresentatives_type := Bool → ℝ → Option ℝ → Set ℂ → Set ℂ

def flatFundamentalChart_type : Prop :=
  ∀ upper a b, MeasurableSet (fundamentalStrip ∩ strip upper a b) ∧
    BijOn (chart upper) (fundamentalStrip ∩ strip upper a b) (chartDomain a b)

def flatChartMetric_type : Prop :=
  ∀ (upper : Bool) (z v : ℂ),
    ‖v‖ = flatChartDensity upper (chart upper z) * ‖(chart upper z * scale upper) * v‖

def flatChartArea_type : Prop :=
  ∀ (upper : Bool) (a : ℝ) (b : Option ℝ) (E : Set ℂ),
    NullMeasurableSet E (volume : Measure ℂ) → E ⊆ chartDomain a b →
    ∀ g : ℂ → ℝ≥0∞,
      (∫⁻ z in flatRepresentatives upper a b E, g (chart upper z) ∂volume) =
      ∫⁻ w in E, ENNReal.ofReal (flatChartDensity upper w ^ 2) * g w ∂volume

/-- The chart coefficient satisfies the pullback law on the entire lifted strip.
No regularity at poles is needed for this transformation of coefficients. -/
def flatFormDescent_type : Prop :=
  ∀ (upper : Bool) (a : ℝ) (b : Option ℝ) (f : ℂ → ℂ),
    UnitPeriodicOn (strip upper a b) f →
    ∃ h : ℂ → ℂ,
      (∀ z ∈ strip upper a b, h (chart upper z) * (chart upper z * scale upper) = f z) ∧
      ∀ h' : ℂ → ℂ,
        (∀ z ∈ strip upper a b, h' (chart upper z) * (chart upper z * scale upper) = f z) →
        EqOn h' h (chartDomain a b)

def flatFormArea_type : Prop :=
  ∀ (upper : Bool) (a : ℝ) (b : Option ℝ) (E : Set ℂ) (f h : ℂ → ℂ),
    NullMeasurableSet E (volume : Measure ℂ) → E ⊆ chartDomain a b →
    (∀ z ∈ strip upper a b, h (chart upper z) * (chart upper z * scale upper) = f z) →
    (∫⁻ z in flatRepresentatives upper a b E, ENNReal.ofReal (‖f z‖ ^ 2) ∂volume) =
    ∫⁻ w in E, ENNReal.ofReal (‖h w‖ ^ 2) ∂volume

/-- Compatibility on a differentiable path piece, for both the complex
integral of the form and the integral of its absolute value. -/
def flatFormIntegral_type : Prop :=
  ∀ (upper : Bool) (a : ℝ) (b : Option ℝ) (f h : ℂ → ℂ),
    (∀ z ∈ strip upper a b, h (chart upper z) * (chart upper z * scale upper) = f z) →
    ∀ (l r : ℝ) (γ : ℝ → ℂ),
      l < r → MapsTo γ (Icc l r) (strip upper a b) →
      DifferentiableOn ℝ γ (Icc l r) →
      ((∫ t in l..r, f (γ t) * derivWithin γ (Icc l r) t) =
        ∫ t in l..r, h (chart upper (γ t)) * derivWithin (chart upper ∘ γ) (Icc l r) t) ∧
      ((∫ t in l..r, ‖f (γ t) * derivWithin γ (Icc l r) t‖) =
        ∫ t in l..r, ‖h (chart upper (γ t)) * derivWithin (chart upper ∘ γ) (Icc l r) t‖)

/-- A nonempty open rectangle is a special case of the open convex domain
in the source. The target is the cylinder represented by its exponential
coordinate. The lift may be given any representative at a base point. -/
def flatHolomorphicLift_type : Prop :=
  ∀ (upper : Bool) (a : ℝ) (b : Option ℝ) (U : Set ℂ) (g : ℂ → ℂ),
    IsOpen U → Convex ℝ U → DifferentiableOn ℂ g U →
    MapsTo g U (chartDomain a b) →
    ∀ z₀ ∈ U, ∀ p ∈ strip upper a b, chart upper p = g z₀ →
      ∃ F : ℂ → ℂ,
        DifferentiableOn ℂ F U ∧ MapsTo F U (strip upper a b) ∧
        EqOn (chart upper ∘ F) g U ∧ F z₀ = p ∧
        ∀ G : ℂ → ℂ, ContinuousOn G U → EqOn (chart upper ∘ G) g U →
          ∃! j : ℤ, ∀ z ∈ U, G z = F z + (j : ℂ)

def flatRectangleLift_type : Prop :=
  ∀ (upper : Bool) (a : ℝ) (b : Option ℝ) (l r d e : ℝ) (g : ℂ → ℂ),
    let U := Complex.re ⁻¹' Ioo l r ∩ Complex.im ⁻¹' Ioo d e
    l < r → d < e → DifferentiableOn ℂ g U → MapsTo g U (chartDomain a b) →
      ∃ F : ℂ → ℂ,
        DifferentiableOn ℂ F U ∧ MapsTo F U (strip upper a b) ∧
        EqOn (chart upper ∘ F) g U ∧
        ∀ G : ℂ → ℂ, ContinuousOn G U → EqOn (chart upper ∘ G) g U →
          ∃! j : ℤ, ∀ z ∈ U, G z = F z + (j : ℂ)

end YeChenII.RtFlatSpec
