import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCoordinateSteps
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDensity
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZHeightTest

open MeasureTheory Set
open scoped NNReal

namespace Specs.ShiftLimits.Classical.Substitution

open OrdinaryV89

universe u v

/-- Image length and substitution on Borel subsets of a strictly monotone domain,
including intervals and derivatives which vanish. -/
def MonotoneSubstitution : Prop := monotoneSubstitutionStatement

/-- On a compact interval, image length is the real integral of the absolute derivative. -/
def IntervalImageLength : Prop := intervalImageLengthStatement

/-- Change of variables on every Borel subset of an open domain of an injective C¹
map. Taking the Borel subset to be the open domain gives the whole-domain formula. -/
def OpenSubstitution : Prop := openSubstitutionStatement

/-- The absolute partial derivative gives the substitution weight for a map that
locally replaces a single coordinate and has nonzero partial derivative there. -/
def OneCoordinateSubstitution : Prop := oneCoordinateSubstitutionStatement

/-- One list of local C¹ coordinate changes works on an open neighborhood of each
point. It uses at most the dimension many replacements, together with permutations. -/
def LocalFactorization : Prop := ApCoordinateSteps.LocalFactorization.{u}

/-- A C¹ change of charts with C¹ inverse admits the local factorization. -/
def LocalDiffeomorphismFactorization : Prop :=
  ApCoordinateSteps.LocalDiffeomorphismFactorization.{u}

/-- On a smaller coordinate box, a C¹ transition and its inverse each satisfy
a Lipschitz bound, with the inverse bound on the image of that box. -/
def ChartMetricComparison : Prop :=
  ∀ {d : ℕ} (e : OpenPartialHomeomorph (Coordinates d) (Coordinates d))
    {p : Coordinates d}, p ∈ e.source →
    ContDiffOn ℝ 1 e e.source → ContDiffOn ℝ 1 e.symm e.target →
    ∃ (r : ℝ) (K L : ℝ≥0), 0 < r ∧ Metric.ball p r ⊆ e.source ∧
      LipschitzOnWith K e (Metric.ball p r) ∧
      LipschitzOnWith L e.symm (e '' Metric.ball p r)

/-- Bochner substitution on Borel subsets of a strictly monotone interval,
also allowing complex-valued integrands. -/
def MonotoneBochnerSubstitution : Prop :=
  ∀ {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {I E : Set ℝ} {F D : ℝ → ℝ},
    (StrictMonoOn F I ∨ StrictAntiOn F I) →
    (∀ x ∈ I, HasDerivWithinAt F (D x) I x) →
    MeasurableSet E → E ⊆ I →
    ∀ g : ℝ → B,
      (IntegrableOn g (F '' E) ↔ IntegrableOn (fun x => |D x| • g (F x)) E) ∧
      (∫ y in F '' E, g y) = ∫ x in E, |D x| • g (F x)

/-- Bochner substitution on a Borel restriction of an injective C¹ Euclidean map. -/
def OpenBochnerSubstitution : Prop :=
  ∀ {d : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {U E : Set (Coordinates d)} {F : Coordinates d → Coordinates d},
    IsOpen U → ContDiffOn ℝ 1 F U → InjOn F U → MeasurableSet E → E ⊆ U →
    ∀ g : Coordinates d → B,
      (IntegrableOn g (F '' E) ↔
        IntegrableOn (fun x => |(fderiv ℝ F x).det| • g (F x)) E) ∧
      (∫ y in F '' E, g y) = ∫ x in E, |(fderiv ℝ F x).det| • g (F x)

def ChartDensity : Prop := chartDensityStatement

def MetricDensity : Prop := metricDensityStatement

def HalfSpaceDensity : Prop := halfSpaceDensityStatement

def HalfSpaceJacobian : Prop := halfSpaceJacobianStatement

def HalfSpaceOverlap : Prop := halfSpaceOverlapStatement

/-- The countable first-chart construction gives a unique measure which restricts
in every chart to hyperbolic volume. -/
def QuotientVolume : Prop := quotientVolumeStatement.{u, v}

open LocalUniformity.Eisenstein

/-- The ambient chart density gives the LU upper half-space measure after
restriction to positive height. -/
def LUHalfSpaceVolume : Prop :=
  (densityMeasure halfSpaceDensity).restrict upperHalfSpace = Hyperbolic.hyperbolicVolume

/-- On the actual LU orbit space the measure is determined by the hyperbolic
measure in all injective projection charts. -/
def LUQuotientVolume : Prop :=
  ∀ (H : Subgroup KubSpec.Group) (m : Integer), ZQuotientSpec.Geometry H m →
    ∃! μ, ZHeightTestSpec.IsQuotientVolume H μ

end Specs.ShiftLimits.Classical.Substitution
