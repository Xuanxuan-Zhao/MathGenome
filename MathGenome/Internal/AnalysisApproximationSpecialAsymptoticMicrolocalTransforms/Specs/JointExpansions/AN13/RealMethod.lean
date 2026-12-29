import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ScaleData
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Operator.Basic

open scoped ENNReal
noncomputable section
namespace JointExpansions.AN13

abbrev InterpolationInclusion (𝕜 : Type*) [RCLike 𝕜]
    (Y X : Type*) [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :=
  {i : Y →L[𝕜] X // Function.Injective i}

abbrev InterpolationTheta := ↥(Set.Ioo (0 : ℝ) 1)

namespace RealMethodSpec
open ScaleDataSpec

def kFunctionalType := ∀ {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    InterpolationInclusion 𝕜 Y X → X → ℝ → ℝ

/-- K on positive scales. The real argument is unrestricted for use in integrands. -/
def kFunctional {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (i : InterpolationInclusion 𝕜 Y X) (f : X) (t : ℝ) : ℝ :=
  ⨅ y : Y, ‖f - i.val y‖ + t * ‖y‖

def realMethodTermType := ∀ {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    InterpolationInclusion 𝕜 Y X → InterpolationTheta → ScaleExponent → X → ℝ≥0∞

/-- The integral or pointwise supremum term of (7.1). -/
def realMethodTerm {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (i : InterpolationInclusion 𝕜 Y X) (θ : InterpolationTheta) (q : ScaleExponent) (f : X) : ℝ≥0∞ :=
  scaleIntegral q (Set.Ioc 0 1) fun t =>
    ENNReal.ofReal (t ^ (-θ.val) * kFunctional i f t)

def realMethodNormType := ∀ {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    InterpolationInclusion 𝕜 Y X → InterpolationTheta → ScaleExponent → X → ℝ≥0∞

/-- The extended expression (7.1), including the ambient norm. -/
def realMethodNorm {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (i : InterpolationInclusion 𝕜 Y X) (θ : InterpolationTheta) (q : ScaleExponent) (f : X) : ℝ≥0∞ :=
  ENNReal.ofReal ‖f‖ + realMethodTerm i θ q f

def realMethodSpaceType := ∀ {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    InterpolationInclusion 𝕜 Y X → InterpolationTheta → ScaleExponent → Set X

/-- The interpolation space as a subset of the ambient space. -/
def realMethodSpace {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (i : InterpolationInclusion 𝕜 Y X) (θ : InterpolationTheta) (q : ScaleExponent) : Set X :=
  finiteLocus (realMethodNorm i θ q)

def realMethodAllType := ∀ {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    InterpolationInclusion 𝕜 Y X → InterpolationTheta → ScaleExponent → X → ℝ≥0∞

/-- The full positive scale expression without an added ambient norm. -/
def realMethodAll {𝕜 : Type*} [RCLike 𝕜]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (i : InterpolationInclusion 𝕜 Y X) (θ : InterpolationTheta) (q : ScaleExponent) (f : X) : ℝ≥0∞ :=
  scaleIntegral q (Set.Ioi 0) fun t =>
    ENNReal.ofReal (t ^ (-θ.val) * kFunctional i f t)

end RealMethodSpec
end JointExpansions.AN13
