import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ScaleData
import Mathlib.Analysis.RCLike.Basic

open scoped ENNReal
noncomputable section
namespace JointExpansions.AN13.SchemeSpec

universe u v

/-- Approximation sets need not be linear. The same κ works at every level. -/
structure Scheme (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] where
  V : ℕ+ → Set X
  κ : ℕ+
  closed : ∀ n, IsClosed (V n)
  nested : Monotone V
  zero_mem : ∀ n, 0 ∈ V n
  smul_mem : ∀ (n) (c : 𝕜), c ≠ 0 → ∀ {x}, x ∈ V n → c • x ∈ V n
  add_mem : ∀ (n) {x y}, x ∈ V n → y ∈ V n → x + y ∈ V (κ * n)

def SchemeType := ∀ (𝕜 : Type u) [RCLike 𝕜] (X : Type v) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X], Type v

def schemeValue : SchemeType.{u,v} := @Scheme.{u,v}

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

def schemeErrorType := ∀ {K : Type u} [RCLike K] {Y : Type v} [NormedAddCommGroup Y]
    [NormedSpace K Y], Scheme K Y → ℕ+ → Y → ℝ

def schemeError (S : Scheme 𝕜 X) (n : ℕ+) (f : X) : ℝ :=
  Metric.infDist f (S.V n)

def errorTermType := ∀ {K : Type u} [RCLike K] {Y : Type v} [NormedAddCommGroup Y]
    [NormedSpace K Y], Scheme K Y → {s : ℝ // 0 < s} → ScaleExponent → Y → ℝ≥0∞

def errorTerm (S : Scheme 𝕜 X) (s : {s : ℝ // 0 < s}) (q : ScaleExponent) (f : X) : ℝ≥0∞ :=
  ScaleDataSpec.weightedEllQ q fun n =>
    (n.val : ℝ≥0∞) ^ s.val * ENNReal.ofReal (schemeError S n f)

def approximationNormType := errorTermType.{u,v}

def approximationNorm (S : Scheme 𝕜 X) (s : {s : ℝ // 0 < s}) (q : ScaleExponent)
    (f : X) : ℝ≥0∞ :=
  ENNReal.ofReal ‖f‖ + errorTerm S s q f

def approximationSpaceType := ∀ {K : Type u} [RCLike K] {Y : Type v} [NormedAddCommGroup Y]
    [NormedSpace K Y], Scheme K Y → {s : ℝ // 0 < s} → ScaleExponent → Set Y

def approximationSpace (S : Scheme 𝕜 X) (s : {s : ℝ // 0 < s}) (q : ScaleExponent) : Set X :=
  ScaleDataSpec.finiteLocus (approximationNorm S s q)

end JointExpansions.AN13.SchemeSpec
