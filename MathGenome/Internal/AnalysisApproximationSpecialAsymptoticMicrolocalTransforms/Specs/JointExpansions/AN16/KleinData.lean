import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RadonData
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Hyperboloid model for AN16-D01-06, paper.tex 17595–17690. -/
noncomputable section
open JointExpansions.AN19 MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN16

abbrev Minkowski : Type :=
  ℝ × E 2

def Expected.MinkowskiType := Type

def lorentz : Minkowski → Minkowski → ℝ :=
  fun U V => -(U.1 * V.1) + dot U.2 V.2

def Expected.lorentzType := Minkowski → Minkowski → ℝ

def upperSheet : Set Minkowski :=
  {X | -(X.1 ^ 2) + ‖X.2‖ ^ 2 = -1 ∧ 0 < X.1}

def Expected.upperSheetType := Set Minkowski

abbrev Hyperboloid : Type :=
  ↥upperSheet

def Expected.HyperboloidType := Type

def hyperbolicTangent : Hyperboloid → Set Minkowski :=
  fun X => {V | lorentz X.val V = 0}

def Expected.hyperbolicTangentType := Hyperboloid → Set Minkowski

def hyperbolicMetric : (X : Hyperboloid) → ↥(hyperbolicTangent X) → ↥(hyperbolicTangent X) → ℝ :=
  fun _ U V => lorentz U.val V.val

def Expected.hyperbolicMetricType := (X : Hyperboloid) → ↥(hyperbolicTangent X) → ↥(hyperbolicTangent X) → ℝ

def kleinDisk : Set (E 2) :=
  {x | ‖x‖ < 1}

def Expected.kleinDiskType := Set (E 2)

def kleinProjection : Hyperboloid → E 2 :=
  fun X => X.val.1⁻¹ • X.val.2

def Expected.kleinProjectionType := Hyperboloid → E 2

/-- Ambient formula used for differentiation on the open disk. -/
def kappaAmbient : E 2 → Minkowski :=
  fun x => (Real.sqrt (1 - ‖x‖ ^ 2))⁻¹ • ((1 : ℝ), x)

def Expected.kappaAmbientType := E 2 → Minkowski

def kappa : ↥kleinDisk → Hyperboloid :=
  fun x => ⟨kappaAmbient x.val, by
    have hx : ‖x.val‖ < 1 := x.property
    have h : 0 < 1 - ‖x.val‖ ^ 2 := by nlinarith [norm_nonneg x.val]
    let s := Real.sqrt (1 - ‖x.val‖ ^ 2)
    have hs : 0 < s := Real.sqrt_pos.2 h
    have he : s ^ 2 = 1 - ‖x.val‖ ^ 2 := Real.sq_sqrt h.le
    change -((s⁻¹ * 1) ^ 2) + ‖s⁻¹ • x.val‖ ^ 2 = -1 ∧ 0 < s⁻¹ * 1
    rw [mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    refine ⟨?_, inv_pos.mpr hs⟩
    field_simp
    nlinarith⟩

def Expected.kappaType := ↥kleinDisk → Hyperboloid

/-- Inverse of the global spatial coordinate chart on the upper sheet. -/
def upperGraph : E 2 → Hyperboloid :=
  fun y => ⟨(Real.sqrt (1 + ‖y‖ ^ 2), y), by
    have h : 0 < 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
    refine ⟨?_, Real.sqrt_pos.2 h⟩
    change -(Real.sqrt (1 + ‖y‖ ^ 2) ^ 2) + ‖y‖ ^ 2 = -1
    rw [Real.sq_sqrt h.le]
    ring⟩

def Expected.upperGraphType := E 2 → Hyperboloid

/-- Smooth in the global graph chart, with compact support in the subspace topology. -/
def IsHyperbolicTest : (Hyperboloid → ℂ) → Prop :=
  fun f => ContDiff ℝ ∞ (f ∘ upperGraph) ∧ HasCompactSupport f

def Expected.IsHyperbolicTestType := (Hyperboloid → ℂ) → Prop

/-- Lorentz orthogonal projection along the normal X of square −1. -/
def tangentProjection : Hyperboloid → Minkowski → Minkowski :=
  fun X W => W + lorentz X.val W • X.val

def Expected.tangentProjectionType := Hyperboloid → Minkowski → Minkowski

/-- Induced covariant derivative of a differentiable tangent field along a curve. -/
def inducedDerivative : (ℝ → Hyperboloid) → (ℝ → Minkowski) → ℝ → Minkowski :=
  fun γ V t => tangentProjection (γ t) (deriv V t)

def Expected.inducedDerivativeType := (ℝ → Hyperboloid) → (ℝ → Minkowski) → ℝ → Minkowski

def hyperbolicVelocity : (ℝ → Hyperboloid) → ℝ → Minkowski :=
  fun γ => deriv (fun t => (γ t).val)

def Expected.hyperbolicVelocityType := (ℝ → Hyperboloid) → ℝ → Minkowski

/-- The domain is all of ℝ. Acceleration is projected using the induced connection. -/
def IsCompleteUnitGeodesic : (ℝ → Hyperboloid) → Prop :=
  fun γ =>
    ContDiff ℝ 2 (fun t => (γ t).val) ∧
    ∀ t : ℝ, lorentz (hyperbolicVelocity γ t) (hyperbolicVelocity γ t) = 1 ∧
      inducedDerivative γ (hyperbolicVelocity γ) t = 0

def Expected.IsCompleteUnitGeodesicType := (ℝ → Hyperboloid) → Prop

abbrev CompleteUnitGeodesic : Type :=
  {γ : ℝ → Hyperboloid // IsCompleteUnitGeodesic γ}

def Expected.CompleteUnitGeodesicType := Type

/-- Unit speed gives ds = dt over the whole complete geodesic. -/
def geodesicArclengthIntegral : (Hyperboloid → ℂ) → CompleteUnitGeodesic → ℂ :=
  fun f γ => ∫ t : ℝ, f (γ.val t) ∂volume

def Expected.geodesicArclengthIntegralType := (Hyperboloid → ℂ) → CompleteUnitGeodesic → ℂ

end JointExpansions.AN16
