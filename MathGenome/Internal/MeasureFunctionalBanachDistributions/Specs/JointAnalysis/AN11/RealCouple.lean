import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace JointAnalysis.AN11

variable (𝕜 V X₀ X₁ : Type*) [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]

/-- The endpoints carry their own norms. Compatibility is expressed by closedness
of the zero-sum pairs in the product, so the quotient sum is Hausdorff.
This avoids requiring a particular topology on all of the ambient vector space. -/
structure RealCouple where
  left : X₀ →ₗ[𝕜] V
  right : X₁ →ₗ[𝕜] V
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  closed_kernel : IsClosed {p : X₀ × X₁ | left p.1 + right p.2 = 0}

namespace RealCouple

/-- For scalar functions the ambient equality is equality almost everywhere. -/
abbrev FunctionCouple {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) :=
  RealCouple 𝕜 (Ω →ₘ[μ] 𝕜) X₀ X₁

/-- Inhomogeneous scales retain the low block, hence use the full distribution space. -/
abbrev DyadicCouple (d : ℕ) (Y₀ Y₁ : Type*) [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀]
    [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] :=
  RealCouple ℂ (TemperedDistribution (EuclideanSpace ℝ (Fin d)) ℂ) Y₀ Y₁

variable {𝕜 V X₀ X₁}

def parameterMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal t⁻¹)

variable (C : RealCouple 𝕜 V X₀ X₁)

def sumSpace : Submodule 𝕜 V := LinearMap.range C.left ⊔ LinearMap.range C.right

/-- For t > 0. The extended infimum is infinite outside the algebraic sum. -/
def K (t : ℝ) (f : V) : ℝ≥0∞ :=
  sInf {a | ∃ x y, C.left x + C.right y = f ∧
    a = ‖x‖ₑ + ENNReal.ofReal t * ‖y‖ₑ}

def profile (θ : ℝ) (f : V) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal t ^ (-θ) * C.K t f

/-- Extended norm for 0 < θ < 1 and 1 ≤ q ≤ ∞. -/
def size (θ : ℝ) (q : ℝ≥0∞) (f : V) : ℝ≥0∞ :=
  if q = ∞ then ⨆ t ∈ Ioi (0 : ℝ), C.profile θ f t
  else (∫⁻ t, C.profile θ f t ^ q.toReal ∂parameterMeasure) ^ (1 / q.toReal)

def space (θ : ℝ) (q : ℝ≥0∞) : Set V :=
  {f | θ ∈ Ioo (0 : ℝ) 1 ∧ 1 ≤ q ∧ f ∈ C.sumSpace ∧ C.size θ q f < ∞}

def interpolationNorm (θ : ℝ) (q : ℝ≥0∞) (f : C.space θ q) : ℝ :=
  (C.size θ q f.val).toReal

namespace Spec
abbrev MeasureType := Measure ℝ
abbrev SumType :=
  ∀ {𝕜 V X₀ X₁ : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁],
    RealCouple 𝕜 V X₀ X₁ → Submodule 𝕜 V
abbrev KType :=
  ∀ {𝕜 V X₀ X₁ : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁],
    RealCouple 𝕜 V X₀ X₁ → ℝ → V → ℝ≥0∞
abbrev ProfileType :=
  ∀ {𝕜 V X₀ X₁ : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁],
    RealCouple 𝕜 V X₀ X₁ → ℝ → V → ℝ → ℝ≥0∞
abbrev SizeType :=
  ∀ {𝕜 V X₀ X₁ : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁],
    RealCouple 𝕜 V X₀ X₁ → ℝ → ℝ≥0∞ → V → ℝ≥0∞
abbrev SpaceType :=
  ∀ {𝕜 V X₀ X₁ : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁],
    RealCouple 𝕜 V X₀ X₁ → ℝ → ℝ≥0∞ → Set V
abbrev NormType :=
  ∀ {𝕜 V X₀ X₁ : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁],
    ∀ (D : RealCouple 𝕜 V X₀ X₁) (θ : ℝ) (q : ℝ≥0∞), D.space θ q → ℝ
end Spec
end RealCouple
end JointAnalysis.AN11
