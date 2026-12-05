import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.RieszThorin

/-! The Euclidean specialization of AN06-C04-01. -/

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Interpolation.EuclideanHausdorffYoung

open Specs.AN06.Fourier
open ExpandedFA.Interpolation.RieszThorinSpec (SumSpace)
noncomputable section

abbrev FourierLp (d : ℕ) (p : ℝ≥0∞) := Lp ℂ p (volume : Measure (Euclidean d))
abbrev FourierSum (d : ℕ) := SumSpace (volume : Measure (Euclidean d)) 1 2

/-- The integral and Plancherel transforms extend to a single linear map on
the algebraic sum. All the contractive maps at conjugate exponents are
restrictions of this same map into the corresponding (L^q) spaces. -/
structure FourierFamily (d : ℕ) where
  onSum : FourierSum d →ₗ[ℂ] (Euclidean d →ₘ[volume] ℂ)
  integral_eq : ∀ f : FourierSum d, Integrable (f : Euclidean d →ₘ[volume] ℂ) volume →
    onSum f =ᵐ[volume] integralFourier (f : Euclidean d →ₘ[volume] ℂ)
  plancherel_eq : ∀ (f : L2 d) (hf : (f : Euclidean d →ₘ[volume] ℂ) ∈ FourierSum d),
    onSum ⟨f, hf⟩ = (l2Fourier d f : Euclidean d →ₘ[volume] ℂ)
  operator : ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q],
    p ≤ 2 → FourierLp d p →L[ℂ] FourierLp d q
  norm_le : ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp : p ≤ 2), ‖operator p q hp‖ ≤ 1
  agrees_on_sum : ∀ (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (hp : p ≤ 2) (f : FourierLp d p),
    ∃ hf : (f : Euclidean d →ₘ[volume] ℂ) ∈ FourierSum d,
      (operator p q hp f : Euclidean d →ₘ[volume] ℂ) = onSum ⟨f, hf⟩

def Statement : Prop := ∀ d : ℕ, 1 ≤ d → Nonempty (FourierFamily d)

/-- On integrable representatives the extension is given by the Fourier integral. -/
def IntegralAgreement : Prop :=
  ∀ {d : ℕ} (F : FourierFamily d) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q] (hp : p ≤ 2)
    (f : Euclidean d → ℂ) (hf : MemLp f p volume), Integrable f volume →
    (F.operator p q hp (hf.toLp f) : Euclidean d → ℂ) =ᵐ[volume] integralFourier f

/-- At the two endpoints the maps recover the original integral and unitary actions. -/
def Endpoints : Prop :=
  ∀ {d : ℕ} (F : FourierFamily d) (h₁ : (1 : ℝ≥0∞) ≤ 2) (h₂ : (2 : ℝ≥0∞) ≤ 2),
    (∀ f : FourierLp d 1,
      (F.operator 1 ∞ h₁ f : Euclidean d → ℂ) =ᵐ[volume] integralFourier f) ∧
    ∀ f : L2 d, F.operator 2 2 h₂ f = l2Fourier d f

/-- At any two exponents, a common input has the same Fourier image a.e. -/
def IntersectionCompatibility : Prop :=
  ∀ {d : ℕ} (F : FourierFamily d) (p q r s : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ r)] [Fact (1 ≤ s)]
    [ENNReal.HolderConjugate p q] [ENNReal.HolderConjugate r s]
    (hp : p ≤ 2) (hr : r ≤ 2) (f : FourierLp d p) (g : FourierLp d r),
    (f : Euclidean d → ℂ) =ᵐ[volume] g →
    (F.operator p q hp f : Euclidean d → ℂ) =ᵐ[volume] F.operator r s hr g

end

end Specs.AN06.Interpolation.EuclideanHausdorffYoung
