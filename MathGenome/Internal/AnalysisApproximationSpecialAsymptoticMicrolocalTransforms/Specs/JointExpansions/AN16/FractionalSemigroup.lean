import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C02_GAMMA_MOMENT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C03_04

noncomputable section
open MeasureTheory Set
namespace JointExpansions.AN16

def fractionalKernel (a t : ℝ) : ℂ := ↑(t ^ (a - 1)) / (Real.Gamma a : ℂ)
def fractionalIntegral (a : ℝ) (f : ℝ → ℂ) := WeightedConv.causal (fractionalKernel a) f

namespace Expected
def fractionalKernelType := ℝ → ℝ → ℂ
def fractionalIntegralType := ℝ → (ℝ → ℂ) → ℝ → ℂ

def fractionalKernelLaw : Prop :=
  ∀ c a : ℝ, 0 < c → 0 < a →
    LaplaceMem c 1 (fractionalKernel a) ∧
    laplaceNorm c 1 (fractionalKernel a) = ENNReal.ofReal (c ^ (-a)) ∧
    ∀ s : ℂ, s.re = c → laplace (fractionalKernel a) s =
      Complex.exp (-(a : ℂ) * Complex.log s)

def fractionalIntegralLaw : Prop :=
  ∀ c a : ℝ, 0 < c → 0 < a → ∀ f, LaplaceMem c 1 f →
    WeightedConv.causalExists (fractionalKernel a) f ∧
    LaplaceMem c 1 (fractionalIntegral a f) ∧
    laplaceNorm c 1 (fractionalIntegral a f) ≤ ENNReal.ofReal (c ^ (-a)) * laplaceNorm c 1 f ∧
    ∀ s : ℂ, s.re = c → laplace (fractionalIntegral a f) s =
      Complex.exp (-(a : ℂ) * Complex.log s) * laplace f s

def fractionalSemigroup : Prop :=
  ∀ c a b : ℝ, 0 < c → 0 < a → 0 < b → ∀ f, LaplaceMem c 1 f →
    fractionalIntegral a (fractionalIntegral b f) =ᵐ[halfLine] fractionalIntegral (a+b) f

def fractionalOne : Prop :=
  ∀ (f : ℝ → ℂ) (t : ℝ), fractionalIntegral 1 f t = ∫ u in Ioo 0 t, f u

def fractionalCongr : Prop :=
  ∀ (a : ℝ) (f g : ℝ → ℂ), f =ᵐ[halfLine] g → fractionalIntegral a f = fractionalIntegral a g

end Expected
end JointExpansions.AN16
