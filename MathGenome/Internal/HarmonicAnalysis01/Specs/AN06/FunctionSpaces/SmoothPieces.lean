import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DyadicPieces
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.Definitions

/-! # Smooth realizations and kernels of the inhomogeneous dyadic pieces -/

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.FunctionSpaces

open Specs.AN06.Fourier

noncomputable section

variable {d : ℕ}

def dyadicKernelType : Type := ∀ {d : ℕ}, DyadicCutoff d → ℕ → Schwartz d

/-- The inverse Fourier transform of the actual dyadic symbol, including index zero. -/
def dyadicKernel : dyadicKernelType := fun {d} χ j =>
  (schwartzFourier d).symm (dyadicSymbolSchwartz χ j)

def baseDyadicKernelType : Type := ∀ {d : ℕ}, DyadicCutoff d → Schwartz d

/-- The fixed Schwartz kernel whose dilates give the positive-frequency-index kernels. -/
def baseDyadicKernel : baseDyadicKernelType := fun {d} χ =>
  (schwartzFourier d).symm
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Euclidean d)
        (Units.mk0 (2 : ℝ) two_ne_zero)) (dyadicSymbolSchwartz χ 1))

def dyadicPieceFunTemperateType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ) (f : Tempered.Distribution d),
    (dyadicPieceFun χ j f).HasTemperateGrowth

def regularFunctionDyadicPieceFunType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ) (f : Tempered.Distribution d)
    (h : (dyadicPieceFun χ j f).HasTemperateGrowth),
    Tempered.regularFunction h = dyadicPiece χ j f

def dyadicSymbolSupportSuccType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (k : ℕ),
    tsupport (dyadicSymbol χ (k + 1)) ⊆
      {ξ | (2 : ℝ) ^ k ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ (2 : ℝ) ^ (k + 2)}

def baseDyadicKernelFourierType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (ξ : Euclidean d),
    schwartzFourier d (baseDyadicKernel χ) ξ =
      Complex.ofReal (χ ξ - χ ((2 : ℝ) • ξ))

def dyadicKernelSuccType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (k : ℕ) (x : Euclidean d),
    dyadicKernel χ (k + 1) x =
      (2 : ℂ) ^ ((k + 1) * d) * baseDyadicKernel χ ((2 : ℝ) ^ (k + 1) • x)

def integralDyadicKernelSuccType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (k : ℕ),
    (∫ x, dyadicKernel χ (k + 1) x ∂volume) = 0

def dyadicPieceFunRegularLpConvolutionType : Prop :=
  ∀ {d : ℕ} (χ : DyadicCutoff d) (j : ℕ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (f : Lp ℂ p (volume : Measure (Euclidean d))) (x : Euclidean d),
    Specs.AN06.Convolution.convolutionExistsAt (dyadicKernel χ j : Euclidean d → ℂ)
        (f : Euclidean d → ℂ) x ∧
      dyadicPieceFun χ j (Tempered.regularLp f) x =
        Specs.AN06.Convolution.convolution (dyadicKernel χ j : Euclidean d → ℂ)
          (f : Euclidean d → ℂ) x

end

end Specs.AN06.FunctionSpaces
