import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.HarmonicDistance
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.TorusTests

open Filter MeasureTheory
open scoped Topology BigOperators ENNReal

namespace ShiftLimits.SignHarmonicsSpec

noncomputable section

/-- The fair sign law, viewed as a law on the circle. -/
def fairSign : ProbabilityMeasure Circle :=
  ⟨(2 : ℝ≥0∞)⁻¹ • Measure.dirac 1 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1),
    ⟨by simp [← two_mul, ENNReal.mul_inv_cancel]⟩⟩

abbrev fairSignType := ProbabilityMeasure Circle

/-- Liouville at positive indices, with the canonical auxiliary phase at zero. -/
def liouvillePhase : Phase :=
  Phase.ofFun (fun n ↦ (-1 : Circle) ^ ArithmeticFunction.cardFactors n)
    (by simp) (by simp) (by
      intro m n hm hn
      rw [ArithmeticFunction.cardFactors_mul hm.ne' hn.ne', pow_add])

abbrev liouvillePhaseType := Phase

def IsSign (z : Circle) : Prop := z = 1 ∨ z = -1

def IsSignPhase (f : Phase) : Prop := ∀ n : ℕ, 0 < n → IsSign (f n)

def IsSignLaw (μ : ProcessSpec.ProcessLaw Circle) : Prop :=
  ∀ᵐ x ∂(μ : Measure (ProcessSpec.Path Circle)), ∀ i : ℤ, IsSign (x i)

def signMean (μ : ProcessSpec.ProcessLaw Circle) (i : ℤ) : ProcessSpec.Path Circle → ℂ :=
  StructureSpec.siteConditionalExpectation (μ : Measure (ProcessSpec.Path Circle))
    {j | j ≠ i} id i (fun z : Circle ↦ (z : ℂ))

def signProbability (μ : ProcessSpec.ProcessLaw Circle) (i : ℤ) (s : Circle) :
    ProcessSpec.Path Circle → ℂ :=
  StructureSpec.siteConditionalExpectation (μ : Measure (ProcessSpec.Path Circle))
    {j | j ≠ i} id i (fun z : Circle ↦ Set.indicator {s} (fun _ ↦ (1 : ℂ)) z)

/-- The two conditional sign probabilities are determined by the first moment. -/
def conditionalSignStatement : Prop :=
  ∀ (μ : ProcessSpec.ProcessLaw Circle), IsSignLaw μ → ∀ (i : ℤ) (s : Circle), IsSign s →
    signProbability μ i s =ᵐ[(μ : Measure (ProcessSpec.Path Circle))]
      fun x ↦ (1 + (s : ℂ) * signMean μ i x) / 2

def conditionalIIDStatement : Prop :=
  ∀ (μ : ProcessSpec.ProcessLaw Circle), IsSignLaw μ →
    ((∀ i : ℤ, signMean μ i =ᵐ[(μ : Measure (ProcessSpec.Path Circle))] 0) ↔
      μ = ProcessSpec.iid fairSign)

def shiftLimitSignStatement : Prop :=
  ∀ (f : Phase), IsSignPhase f → ∀ μ : ProcessSpec.ProcessLaw Circle,
    ProcessSpec.IsOrdinaryShiftLimit f.circleExtend μ → IsSignLaw μ

/-- Ordinary unweighted correlations, with distinct signed shifts and zero extension. -/
def Chowla (b : OrdinaryV89.ArithmeticSequence) : Prop :=
  ∀ H : Finset ℤ, H.Nonempty →
    Tendsto (fun N : ℕ ↦ OrdinaryV89.prefixAverage (N : ℝ) (fun n ↦
      ∏ i ∈ H, OrdinaryV89.zeroExtend b ((n : ℤ) + i))) atTop (𝓝 0)

def distanceStatement : Prop :=
  ∀ (f : Phase), IsSignPhase f →
    (OrdinaryV89.D f.toArithmeticSequence ↔
      ∀ μ : ProcessSpec.ProcessLaw Circle, ProcessSpec.IsOrdinaryShiftLimit f.circleExtend μ →
        μ = ProcessSpec.iid fairSign)

def chowlaStatement : Prop :=
  ∀ (f : Phase), IsSignPhase f →
    (Chowla f.toArithmeticSequence ↔
      ∀ μ : ProcessSpec.ProcessLaw Circle, ProcessSpec.IsOrdinaryShiftLimit f.circleExtend μ →
        μ = ProcessSpec.iid fairSign)

def liouvilleBridgeStatement : Prop :=
  ∀ n : ℕ, 0 < n → (liouvillePhase n : ℂ) = OrdinaryV89.liouville n

def liouvilleChowlaStatement : Prop :=
  Chowla OrdinaryV89.liouville

def liouvilleProcessStatement : Prop :=
  ProcessSpec.WeakConverges atTop (ProcessSpec.empiricalLaw liouvillePhase.circleExtend)
    (ProcessSpec.iid fairSign)

def liouvilleWordStatement : Prop :=
  ∀ m : ℕ, ProcessSpec.WeakConverges atTop
    (fun N ↦ ProcessSpec.empiricalWordLaw liouvillePhase.circleExtend N m)
    ⟨Measure.pi (fun _ : Fin m ↦ (fairSign : Measure Circle)), inferInstance⟩

end

end ShiftLimits.SignHarmonicsSpec
