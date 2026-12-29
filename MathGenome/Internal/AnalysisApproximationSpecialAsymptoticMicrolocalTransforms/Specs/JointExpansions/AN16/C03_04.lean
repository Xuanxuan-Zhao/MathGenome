import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C02_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RealConvolution

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace JointExpansions.AN16.WeightedConv
open RealConvolution
abbrev Input := ℝ → ℂ

def causal (f g : Input) (t : ℝ) := ∫ y in Ioo 0 t, f (t-y) * g y
def multiplicative (f g : Input) (x : ℝ) := ∫ y, f (x/y) * g y ∂logMeasure

def causalExists (f g : Input) : Prop :=
  ∀ᵐ t ∂halfLine, IntegrableOn (fun y => f (t-y) * g y) (Ioo 0 t)
def multiplicativeExists (f g : Input) : Prop :=
  ∀ᵐ x ∂logMeasure, Integrable (fun y => f (x/y) * g y) logMeasure

def zeroInput (c : ℝ) (f : Input) := (Ioi 0).indicator (laplaceWeight c f)
def logInput (c : ℝ) (f : Input) (u : ℝ) := Real.exp (c*u) • f (Real.exp u)

def Law (C : Input → Input → Input) (A : Input → Input → Prop)
    (M : ℝ → ℝ≥0∞ → Input → Prop) (N : ℝ → ℝ≥0∞ → Input → ℝ≥0∞)
    (T : Input → ℂ → ℂ) (W : ℝ → Input → Input) (σ : ℝ → ℝ) : Prop :=
  ∀ (c : ℝ) (f g : Input),
    W c (C f g) = conv (W c f) (W c g) ∧
    (M c 1 f → M c 1 g → A f g ∧ M c 1 (C f g) ∧
      N c 1 (C f g) ≤ N c 1 f * N c 1 g ∧
      ∀ τ : ℝ, T (C f g) (c + Complex.I*τ) =
        T f (c + Complex.I*τ) * T g (c + Complex.I*τ)) ∧
    (M c 1 f → M c 2 g → ∀ a b, (a = f ∧ b = g) ∨ (a = g ∧ b = f) →
      A a b ∧ M c 2 (C a b) ∧ N c 2 (C a b) ≤ N c 1 f * N c 2 g ∧
      ∃ (hg : MemLp (W c g) 2 volume) (h : MemLp (W c (C a b)) 2 volume),
        MemLp (fun τ => transform₂ h.toLp (σ τ)) 2 volume ∧
        (fun τ => transform₂ h.toLp (σ τ)) =ᵐ[volume]
          fun τ => T f (c + Complex.I*τ) * transform₂ hg.toLp (σ τ))

namespace Expected
def convType := Input → Input → Input
def laplaceLaw := Law causal causalExists LaplaceMem laplaceNorm laplace zeroInput id
def mellinLaw := Law multiplicative multiplicativeExists MellinMem mellinNorm mellinTransform logInput Neg.neg
end Expected
end JointExpansions.AN16.WeightedConv
