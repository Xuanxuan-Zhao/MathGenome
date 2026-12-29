import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PacketEstimate

noncomputable section
open MeasureTheory
open scoped ComplexConjugate
open Specs.AN06.Fourier (L2)
namespace JointExpansions.AN19
variable {d : ℕ}

def RepresentsWeyl (h : SemiParam) (a : Phase d → ℂ) (T : L2 d →L[ℂ] L2 d) : Prop :=
  ∀ u v : SchwartzMap (E d) ℂ, inner ℂ (v.toLp 2 volume) (T (u.toLp 2 volume)) =
    weylPairing h a u v

/-- Quantization at one parameter. The zero fallback is irrelevant for B families. -/
def boundedWeyl (h : SemiParam) (a : Phase d → ℂ) : L2 d →L[ℂ] L2 d := by
  classical
  exact if e : ∃ T, RepresentsWeyl h a T then e.choose else 0

namespace D02_02.Expected
def quantizationType := {d : ℕ} → SemiParam → (Phase d → ℂ) → L2 d →L[ℂ] L2 d

def extension : Prop := ∀ {d : ℕ} {a : SemiParam → Phase d → ℂ}, IsSemiSymbol a →
  ∀ h : SemiParam, RepresentsWeyl h (a h) (boundedWeyl h (a h)) ∧
    (∀ T, RepresentsWeyl h (a h) T → T = boundedWeyl h (a h)) ∧
    ContinuousLinearMap.adjoint (boundedWeyl h (a h)) =
      boundedWeyl h (fun z => conj (a h z))

def bound : Prop := ∀ d N : ℕ, d < N → ∃ C : ℝ, 0 < C ∧
  ∀ a : SemiParam → Phase d → ℂ, IsSemiSymbol a → ∀ h : SemiParam,
    ‖boundedWeyl h (a h)‖ ≤ C * PacketEstimate.derivativeSum (2*N) (a h)
end D02_02.Expected
end JointExpansions.AN19
