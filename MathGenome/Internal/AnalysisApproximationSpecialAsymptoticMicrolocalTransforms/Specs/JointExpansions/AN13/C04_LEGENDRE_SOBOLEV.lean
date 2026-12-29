import Mathlib.Topology.ContinuousMap.Polynomial
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.LegendreEnergy
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
open Set Polynomial
namespace Specs.JointExpansions.AN13
local notation "D" => Icc (-1 : ℝ) 1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def legendreCoeff (f : ℝ → E) (j : ℕ) : E :=
  ((2 * (j:ℝ) + 1) / 2) • ∫ x in (-1 : ℝ)..1, (legendre j).eval x • f x

def legendreTerm (f : ℝ → E) (j : ℕ) : C(D, E) :=
  ⟨fun x => (legendre j).eval x.val • legendreCoeff f j,
    ((legendre j).continuous.comp continuous_subtype_val).smul continuous_const⟩

def legendreLNorm (f : ℝ → E) : ℝ :=
  Real.sqrt (∫ x in (-1 : ℝ)..1, ‖legendreL f x‖ ^ 2)

/-- Absolute convergence in the uniform norm and an absolute error constant. -/
def legendreSobolev : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℝ → F) (hf : ContDiffOn ℝ 2 f D),
    let g : C(D, F) := ⟨fun x => f x.val, hf.continuousOn.domRestrict⟩
    Summable (fun j => ‖legendreTerm f j‖) ∧ HasSum (legendreTerm f) g ∧
    ∀ n : ℕ, ‖g - ∑ j ∈ Finset.range (n+1), legendreTerm f j‖ ≤
      K / Real.sqrt ((n:ℝ)+1) * legendreLNorm f

end Specs.JointExpansions.AN13
