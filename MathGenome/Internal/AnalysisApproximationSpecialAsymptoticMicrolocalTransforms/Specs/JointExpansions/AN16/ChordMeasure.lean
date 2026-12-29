import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.KleinChords
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_01
noncomputable section
open JointExpansions.AN19 MeasureTheory
open scoped ContDiff Classical
namespace JointExpansions.AN16

def kleinSquare (x v : E 2) : ℝ :=
  lorentz (fderiv ℝ kappaAmbient x v) (fderiv ℝ kappaAmbient x v)

def kleinObject (f : Hyperboloid → ℂ) (x : E 2) : ℂ :=
  if h : x ∈ kleinDisk then (1 - ‖x‖ ^ 2 : ℝ)⁻¹ • f (kappa ⟨x,h⟩) else 0

/-- Arclength density times the object along a Euclidean unit-speed line,
extended by zero off the open chord. -/
def chordIntegrand (f : Hyperboloid → ℂ) (v x : E 2) : ℂ :=
  if h : x ∈ kleinDisk then Real.sqrt (kleinSquare x v) • f (kappa ⟨x,h⟩) else 0

def IH (f : Hyperboloid → ℂ) (w : Direction 2) (p : ℝ) : ℂ :=
  if h : ∃ v : Direction 2, v.val ∈ perp w then
    ∫ t : ℝ, chordIntegrand f h.choose.val (p • w.val + t • h.choose.val)
  else 0

def kleinData (f : Hyperboloid → ℂ) (w : Direction 2) (p : ℝ) : ℂ :=
  if |p| < 1 then (Real.sqrt (1-p^2))⁻¹ • IH f w p else 0

namespace ChordMeasure.Expected
def squareType := E 2 → E 2 → ℝ
def objectType := (Hyperboloid → ℂ) → E 2 → ℂ
def integrandType := (Hyperboloid → ℂ) → E 2 → E 2 → ℂ
def dataType := (Hyperboloid → ℂ) → Direction 2 → ℝ → ℂ

def metric : Prop :=
  ∀ x ∈ kleinDisk, ∀ v : E 2, kleinSquare x v =
    ‖v‖^2 / (1 - ‖x‖^2) + (dot x v)^2 / (1 - ‖x‖^2)^2

def speed : Prop :=
  ∀ (w v : Direction 2), v.val ∈ perp w → ∀ p t : ℝ, p^2 + t^2 < 1 →
    Real.sqrt (kleinSquare (p • w.val + t • v.val) v.val) =
      Real.sqrt (1-p^2) / (1-p^2-t^2)

def extension : Prop :=
  ∀ f, IsHyperbolicTest f → ContDiff ℝ ∞ (kleinObject f) ∧ HasCompactSupport (kleinObject f)

def reduction : Prop :=
  ∀ f, IsHyperbolicTest f → kleinData f = R (kleinObject f)

end ChordMeasure.Expected
end JointExpansions.AN16
