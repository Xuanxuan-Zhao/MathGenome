import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Forms

noncomputable section
namespace Specs.FourVolumeAnalysis.AN17.Forms
open _root_.D04 Set
open scoped ContDiff

def homotopy_deriv_zero : Prop :=
  ∀ {k : ℕ} (U : Set (E (k+1))) (G : ℝ × E (k+1) → E (k+1))
    (w : fieldValue (k+1) (k+1)), IsOpen U → Bornology.IsBounded U →
    (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ closure U, ContDiffAt ℝ ∞ G z) →
    smoothValue w → (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier U, G (t,x) ∉ tsupport w) →
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (fun s => integralValue U (pullbackValue (fun x => G (s,x)) w)) 0 (Icc 0 1) t

def integral_pullback_exterior_zero : Prop :=
  ∀ {k : ℕ} (U : Set (E (k+1))) (G : E (k+1) → E (k+1))
    (α : fieldValue (k+1) k), IsOpen U → Bornology.IsBounded U →
    (∀ x ∈ closure U, ContDiffAt ℝ ∞ G x) → smoothValue α →
    (∀ x ∈ frontier U, G x ∉ tsupport α) →
    integralValue U (pullbackValue G (exteriorValue α)) = 0

end Specs.FourVolumeAnalysis.AN17.Forms
