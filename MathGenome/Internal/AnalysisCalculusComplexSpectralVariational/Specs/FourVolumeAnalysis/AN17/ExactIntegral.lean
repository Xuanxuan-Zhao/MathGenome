import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Forms

noncomputable section
namespace Specs.FourVolumeAnalysis.AN17.Forms
open _root_.D04
open Specs.FourVolumeAnalysis.AN02.Forms (Alt)
open scoped ContDiff

def signedCoordinates : Prop :=
  ∀ k : ℕ, ∃ T : Alt (k+1) k ≃L[ℝ] (Fin (k+1) → ℝ),
    ∀ (a : Alt (k+1) k) j, T a j = signedCoeffValue (fun _ => a) j 0

def smooth_signed_iff : Prop :=
  ∀ {k : ℕ} (α : fieldValue (k+1) k), smoothValue α ↔
    ∀ j, ContDiff ℝ ∞ (signedCoeffValue α j)

def exterior_divergence : Prop :=
  ∀ {k : ℕ} (α : fieldValue (k+1) k) (x : E (k+1)), DifferentiableAt ℝ α x →
    topValue (exteriorValue α) x =
      ∑ j, fderiv ℝ (signedCoeffValue α j) x (standardBasis (k+1) j)

def integral_exterior_zero : Prop :=
  ∀ {k : ℕ} (U : Set (E (k+1))) (α : fieldValue (k+1) k), IsOpen U →
    ContDiffOn ℝ ∞ α U → ∀ K : Set (E (k+1)), IsCompact K → K ⊆ U →
    (∀ x ∈ U, x ∉ K → α x = 0) → integralValue U (exteriorValue α) = 0

end Specs.FourVolumeAnalysis.AN17.Forms
