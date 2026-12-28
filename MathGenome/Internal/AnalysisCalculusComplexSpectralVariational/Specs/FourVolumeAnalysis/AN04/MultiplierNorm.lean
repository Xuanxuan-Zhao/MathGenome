import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.FourierPlane

open MeasureTheory
open scoped ComplexConjugate

namespace FourVolumeAnalysis.AN04.Expected

/-- Every choice of the symbol at the origin characterizes the same operator. -/
def beurling_fourier_iff : Prop :=
  ∀ (m : ℂ → ℂ), (∀ ξ, ξ ≠ 0 → m ξ = conj ξ / ξ) →
    ∀ h g : PlaneL2, g = beurling h ↔
      (⇑(planeFourier g) =ᵐ[volume] fun ξ => m ξ * planeFourier h ξ)

def beurling_add : Prop :=
  ∀ h k : PlaneL2, beurling (h + k) = beurling h + beurling k

def beurling_smul : Prop :=
  ∀ (c : ℂ) (h : PlaneL2), beurling (c • h) = c • beurling h

def norm_beurling : Prop :=
  ∀ h : PlaneL2, ‖beurling h‖ = ‖h‖

def memPlaneH2_beurling : Prop :=
  ∀ h : PlaneL2, MemPlaneH2 (beurling h) ↔ MemPlaneH2 h

def planeH2Norm_beurling : Prop :=
  ∀ h : PlaneL2, planeH2Norm (beurling h) = planeH2Norm h

end FourVolumeAnalysis.AN04.Expected
