import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.FourierWeak

noncomputable section
open MeasureTheory
namespace FourVolumeAnalysis.AN04

structure PlaneH2 where
  val : PlaneL2
  property : MemPlaneH2 val

/-- All weak real derivatives, with one field for the mixed multi-index. -/
def PlaneJet2 (h x y xx xy yy : PlaneL2) : Prop :=
  HasWeakPartialsL2 Set.univ h x y ∧
  HasWeakPartialsL2 Set.univ x xx xy ∧
  HasWeakPartialsL2 Set.univ y xy yy

namespace Expected

def h2Complete : Prop :=
  ∃ m : MetricSpace PlaneH2, letI := m
    CompleteSpace PlaneH2 ∧
    (∀ h k : PlaneH2, dist h k = planeH2Norm (h.val - k.val)) ∧
    ∃ e : PlaneH2 ≃ᵢ PlaneL2,
      (∀ h, ⇑(e h) =ᵐ[volume] weightedFourier h.val) ∧
      (∀ g, ∀ᵐ ξ : ℂ ∂volume,
        planeFourier (e.symm g).val ξ = g ξ / ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ))

def h2Iff : Prop :=
  ∀ h : PlaneL2, MemPlaneH2 h ↔ ∃ x y xx xy yy, PlaneJet2 h x y xx xy yy

def h2Bounds : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ h x y xx xy yy, PlaneJet2 h x y xx xy yy →
    let s := ‖h‖ + ‖x‖ + ‖y‖ + ‖xx‖ + ‖xy‖ + ‖yy‖
    planeH2Norm h ≤ C * s ∧ s ≤ C * planeH2Norm h

end Expected
end FourVolumeAnalysis.AN04
