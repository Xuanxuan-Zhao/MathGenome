import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.WeakPlane

open MeasureTheory
namespace FourVolumeAnalysis.AN04.Expected

def ae_eq_iff_planePairing : Prop :=
  ∀ {U : Set ℂ} {f g : ℂ → ℂ}, IsOpen U → LocallyL2On U f → LocallyL2On U g →
    (f =ᵐ[volume.restrict U] g ↔ EqOnPlaneTests U (planePairing U f) (planePairing U g))

def weakPartials_unique : Prop :=
  ∀ {U : Set ℂ} {f g p q r s : ℂ → ℂ}, HasWeakPartialsL2 U f p q →
    HasWeakPartialsL2 U g r s → f =ᵐ[volume.restrict U] g →
    p =ᵐ[volume.restrict U] r ∧ q =ᵐ[volume.restrict U] s

def weakFields_congr : Prop :=
  ∀ {U : Set ℂ} {p q r s : ℂ → ℂ}, p =ᵐ[volume.restrict U] r → q =ᵐ[volume.restrict U] s →
    weakDifferential p q =ᵐ[volume.restrict U] weakDifferential r s ∧
    weakJacobian p q =ᵐ[volume.restrict U] weakJacobian r s ∧
    weakWirtinger p q =ᵐ[volume.restrict U] weakWirtinger r s ∧
    weakDbar p q =ᵐ[volume.restrict U] weakDbar r s

end FourVolumeAnalysis.AN04.Expected
