import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CycleDefs
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch08.SphereResidueSum

namespace Specs.FourVolumeAnalysis.AN04.C02_03
open _root_.D12Complex _root_.D12Complex.SphereResidueSum

/-- The sum over A is restricted to precisely its points of nonzero index. -/
def cycleResidueFormula : Prop :=
  ∀ (Ω A : Set ℂ) (f : ℂ → ℂ) (Γ : IntegralCycle),
    IsOpen Ω → A ⊆ Ω → IsClosed ((Subtype.val : Ω → ℂ) ⁻¹' A) →
    IsDiscrete A → HolomorphicOn (Ω \ A) f → Γ.trace ⊆ Ω \ A →
    (∀ b, b ∉ Ω → Γ.index b = 0) →
    ∃ s : Finset ℂ,
      (∀ a, a ∈ s ↔ a ∈ A ∧ Γ.index a ≠ 0) ∧
      (∀ a ∈ A, a ∉ s → Γ.index a * Residue.residue f a = 0) ∧
      (2 * Real.pi * Complex.I : ℂ)⁻¹ * Γ.integral f =
        ∑ a ∈ s, Γ.index a * Residue.residue f a

/-- The pole set and residues use both charts, including infinity. -/
def sphereResidueSum : Prop :=
  ∀ f : ℂ → ℂ, MeromorphicDifferential f →
    ∃ s : Finset RiemannSphere,
      (∀ p, p ∈ s ↔ p ∈ poleSet f) ∧
      (∀ p, p ∉ s → residueOnSphere f p = 0) ∧
      ∑ p ∈ s, residueOnSphere f p = 0

end Specs.FourVolumeAnalysis.AN04.C02_03
