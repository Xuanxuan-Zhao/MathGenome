import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch16.MittagLeffler

namespace Specs.FourVolumeAnalysis.AN04

open _root_.D12Complex Specs.D12Complex.Ch16.MittagLeffler.Objects

/-- AN04-C05-02. The pole test and the description of the whole solution
set apply to every solution, including when some prescribed parts vanish. -/
def mittagLeffler_type : Prop :=
  ∀ (Ω A : Set ℂ), IsOpen Ω → LocallyFiniteIn Ω A → ∀ p : A → PrincipalPart,
    (∃ F : ℂ → RiemannSphere, IsSolution Ω A p F) ∧
    ∀ F : ℂ → RiemannSphere, IsSolution Ω A p F →
      (∀ a : A, F a = sphereInfty ↔ p a ≠ 0) ∧
      (∀ G : ℂ → RiemannSphere, IsSolution Ω A p G ↔
        ∃ h : ℂ → ℂ, HolomorphicOn Ω h ∧ Set.EqOn G (addHolomorphic F h) Ω)

end Specs.FourVolumeAnalysis.AN04
