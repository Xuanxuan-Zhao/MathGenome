import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Surfaces

open D12Complex.Surfaces
universe u
namespace Specs.FourVolumeAnalysis.AN04

/-- A positive real maximum of the coordinate derivative modulus, witnessed
by a disk map fixing the prescribed normalization. -/
def surfaceExtremum_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (S : RiemannSurface X) (a : X)
    (e : ComplexChart X), e ∈ maximalAtlas S.atlas → a ∈ e.val.source →
    ∀ f : X → ℂ, ScalarHolomorphic S f → (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) →
    deriv (f ∘ e.val.symm) (e.val a) ≠ 0 →
    ∃ F : X → ℂ, ScalarHolomorphic S F ∧ (∀ x, ‖F x‖ < 1) ∧ F a = 0 ∧
      0 < ‖deriv (F ∘ e.val.symm) (e.val a)‖ ∧
      ∀ G : X → ℂ, ScalarHolomorphic S G → (∀ x, ‖G x‖ < 1) → G a = 0 →
        ‖deriv (G ∘ e.val.symm) (e.val a)‖ ≤ ‖deriv (F ∘ e.val.symm) (e.val a)‖

end Specs.FourVolumeAnalysis.AN04
