import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Models

open D12Complex D12Complex.Surfaces FourVolumeAnalysis.AN04
universe u
namespace Specs.FourVolumeAnalysis.AN04.D04_05

/-- A positive real maximum of the coordinate derivative modulus, witnessed
by a disk map fixing the prescribed normalization. -/
def extremal : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X] (S : RiemannSurface X) (a : X)
    (e : ComplexChart X), e ∈ maximalAtlas S.atlas → a ∈ e.val.source →
    ∀ f : X → ℂ, ScalarHolomorphic S f → (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) →
    deriv (f ∘ e.val.symm) (e.val a) ≠ 0 →
    ∃ F : X → ℂ, ScalarHolomorphic S F ∧ (∀ x, ‖F x‖ < 1) ∧ F a = 0 ∧
      (∀ b : ℂ, ‖b‖ < 1 → ∃ x, F x = b) ∧
      0 < ‖deriv (F ∘ e.val.symm) (e.val a)‖ ∧
      ∀ G : X → ℂ, ScalarHolomorphic S G → (∀ x, ‖G x‖ < 1) → G a = 0 →
        ‖deriv (G ∘ e.val.symm) (e.val a)‖ ≤ ‖deriv (F ∘ e.val.symm) (e.val a)‖

def diskModel : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    (S : RiemannSurface X) (f : X → ℂ), ScalarHolomorphic S f →
    (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) → (∃ x y, f x ≠ f y) →
    ∀ j : X → RiemannSphere, HolomorphicMap S sphere j → Function.Injective j →
      ∃ e, Biholomorphism S disk e

end Specs.FourVolumeAnalysis.AN04.D04_05
