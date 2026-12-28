import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Surfaces
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C01_06

open D12Complex.Surfaces Filter
universe u
namespace Specs.FourVolumeAnalysis.AN04

/-- Sequential compactness for disk-valued functions, with convergence of all
coordinate derivatives in every chart compatible with the given atlas. -/
def surfaceMontel_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (S : RiemannSurface X) (F : ℕ → X → ℂ),
    (∀ j, ScalarHolomorphic S (F j)) → (∀ j x, ‖F j x‖ < 1) →
    ∃ (φ : ℕ → ℕ) (f : X → ℂ), StrictMono φ ∧ ScalarHolomorphic S f ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ TendstoLocallyUniformly (fun j => F (φ j)) f atTop ∧
      ∀ e ∈ maximalAtlas S.atlas, ∀ k : ℕ,
        TendstoLocallyUniformlyOn (fun j => iteratedDeriv k (F (φ j) ∘ e.val.symm))
          (iteratedDeriv k (f ∘ e.val.symm)) atTop e.val.target

end Specs.FourVolumeAnalysis.AN04
