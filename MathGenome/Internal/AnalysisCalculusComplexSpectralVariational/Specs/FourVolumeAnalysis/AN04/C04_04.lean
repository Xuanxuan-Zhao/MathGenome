import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch12.Reflection
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch12.AnalyticArcs

open Set Metric D12Complex D12Complex.Reflection D12Complex.AnalyticArcs
namespace FourVolumeAnalysis.AN04.ReflectionSpec

def disk : Prop :=
  ∀ (a : ℂ) (r : ℝ) (f : ℂ → ℂ), a.im = 0 → 0 < r →
    HolomorphicOn (upper a r) f → ContinuousOn f (upperClosure a r) →
    (∀ z ∈ diameter a r, (f z).im = 0) →
    HolomorphicOn (ball a r) (extension f) ∧
    EqOn (extension f) f (upperClosure a r) ∧
    ∀ z ∈ ball a r, z.im < 0 → extension f z = star (f (star z))

/-- γ and ψ parametrize the physical chart neighborhoods X and Y.
η and κ flatten them. The target side condition is local to Y. -/
def arcs : Prop :=
  ∀ (s : Bool) (U X V Y Ω : Set ℂ) (γ η ψ κ f : ℂ → ℂ),
    BiholomorphicPair U X γ η → BiholomorphicPair V Y ψ κ →
    γ '' sideFor s U ⊆ Ω → HolomorphicOn Ω f →
    ContinuousOn f (γ '' closureFor s U) →
    MapsTo f (γ '' realTrace U) (ψ '' realTrace V) →
    ∀ a ∈ realTrace U, ∃ (W : Set ℂ) (F : ℂ → ℂ) (r : ℝ),
      ExtendsAcrossFor s U γ f a W F ∧
      0 < r ∧ ball a r ⊆ U ∧ MapsTo γ (ball a r) W ∧
      MapsTo (F ∘ γ) (ball a r) Y ∧
      (∀ z ∈ ball a r, (coordinate s z).im < 0 →
        κ (F (γ z)) = star (κ (f (γ (star z))))) ∧
      (∀ (t : Bool) (Ξ : Set ℂ) (g : ℂ → ℂ),
        BiholomorphicPair Ω Ξ f g → InjOn f (γ '' realTrace U) →
        (∀ x ∈ γ '' sideFor s U, f x ∈ Y → f x ∈ ψ '' sideFor t V) →
        deriv F (γ a) ≠ 0)

end FourVolumeAnalysis.AN04.ReflectionSpec
