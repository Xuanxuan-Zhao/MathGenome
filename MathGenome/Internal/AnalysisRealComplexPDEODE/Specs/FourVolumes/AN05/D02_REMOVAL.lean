import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Manifold

open Filter Topology Set
universe u
namespace FourVolumes.AN05.Expected

def removal : Prop :=
  ∀ {X : TopCat.{u}} (A : ComplexAtlas X) [ConnectedSpace X] {E : Set X},
    ManifoldAnalyticSubset A E → interior E = ∅ →
    IsConnected Eᶜ ∧
    ∀ f : X → ℂ, ManifoldHolomorphicOn A f Eᶜ →
      (∀ x ∈ E, ∃ M : ℝ, ∀ᶠ y in 𝓝[Eᶜ] x, ‖f y‖ ≤ M) →
      ∃! F : X → ℂ, ManifoldHolomorphicOn A F univ ∧ EqOn F f Eᶜ

end FourVolumes.AN05.Expected
