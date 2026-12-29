import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Hull

open Filter Topology
namespace FourVolumes.AN05.Expected

def nonextension : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)}, IsHolomorphicallyConvex D → (frontier D).Nonempty →
    ∃ f : Cn n → ℂ, HolomorphicOn f D ∧
      ∀ (a : Cn n) (r : ℝ), 0 < r → (euclideanBall a r ∩ frontier D).Nonempty →
        ∀ z ∈ euclideanBall a r ∩ D,
          (∃ b ∈ euclideanBall a r ∩ frontier D, ∃ u : ℕ → Cn n,
            (∀ i, u i ∈ connectedComponentIn (euclideanBall a r ∩ D) z) ∧
            Tendsto u atTop (𝓝 b) ∧ Tendsto (fun i => ‖f (u i)‖) atTop atTop) ∧
          ∀ g : Cn n → ℂ, HolomorphicOn g (euclideanBall a r) →
            ¬ Set.EqOn f g (connectedComponentIn (euclideanBall a r ∩ D) z)

def convexImpliesDomainOfHolomorphy : Prop :=
  ∀ {n : ℕ} {D : Set (Cn n)}, IsHolomorphicallyConvex D → IsDomainOfHolomorphy D

end FourVolumes.AN05.Expected
