import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulusPassage

namespace JointTopology.Bands.Annulus.Planar
open HandleData Set Topology Filter SmoothManifolds.ModelData
universe u

def Spanning {T : Body.{u} 2} (f : (Sphere 2 × unitInterval) ≃ₜ T.X)
    (a : unitInterval → Sphere 2 × unitInterval) : Prop :=
  Continuous a ∧ Function.Injective a ∧
  (∃ z₀ z₁ : Sphere 2, (∀ t : unitInterval, t.val ≤ 1/12 → a t = (z₀, t)) ∧
    (∀ t : unitInterval, 11/12 ≤ t.val → a t = (z₁, t))) ∧
  (∀ t : unitInterval, 1/12 ≤ t.val → t.val ≤ 11/12 →
    1/16 < (a t).2.val ∧ (a t).2.val < 15/16) ∧
  ∀ t : unitInterval, 0 < t.val → t.val < 1 →
    ∃ c ∈ T.smooth.smoothStructure.val, f (a t) ∈ c.source ∧
      ∃ (G : ℝ → Euclidean 2) (U : Set ℝ), IsOpen U ∧ t.val ∈ U ∧
        ContDiffOn ℝ (⊤ : ℕ∞) G U ∧
        (∀ᶠ s in 𝓝 t, G s.val = (c (f (a s))).val) ∧ deriv G t.val ≠ 0

def spanningArcType : Prop :=
  ∀ (T : Body.{u} 2) (f : (Sphere 2 × unitInterval) ≃ₜ T.X),
    Collared (T := T) f → ∃ a, Spanning (T := T) f a

end JointTopology.Bands.Annulus.Planar
