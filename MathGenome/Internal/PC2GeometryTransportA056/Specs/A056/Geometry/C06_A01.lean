import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHarmonics

namespace A056.Geometry.C06_A01Spec

/-- Inversion with ordinary sphere surface measure, at every unit vector. -/
def inversion : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ h : UnitSphere n → ℝ, SphereSmooth h → SphereEven h →
    ∃ g : UnitSphere n → ℝ, SphereSmooth g ∧ SphereEven g ∧
      ∀ u, h u = cosineTransform g u

end A056.Geometry.C06_A01Spec
