import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GoodBallRestrictions

open TopologicalSpace Filter
namespace A056.Flat.Spec

def localCompactness : Prop :=
  ∀ {N : ℕ} {U : Opens (E N)} {m : ℤ} (S : ℕ → Current U m),
    (∀ i, IsLocallyIntegral (S i)) →
    GoodBallRestrictions.bounded S →
    GoodBallRestrictions.bounded (fun i => currentBoundary (S i)) →
    ∃ (φ : ℕ → ℕ) (T : Current U m), StrictMono φ ∧
      IsLocallyIntegral T ∧ currentWeaklyConverges atTop (S ∘ φ) T

end A056.Flat.Spec
