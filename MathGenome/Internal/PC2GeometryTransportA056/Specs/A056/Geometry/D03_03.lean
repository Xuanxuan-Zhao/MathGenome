import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLines
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace A056.D03_03Spec

def szemerediTrotter : Prop :=
  ∀ (P : Finset (E 2)) (L : Finset PlanarLine),
    (incidenceCount P L : ℝ) ≤ (L.card : ℝ) + 4 * P.card +
      (32 : ℝ) ^ (1 / 3 : ℝ) * (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)

end A056.D03_03Spec
