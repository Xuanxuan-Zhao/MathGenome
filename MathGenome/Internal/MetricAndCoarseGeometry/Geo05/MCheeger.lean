import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCheeger

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Geo05

universe u

/-- Real-valued Lipschitz functions with no fixed bound on their Lipschitz constants. -/
abbrev RealLipschitz (X : Type u) [MetricSpace X] :=
  Specs.Geo05.MCheeger.RealLipschitzValue X

/-- The pointwise slope, taking the value zero at isolated points. -/
noncomputable def lip {X : Type u} [MetricSpace X] (f : X → ℝ) (x : X) : ℝ≥0∞ :=
  limsup (fun y => ENNReal.ofReal (|f y - f x| / dist x y)) (𝓝[≠] x)

/-- The (L^2) class represented by a Lipschitz function on a compact metric space. -/
noncomputable def lipschitzToL2 {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (m : Measure X) [IsFiniteMeasure m]
    (f : RealLipschitz X) : Lp ℝ 2 m :=
  Specs.Geo05.MCheeger.lipschitzToL2Value m f

/-- The integral of the squared pointwise slope, with the Cheeger normalization. -/
noncomputable def lipschitzEnergy {X : Type u} [MetricSpace X] [MeasurableSpace X]
    (m : Measure X) (f : RealLipschitz X) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * ∫⁻ x, lip f.1 x ^ 2 ∂m

/-- The Cheeger energy on (L^2(m)), defined by relaxation through Lipschitz sequences. -/
noncomputable def cheegerEnergy {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m]
    (v : Lp ℝ 2 m) : ℝ≥0∞ :=
  ⨅ (f : ℕ → RealLipschitz X)
    (_ : Tendsto (fun n => lipschitzToL2 m (f n)) atTop (𝓝 v)),
    liminf (fun n => lipschitzEnergy m (f n)) atTop

/-- Quadraticity of the Cheeger energy on pairs of classes of finite energy. -/
noncomputable def CheegerQuadratic {X : Type u} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m] : Prop :=
  ∀ f g : Lp ℝ 2 m, cheegerEnergy m f < ⊤ → cheegerEnergy m g < ⊤ →
    cheegerEnergy m (f + g) + cheegerEnergy m (f - g) =
      2 * cheegerEnergy m f + 2 * cheegerEnergy m g

end Geo05
