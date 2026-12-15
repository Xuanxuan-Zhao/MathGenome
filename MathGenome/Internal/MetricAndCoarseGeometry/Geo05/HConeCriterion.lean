import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HTreeCones
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSublinearSlim
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HBoundedSlim

open Filter

namespace Geo05

universe u

/-- Hyperbolicity is equivalent to the real-tree property of all asymptotic
cones, including cones with moving basepoints. -/
theorem hyperbolic_iff_all_cones_realTree {X : Type u} [MetricSpace X] [Nonempty X]
    (hgeo : Geodesic X) :
    Hyperbolic X ↔
      ∀ (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (o : ℕ → X) (r : ℕ → ℝ)
        (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop),
        IsRealTree (Cone ω X o r hω hr hrInf) := by
  constructor
  · intro hX ω hω o r hr hrInf
    exact isRealTree_cone_of_hyperbolic hX o r ω hω hr hrInf
  · intro htree
    have hlimit := tendsto_slimnessFunction_div_atTop_zero X hgeo htree
    exact (hyperbolic_iff_bddAbove_slimnessFunction hgeo).mpr
      (bddAbove_slimnessFunction_of_tendsto_div hgeo hlimit)

end Geo05
