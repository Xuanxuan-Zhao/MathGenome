import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Cone
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.MetricSpace.Isometry

open Filter
open scoped Topology

namespace Geo05.ConeNormedSpec

universe u

/-- The cone of a finite-dimensional real normed space is pointed-isometric to
the space. On every representative the image is the ultrafilter limit in the
coordinates centered at the moving basepoints and divided by the scales. -/
def coneNormed : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ω : Ultrafilter ℕ) (o : ℕ → V) (r : ℕ → ℝ)
    (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop),
    letI := ConeSpec.metricValue ω V o r hω hr hrInf
    ∃ e : ConeSpec.coneValue ω V o r hω hr hrInf ≃ᵢ V,
      e (ConeSpec.originValue ω o hω hr hrInf) = 0 ∧
      ∀ x : ConeSpec.sequenceValue V o r,
        Tendsto (fun i => (r i)⁻¹ • (x.val i - o i)) ω.toFilter
          (𝓝 (e (ConeSpec.mkValue ω hω hr hrInf x)))

end Geo05.ConeNormedSpec
