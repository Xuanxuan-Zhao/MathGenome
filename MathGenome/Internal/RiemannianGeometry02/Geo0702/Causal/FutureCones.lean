import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.FutureCones
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ConeAlgebra
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.SmoothOrientation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TimeCharts

set_option autoImplicit false

namespace Geo0702.Causal.FutureCones

open Specs.Geo0702.Causal.FutureCones

universe u

theorem futureCones : FutureConesType.{u} := by
  intro n M _ S g o
  refine ⟨?_, SmoothOrientation.smoothFutureField o, ?_⟩
  · intro p
    refine ⟨?_, (ConeAlgebra.coneConvexity o p).1, ?_⟩
    · obtain ⟨e, _, _, _, hclosed, _⟩ := ConeAlgebra.adaptedCoordinates o p
      exact (hclosed 0).mpr (by simp)
    · intro x y hx hy
      exact ⟨ConeAlgebra.reverseCauchySchwarz o p x y hx hy,
        ConeAlgebra.reverseCauchySchwarzEquality o p x y hx hy⟩
  · intro h p
    obtain ⟨e, he, hp, hcompact, _, b, hb, hbound⟩ := TimeCharts.existsTimeChart o h p
    exact ⟨e, he, hp, hcompact, b, hb, hbound⟩

end Geo0702.Causal.FutureCones
