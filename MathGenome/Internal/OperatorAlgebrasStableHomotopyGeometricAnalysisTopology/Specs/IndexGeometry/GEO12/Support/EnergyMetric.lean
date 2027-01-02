import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductCorners

noncomputable section
namespace IndexGeometry.GEO12.EnergyMetric.Spec
open CompactProduct LiftBundleGeometry

variable {K : CompactGroup} {F X M : Manifold} {P : Principal K X}
  {r : BaseAction K F} {Z : Associated P r M}
  {E : SmoothBundle X ℂ} {V : SmoothBundle F ℂ} {L : LinearAction r V}

def TensorMetricType := (C : Coeff Z E L) → E.Metric → V.Metric → C.total.Metric → Prop

def TensorMetric (C : Coeff Z E L) (g : E.Metric) (l : V.Metric)
    (h : C.total.Metric) : Prop :=
  ∀ i x (hx : x ∈ P.U i) y w w' u v u' v',
    Pure C i x hx y w u v → Pure C i x hx y w' u' v' →
    h.h (Z.enter i (x,y)) w w' = g.h x u u' * l.h y v v'

def tensorMetricSignature := ∀ {K : CompactGroup} {F X M : Manifold} {P : Principal K X}
  {r : BaseAction K F} {Z : Associated P r M}
  {E : SmoothBundle X ℂ} {V : SmoothBundle F ℂ} {L : LinearAction r V},
  TensorMetricType (Z := Z) (E := E) (L := L)

def metrics : Prop :=
  ∀ (d : BundleData) (c : Corners d), ProductCorners.Compatible c →
  ∃ (u : d.D.total.Metric) (v : c.fourth.total.Metric)
    (h : d.H.total.Metric) (k : d.W.total.Metric),
    TensorMetric d.D c.a.h c.b.h u ∧ TensorMetric c.fourth c.a.k c.b.k v ∧
    TensorMetric d.H c.a.k c.b.h h ∧ TensorMetric d.W c.a.h c.b.k k

end IndexGeometry.GEO12.EnergyMetric.Spec
