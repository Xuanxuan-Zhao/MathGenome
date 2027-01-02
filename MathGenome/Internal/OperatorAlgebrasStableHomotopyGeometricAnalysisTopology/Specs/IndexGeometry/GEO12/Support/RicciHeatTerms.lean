import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciBounds

namespace IndexGeometry.GEO12.RicciWiring
open Geometry RicciBounds Function

def heatTermsSpec : Prop :=
  ∀ m : ℕ, ∃ Q : List (Term (m+1)), ∀ {M : Manifold} (g : RiemannianMetric M)
    (x : M) (p : Tangent M x) (v : Slots x (4+m)),
    (Q.map fun q => q.eval g x (Fin.cons p v)).sum =
    traceMetric g x (fun a b =>
      -(∑ i : Fin (4+(m+1)), traceMetric g x fun r s =>
        jet g 0 x ![p,a,(Fin.cons b v : Slots x (4+(m+1))) i,s] *
        jet g (m+1) x (update (Fin.cons b v) i r)) -
      ∑ i : Fin (4+m), traceMetric g x fun r s =>
        jet g 1 x ![a,p,b,v i,s] * jet g m x (update v i r) +
        jet g 0 x ![p,b,v i,s] * jet g (m+1) x (Fin.cons a (update v i r)))

end IndexGeometry.GEO12.RicciWiring
