import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciBounds

namespace IndexGeometry.GEO12.RicciWiring
open Geometry RicciBounds Function

def rateTermsSpec : Prop :=
  ∀ m : ℕ, ∃ (Qc : List (Term (m+1))) (Qf : List (Term m)),
    ∀ {M : Manifold} (g : RiemannianMetric M) (x : M)
      (p : Tangent M x) (v : Slots x (4+m)),
    (Qc.map fun q => q.eval g x (Fin.cons p v)).sum =
      -(∑ i : Fin (4+m), traceMetric g x fun r s =>
        (-(traceMetric g x fun a b => jet g 1 x ![p,a,v i,s,b]) -
          traceMetric g x (fun a b => jet g 1 x ![a,v i,s,p,b])) *
        jet g m x (update v i r)) ∧
    (Qf.map fun q => q.eval g x v).sum =
      ∑ i : Fin (4+m), traceMetric g x fun r s =>
        ricci g x (v i) s * jet g m x (update v i r)

end IndexGeometry.GEO12.RicciWiring
