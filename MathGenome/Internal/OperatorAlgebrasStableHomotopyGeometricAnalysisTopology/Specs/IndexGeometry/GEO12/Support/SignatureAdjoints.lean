import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureComplex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureDensity

namespace IndexGeometry.GEO12.SignatureTrace.Expected
open DeRhamBundle Forms Operators

def scalar_adjoints : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (k : ℕ), 0 < k → M.dim = 4*k →
    ∀ (g : RiemannianMetric M) (o : Orientation M) (e : 2*k + 2*k = M.dim)
      (R : Realization M),
    ∃ A : R.complex.Adjoints, Nonempty (Sobolev.DensityMeasure A.density) ∧
      ∀ (i : Fin (M.dim+1)) (hi : i.val = 2*k) (s : (bundle M i.val).sections),
        R.complex.adjointBlock A (prev i) i s = 0 →
          ∃ v, StarPair g o (show i.val + i.val = M.dim by rw [hi]; exact e)
            (J M i.val s) v ∧ DeRham v 0

end IndexGeometry.GEO12.SignatureTrace.Expected
