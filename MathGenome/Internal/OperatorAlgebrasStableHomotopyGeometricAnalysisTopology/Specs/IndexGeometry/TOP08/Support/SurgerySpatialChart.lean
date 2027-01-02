import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.RelativeFundamentalClass

namespace IndexGeometry.TOP08.Surgery.SpatialChart
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec NormalMapSpec NormalSpec
open P202Specs.RelativeFundamentalClass

def existsParamType : Prop :=
  ∀ {n : ℕ} {X : TopCat.{0}} {A : Oriented X} (R : Representative n A), 2 ≤ n →
    ∀ (x : Interior (bd R.M)) (b : Frame R.M x.val),
    ∃ g : C(V n, Interior (bd R.M)), Topology.IsOpenEmbedding g ∧ g 0 = x ∧
      let f := fun v => R.b.emb (g v).val
      ContDiffAt ℝ 1 f 0 ∧ Function.Injective (fderiv ℝ f 0) ∧
      ∀ i, fderiv ℝ f 0 (Pi.basisFun ℝ (Fin n) (Fin.cast R.dim i)) =
        derivative R.M R.b.emb x.val (b i)

end IndexGeometry.TOP08.Surgery.SpatialChart
