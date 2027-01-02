import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideMorse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DHandleBlock
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SQuadraticTrace

namespace IndexGeometry.TOP08.BirthCylinder
open JointTopology MorseData SideMorse QuadraticData
universe u

def fixedScaleType : Prop :=
  ∀ {d i q : ℕ} {C : Region.{u} d} (H : Height C) (p : C.W.X),
    i + q = d + 1 → HasIndex C.W.smooth H.h p i →
    ∀ (M : HandleBlock.LocalModel C.W.smooth H.h p i q) (t s A B : ℝ),
    0 < t → 0 < s →
    let l := H.h p - t^2
    let u := H.h p + t^2
    0 < A → A < l → l < u → u < B → B < 1 →
    (∀ x ∈ slab H.h A B, IsCritical C.W.smooth H.h x → x = p) →
    (∀ z ∈ block i q s, t • z ∈ M.e.target) →
    ∃ P : Piece H l u i q, P.size = s ∧
      (∀ z, P.inner z = M.e.symm (t • z.val)) ∧
      (∀ w, P.foot w = M.e.symm (t • QuadraticData.bottom s w)) ∧
      (∀ w, P.free w = M.e.symm (t • (QuadraticData.bottom s w).swap))

end IndexGeometry.TOP08.BirthCylinder
