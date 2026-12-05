import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.VectorFieldLieBracket
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! The simultaneous-coordinate clause of GEO-06 C03.05. -/
namespace Specs.Geo06.SimultaneousCommutingCoordinates

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.VectorFieldData
  _root_.SmoothManifolds.LieBracketData

universe u

/-- Near a point of independence, the given fields are the first coordinate
fields of a single chart in the original maximal smooth atlas. Brackets may
vanish just on a neighborhood of the point. -/
def simultaneous_coordinatesType : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S),
    intrinsicBoundary S = ∅ →
    ∀ (b : SmoothField B → SmoothField B → SmoothField B), BracketOperation b →
    ∀ (X : Fin k → SmoothField B) (p : M),
    LinearIndependent ℝ (fun i => (X i).val p) →
    (∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      Pairwise (fun i j => ∀ q ∈ U, (b (X i) (X j)).val q = 0)) →
    ∃ (hk : k ≤ n) (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val),
      p ∈ e.source ∧ ∀ q (hq : q ∈ e.source) (i : Fin k),
        B.fiberCoordinates.equiv e he q hq ((X i).val q) =
          Pi.single (Fin.castLE hk i) 1

end Specs.Geo06.SimultaneousCommutingCoordinates
