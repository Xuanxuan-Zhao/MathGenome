import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedSum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleImmersion

namespace IndexGeometry.TOP08.OddSheetOrientationSpec
open Geometry FramedSumSpec IntersectionSpec

def statement : Prop :=
  ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
    (R : NormalMapSpec.Representative m A) [ConnectedSpace R.M] (b : R.M)
    {P : Space} (S : Sphere P), Odd P.dim →
    ∀ (h : P.dim + P.dim = R.M.dim) (a : Core S R b)
      (N : Fin P.dim → P → E R.M.dim), Framing a.lift N → Extends a N →
    ∀ (n : ℕ) (u : Fin n → P → R.M), MiddleSpec.Position P R.M u →
    ∀ i : Fin n, (∀ x, baseMap a.lift x = u i x) →
      ∃ s : Sheet S R b h, s.toCore = a

end IndexGeometry.TOP08.OddSheetOrientationSpec
