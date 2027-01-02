import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MiddleImmersion

open scoped unitInterval
namespace IndexGeometry.TOP08.MiddleDiskFramesSpec
open MiddleSpec NormalMapSpec

def diskFrames : Prop :=
  ∀ {k : ℕ}, 3 ≤ k → ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    (R : Representative (2*k) A) (S : Sphere k) (F : Family R S.P),
    (∀ x y, F.disk (0,x) = F.disk (0,y)) →
    (∃ r, Nonempty (Triv R F r (fun _ _ => True)))

def familyFrames : Prop :=
  ∀ {k : ℕ}, 3 ≤ k → ∀ {X : TopCat.{0}} {A : NormalSpec.Oriented X}
    (R : Representative (2*k) A) (S : Sphere k) (F : Family R (I × S.P)),
    (∀ t x y, F.disk (0,t,x) = F.disk (0,t,y)) →
    (∃ r, Nonempty (Triv R F r (fun x y => x.1 = y.1)))

end IndexGeometry.TOP08.MiddleDiskFramesSpec
