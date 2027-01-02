import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CobarCore

universe u
namespace IndexGeometry.TOP05.CobarLeibnizSpec
open TheoriesSpec AdamsSpec TowerSpec CobarSpec Multiplication Products

def leibniz : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {D : Resolution F F.U} {V : Data D}
    (I : Identification V) (J : Degrees P) (M : Layers V.cpl V.cpl V.cpl),
    Cobar.WordProduct.Realizes I J M →
    ∀ page : Product V.pages V.pages V.pages M 0, Leibniz page

end IndexGeometry.TOP05.CobarLeibnizSpec
