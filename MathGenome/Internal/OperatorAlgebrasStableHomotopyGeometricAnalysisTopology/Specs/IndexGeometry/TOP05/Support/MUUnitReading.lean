import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MUStableBlocks

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.MUUnitReadingSpec
open TheoriesSpec TowerSpec MUAdamsSpec OrthogonalSpec IndexGeometry.TOP05.Sequential ConvolutionSpec OrthogonalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def normalization : Prop :=
  ∀ (P : Presentation.{0}) (e : orthQ ≅ restriction ⋙ seq P) (S : SphereSystem P),
  letI := P.model
  letI := P.strict
  letI := P.sym
  letI := P.closedCof
  letI := P.derived
  letI := P.braiding
  letI := P.descent
  let U := 𝟙_ Sp.{0}
  let Y := restrict U
  let L := CofibrantObject.ι ⋙ orthQ.{0}
  ∃ ι : ∀ j, seq P ⋙ homotopy j ≅ stableGroupFunctor j,
    ∀ a : CubicalLoop 0 (Y.obj.stage 0), (∀ x, a x = P.s 0 ⟨OrthogonalSpec.unit 0⟩) →
    let u : Cube Y 0 0 := mapLoop (Y.obj.structureMap 1)
      (suspendLoop (mapLoop (Y.obj.structureMap 0) (suspendLoop a)))
    (homotopy 0).map (e.inv.app U) ((ι 0).inv.app Y (value u)) =
      (homotopy 0).map (S.zero.hom ≫ (Functor.Monoidal.εIso L).hom) (S.a 0)

end IndexGeometry.TOP05.MUUnitReadingSpec
