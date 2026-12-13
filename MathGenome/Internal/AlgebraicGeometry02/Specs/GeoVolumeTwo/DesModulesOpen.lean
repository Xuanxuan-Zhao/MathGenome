import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesSites
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.QCoh

open AlgebraicGeometry CategoryTheory
universe u
noncomputable section
namespace GeoVolumeTwo.DesModulesOpen

abbrev modules := Scheme.Modules.pseudofunctor.{u}.comp Bicategory.Adj.forget₁

end GeoVolumeTwo.DesModulesOpen

namespace Specs.GeoVolumeTwo.DesModulesOpen
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.DesModulesOpen

def effective : Prop :=
  ∀ {S : Scheme.{u}} (V : S.OpenCover.{u}) (D : modules.DescentData V.f),
    (∀ i, IsQuasicoherent (D.obj i)) →
    ∃ M : S.Modules, IsQuasicoherent M ∧ Nonempty ((modules.toDescentData V.f).obj M ≅ D)

end Specs.GeoVolumeTwo.DesModulesOpen
