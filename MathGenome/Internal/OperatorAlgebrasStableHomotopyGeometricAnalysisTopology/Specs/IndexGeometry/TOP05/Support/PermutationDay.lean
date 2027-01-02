import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PermutationModels

open CategoryTheory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.PermutationDaySpec
open OrthogonalSpec ConvolutionSpec PermutationSpec
universe u

def transport : Prop :=
  ∀ (P : SimSpec.{u} ⥤ Sp.{u}) (adj : P ⊣ U)
    (A B C : SimSpec.{u}) (p : ProductMap A B C),
    cofibrant A → cofibrant B → cofibrant C → universalPair p →
    ∃ d : Day (P.obj A) (P.obj B) (P.obj C), ∀ q a b x y t,
      ev (A := (P.obj C).val.level (a+b))
        (((show Hom _ _ from adj.unit.app C).app (a+b)).app q (p.pair q a b x y)) t =
      d.p a b
        (ev (A := (P.obj A).val.level a) (((show Hom _ _ from adj.unit.app A).app a).app q x) t)
        (ev (A := (P.obj B).val.level b) (((show Hom _ _ from adj.unit.app B).app b).app q y) t)

end IndexGeometry.TOP05.PermutationDaySpec
