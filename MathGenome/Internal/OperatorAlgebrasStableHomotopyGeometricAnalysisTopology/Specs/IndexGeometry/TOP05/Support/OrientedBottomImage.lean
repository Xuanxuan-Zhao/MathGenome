import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedCapLayers

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open JointTopology.Bundles Projective
namespace IndexGeometry.TOP05.OrientedBottomImageSpec
open ThomSpectra ThomLevels OrthogonalSpec ThomHomologySpec OrientedBasisSpec OrientedCapLayersSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

def calculation : Prop :=
  ∀ [i : ModelCategory C] [j : MonoidalCategory C] [s : SymmetricCategory C]
    [a : (cofibrantObjects C).IsMonoidal] [b : MonoidalCategory H] [c : SymmetricCategory H]
    [e : D.Braided] {B : Presentation} {G : Grading} {W : MU B}
    (T : Charts B G W), B.coherent → ∀ (S : StageSystem T) (E : H) (r : MonObj E),
    (β_ E E).hom ≫ r.mul = r.mul → ∀ x, Normalized T r x → ∀ b, Supported S b → DualPowers T r x b →
    G.rep (d 0) _ (lower T (reduce T ≫ W.a 1) 0 (b 1)) =
      eqToHom (congrArg G.S (show d 0 = 0 by decide)) ≫
      G.zero.hom ≫ (λ_ (𝟙_ H)).inv ≫ (r.one ⊗ₘ W.m.one)

end IndexGeometry.TOP05.OrientedBottomImageSpec
