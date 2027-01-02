import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedCapLayers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomWords

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.OrientedThomBasisSpec
open ThomSpectra OrthogonalSpec ThomHomologySpec OrientedBasisSpec OrientedCapLayersSpec OrientedThomWordsSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def calculation : Prop :=
  ∀ [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
    [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
    [D.Braided] (B : Presentation) (G : Grading) (W : MU B) (T : Charts B G W),
    B.coherent → ∀ (E : H) (r : MonObj E), (β_ E E).hom ≫ r.mul = r.mul →
    ∀ x, Normalized T r x → ∀ (S : StageSystem T) (b : ∀ i, pi G (E ⊗ X T) (d i)),
    Supported S b → DualPowers T r x b → (∀ n, BasisAt (G := G) r d (X T) b n) →
    let g := fun j : ℕ => lower T (reduce T ≫ W.a 1) (j+1) (b (j+2))
    ∀ z, Words (G := G) r W g z → ∀ n : ℤ, BasisAt (G := G) r degree W.M z n

end IndexGeometry.TOP05.OrientedThomBasisSpec
