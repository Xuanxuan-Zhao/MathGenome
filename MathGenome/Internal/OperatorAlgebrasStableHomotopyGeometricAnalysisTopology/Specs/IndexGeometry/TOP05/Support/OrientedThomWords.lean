import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedBasis
noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open JointTopology.Bundles
open scoped DirectSum OnePoint Classical
namespace IndexGeometry.TOP05.OrientedThomWordsSpec
open ThomSpectra ThomLevels OrthogonalSpec ThomHomologySpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided]

open OrientedBasisSpec
variable {B : Presentation} {G : Grading} {E : H}

def Words (r : MonObj E) (W : MU B)
    (g : ∀ j : ℕ, pi G (E ⊗ W.M) (d (j+1)))
    (z : ∀ a : Exp, pi G (E ⊗ W.M) (degree a)) : Prop :=
    G.rep _ _ (z 0) = eqToHom (congrArg G.S (show degree 0 = 0 by simp [degree,d,weight])) ≫
      G.zero.hom ≫ (λ_ (𝟙_ H)).inv ≫ (r.one ⊗ₘ W.m.one) ∧
    (∀ j, HEq (z (Finsupp.single j 1)) (g j)) ∧
    ∀ a c, ∃ h : degree (a+c) = degree a + degree c,
      G.rep _ _ (z (a+c)) = eqToHom (congrArg G.S h) ≫ (G.add _ _).hom ≫
        (G.rep _ _ (z a) ⊗ₘ G.rep _ _ (z c)) ≫ tensorμ E W.M E W.M ≫ (r.mul ⊗ₘ W.m.mul)

end

open OrientedBasisSpec
def existence : Prop :=
  ∀ [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
    [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
    [D.Braided] (B : Presentation) (G : Grading) (W : MU B) (_ : Charts B G W), B.coherent →
    ∀ (E : H) (r : MonObj E), (β_ E E).hom ≫ r.mul = r.mul →
    ∀ g : ∀ j : ℕ, pi G (E ⊗ W.M) (d (j+1)), ∃ z, Words (G := G) r W g z

end IndexGeometry.TOP05.OrientedThomWordsSpec
