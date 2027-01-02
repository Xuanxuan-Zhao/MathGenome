import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedThomRealization

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.OrientedThomPlaneSectionSpec
open Cohomology JointTopology.Bundles ThomLevels
open ThomSpectra OrientedBasisSpec ThomHomologySpec OrientedCapLayersSpec OrthogonalSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

def splitting : Prop :=
  ∀ [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
    [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
    [D.Braided] (B : Presentation) (G : Grading) (W : MU B) (T : Charts B G W),
    B.coherent → ∀ (_S : StageSystem T) (t : Tables W.A) e g,
    fiberClass W.A W.R W.coord t e g → ∀ X : IncidenceSpec.FinCW.{0},
    let K := Spaces.plus (TopCat.of X.X)
    let J := Spaces.plus (TopCat.of (LineSpaces.CP × X.X))
    IsObject K → IsObject J → IsObject (suspension (suspension K)) →
    ∀ q, quotientChart e K q → ∀ (j : ℕ) (P : OrientedBasisSpec.Free (2*j) J)
      (R : OrientedBasisSpec.Free (2*j) (suspension (suspension K))) (b : P.F ⟶ R.F),
      (∀ p x, (show Map _ _ from b.hom).level (2*j) (P.gen (.inl (p,x))) =
        R.gen (q (p,.inl x))) →
      ∃ s : D.obj R.F ⟶ D.obj P.F, s ≫ D.map b = 𝟙 _

end IndexGeometry.TOP05.OrientedThomPlaneSectionSpec
