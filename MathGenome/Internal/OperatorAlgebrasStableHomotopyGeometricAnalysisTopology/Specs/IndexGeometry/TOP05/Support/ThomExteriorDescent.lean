import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomExteriorDerived

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open scoped OnePoint
namespace IndexGeometry.TOP05.ThomFunctor.Exterior
open BottSpaceSpec ThomFunctorSpec OrthogonalComparison OrthogonalSpec ConvolutionSpec
open Block ThomLevels
open JointTopology.Homotopy
variable {B : BU} (F : BottSystem B) (M : Realization B)
/-- Test for cofibrancy of a generator space in the based Serre model. -/
def liftsTrivial (K : Spaces.Objects.{0}) : Prop :=
  ∀ (X Y : Spaces.Objects.{0}) (p : BasedMap X.val Y.val),
    LevelSpec.serre p.hom → HPi.Spec.weakEquivalence p.hom →
    ∀ b : BasedMap K.val Y.val, ∃ l : BasedMap K.val X.val, p.comp l = b

def StableInputs (M : Realization B) (P : Base B) : Prop :=
  ∀ r, Presented P r → ∀ (h : IsCGWH (level P M.A r)) (K : Spaces.Objects.{0}),
    liftsTrivial K → ∀ a : BasedMap K.val (level P M.A r), HPi.Spec.weakEquivalence a.hom →
    ∃ f : Sequential.suspensionSpectrumOf K ⟶ Sequential.suspensionSpectrumOf ⟨level P M.A r,h⟩,
      Sequential.stableEquivalences f ∧ f.hom.level 0 = a

def exteriorDescentSpec : Prop :=
  ∀ {B : BU} (F : BottSystem B) (M : Realization B), M.Invariance →
    ∃ (D : DayModel) (C : ∀ P, Resolution M D P) (u : UnitType M D)
      (ext : ExtType F M D) (R : ThomRingSpec.Ring M.A),
      UnitFormula M D u ∧ Natural F M D ext ∧ ThomRingSpec.comparison R ∧
      ThomRingSpec.swapHomotopy R ∧
      ∀ P Q : Base B, (CompactSpace P.X ∨ ∃ r, Presented P r) →
        (CompactSpace Q.X ∨ ∃ s, Presented Q s) →
        StableInputs M P → StableInputs M Q → Geometric F M D C ext R P Q

end IndexGeometry.TOP05.ThomFunctor.Exterior
