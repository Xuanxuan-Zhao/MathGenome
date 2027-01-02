import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Theories
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Triangles

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
universe u
namespace IndexGeometry.TOP05.ExactSpec
open Sequential TheoriesSpec Cohomology TriangleSpec

abbrev space (X : CW.{u}) : Spaces.Objects.{u} := ⟨X.val, X.property.1⟩

abbrev induced {X Y : CW.{u}} (f : BasedMap X.val Y.val) :=
  localizeSpectrum.map (freeMap (X := space X) (Y := space Y) f)

def cohomological : Prop :=
  ∃ p : Preadditive StableHomotopyCategory.{u}, letI := p
    ∀ E : SequentialSpectrum.{u}, ∃ T : Cohomology.Theory.{u},
      ∃ e : ∀ j X, T.H j X ≃+ (localizeSpectrum.obj (suspensionSpectrumOf (space X)) ⟶ localizeSpectrum.obj (levelShift j E)),
        ∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
          e j X (T.pull j f a) = induced f ≫ e j Y a

def omega : Prop :=
  ∀ E : SequentialSpectrum.{u}, isOmegaSpectrum E → ∀ n : ℕ,
    ∃ e : ∀ X : CW.{u}, Spaces.Classes X.val (E.obj.stage n) ≃ reducedCohomology E n (space X),
      ∀ {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
        e X (CofiberSpec.pull f _ a) = induced f ≫ e Y a

def pushMap (P : Presentation.{u}) (E : SequentialSpectrum.{u}) (j : ℤ)
    {X Y : CW.{u}} (f : BasedMap X.val Y.val) :
    reducedHomology P E j (space X) ⟶ reducedHomology P E j (space Y) :=
  letI := P.derived
  let F := P.comparison.functor
  (TheoriesSpec.homotopy j).map
    ((MonoidalCategory.tensorLeft (F.obj (localizeSpectrum.obj E))).map (F.map (induced f)))

def homological : Prop :=
  hasPresentation.{u} ∧ ∀ (P : Presentation.{u}) (E : SequentialSpectrum.{u}),
    ∃ T : Homology.Theory.{u}, ∃ e : ∀ j X, T.H j X ≃+ reducedHomology P E j (space X),
      ∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
        e j Y (T.push j f a) = pushMap P E j f (e j X a)

end IndexGeometry.TOP05.ExactSpec
