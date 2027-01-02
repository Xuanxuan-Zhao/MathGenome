import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Sequential
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableModels_SuspensionGeometry

noncomputable section
open CategoryTheory Topology JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
open scoped unitInterval
universe u
namespace IndexGeometry.TOP05.Shift
open Sequential SpaceBridge

/-- Both orders use the same parametrization, with no reversal in the swap. -/
def circleTensors : Prop :=
  ∃ q : C(I,circle.{u}), IsQuotientMap q ∧ (∀ t, q t = circle.point ↔ t = 0 ∨ t = 1) ∧
    (∀ s t, q s = q t → s = t ∨ q s = circle.point) ∧
    ∀ X : BasedSpace.{u}, IsCGWH X →
      ∃ (l : suspension X ≃ₜ smash circle X) (r : suspension X ≃ₜ smash X circle),
        l (suspension X).point = (smash circle X).point ∧
        r (suspension X).point = (smash X circle).point ∧
        ∀ t x, l (suspMk X t x) = smashPoint circle X (q t) x ∧
          r (suspMk X t x) = smashPoint X circle x (q t)

/-- t is the new structure coordinate, s is the tensor coordinate.
The homotopies encode the quarter turn exchanging them with one reflection. -/
def tensorCoordinates : Prop :=
  (∀ (E : SequentialSpectrum.{u}) (n : ℕ) (t s : I) (x : E.obj.stage n),
    ((suspensionFunctor.obj E).obj.structureMap n
      (suspMk _ t (suspMk _ s x)) =
        suspMk _ s (E.obj.structureMap n (suspMk _ t x))) ∧
    (suspensionShiftLevel E n (suspMk _ s x) =
      E.obj.structureMap n (suspMk _ (if n % 2 = 0 then s else unitInterval.symm s) x))) ∧
  Nonempty (SuspensionShiftCoherence.{u}) ∧
  ∀ (E : SequentialSpectrum.{u}) (n : ℕ), Nonempty (TensorTransitionHomotopy E n)

/-- The comparison is natural after inverting stable group isomorphisms.
The inverse is represented by inserting a point at level zero. -/
def comparison : Prop :=
  (∀ E : SequentialSpectrum.{u}, forwardShiftFunctor.obj E = forwardLevelShift E) ∧
  Nonempty ((suspensionFunctor.{u} ⋙ localizeSpectrum) ≅
    (forwardShiftFunctor ⋙ localizeSpectrum)) ∧
  ∃ (B : SequentialSpectrum.{u} ⥤ SequentialSpectrum.{u})
    (e : StableHomotopyCategory.{u} ≌ StableHomotopyCategory.{u}),
    (∀ E, (B.obj E).obj = backwardShift E.obj) ∧
    (∀ {E F} (f : E ⟶ F) n, HEq ((B.map f).hom.level (n+1)) (f.hom.level n)) ∧
    Nonempty ((forwardShiftFunctor ⋙ localizeSpectrum) ≅ localizeSpectrum ⋙ e.functor) ∧
    Nonempty ((suspensionFunctor ⋙ localizeSpectrum) ≅ localizeSpectrum ⋙ e.functor) ∧
    Nonempty ((B ⋙ localizeSpectrum) ≅ localizeSpectrum ⋙ e.inverse)

end IndexGeometry.TOP05.Shift
