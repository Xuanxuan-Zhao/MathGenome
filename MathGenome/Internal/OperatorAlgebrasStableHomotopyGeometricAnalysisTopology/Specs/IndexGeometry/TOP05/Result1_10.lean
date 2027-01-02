import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_9
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BrownSpaces

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
universe u
namespace IndexGeometry.TOP05.BrownSpec
open Cohomology Sequential ExactSpec TriangleSpec

abbrev F (X : CW.{u}) := suspensionSpectrumOf (space X)
abbrev M (K : SequentialSpectrum.{u}) (j : ℤ) (X : CW.{u}) :=
  L.obj (F X) ⟶ L.obj (levelShift j K)

/-- Simultaneously shift source and target by dropping level zero.
The comparison is the one from localization, using equality of spectra
on the free source and on the shifted target. -/
structure ShiftData (K : SequentialSpectrum.{u}) where
  e : stableCategory.{u} ≌ stableCategory.{u}
  i : forwardShiftFunctor ⋙ L ≅ L ⋙ e.functor
  src : ∀ (X : CW.{u}) s, F (Susp X s) = forwardShiftFunctor.obj (F X)
  tgt : ∀ j, forwardShiftFunctor.obj (levelShift j K) = levelShift (j+1) K

def ShiftData.up {K : SequentialSpectrum.{u}} (d : ShiftData K)
    (j : ℤ) (X : CW.{u}) s (a : M K j X) : M K (j+1) (Susp X s) :=
  ((L.map (eqToHom (d.src X s)) ≫ d.i.hom.app (F X)) ≫ d.e.functor.map a) ≫
    (d.i.inv.app (levelShift j K) ≫ L.map (eqToHom (d.tgt j)))

def brown : Prop :=
  ∀ E : Theory.{u}, ∃ K : SequentialSpectrum.{u}, isOmegaSpectrum K ∧
    ∃ (d : ShiftData K) (p : Preadditive stableCategory.{u}), letI := p
      ∃ e : ∀ j X, E.H j X ≃+ M K j X,
        (∀ j {X Y : CW.{u}} (f : BasedMap X.val Y.val) a,
          e j X (E.pull j f a) = induced f ≫ e j Y a) ∧
        (∀ j X s a, e (j+1) (Susp X s) (E.shift j X s a) = d.up j X s (e j X a)) ∧
        ∀ j {A X C : CW.{u}} {f : BasedMap A.val X.val} (D : ConeModel f C) s a,
          e (j+1) C (boundary E.toGradedFunctor j D s a) =
            induced (X := C) (Y := Susp A s) ((collapse f).comp D.toCone) ≫
              d.up j A s (e j A a)

end IndexGeometry.TOP05.BrownSpec
