import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HigherImageBaseChangeMap
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Specs.SchemeFoundations.PointwiseCohomologyBaseChange

open DerivedSchemeSections (higherDirectImageValue)
open HigherImageBaseChangeMap (spectrumSections comparisonValueOnSquare)

noncomputable section

/-- Flatness of the coefficient over the base, on the local rings at the points. -/
def FlatOver {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) : Prop :=
  ∀ x : X, Module.Flat (S.presheaf.stalk (f x))
    ((ModuleCat.restrictScalars (f.stalkMap x).hom).obj (HigherImageBaseChangeMap.moduleAtPoint x F))

/-- The canonical residue comparison in the coordinates of the spectrum of
the residue field. The canonical source and target identifications with
stalk tensor and fibre cohomology are given by residue-field normalization. -/
def fiberComparison {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (s : S) (i : ℕ) :=
  (spectrumSections (S.residueField s)).map
    (comparisonValueOnSquare (IsPullback.of_hasPullback f (S.fromSpecResidueField s)) i F)

/-- The comparison in the preceding degree, with the zero comparison in degree minus one. -/
def previousComparisonSurjective {X S : Scheme.{u}}
    (f : X ⟶ S) (F : X.Modules) (s : S) : ℕ → Prop
  | 0 => True
  | i + 1 => Function.Surjective (fiberComparison f F s i)

/-- A finite free trivialization on some open containing the given point. -/
def FreeNear {S : Scheme.{u}} (M : S.Modules) (s : S) : Prop :=
  ∃ (U : S.Opens) (_ : s ∈ U) (n : ℕ),
    Nonempty (M.restrict U.ι ≅ SheafOfModules.free
      (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin n)))

/-- The canonical comparison on the ordinary pullback of the family to an open. -/
def BaseChangeOn {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules)
    (i : ℕ) (U : S.Opens) : Prop :=
  let XU := pullback f U.ι
  let p : XU ⟶ U.toScheme := pullback.snd f U.ι
  let FU := (Scheme.Modules.pullback (pullback.fst f U.ι)).obj F
  ∀ {T XT : Scheme.{u}} {g : T ⟶ U.toScheme} {a : XT ⟶ XU} {b : XT ⟶ T},
    (h : IsPullback a b p g) → IsIso (comparisonValueOnSquare h i FU)

/-- Pointwise cohomology and base change for a proper morphism. -/
def criterionType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S]
    (F : X.Modules), CoherentModules.IsCoherent F → FlatOver f F →
    ∀ (s : S) (i : ℕ), Function.Surjective (fiberComparison f F s i) →
      (∃ U : S.Opens, s ∈ U ∧ BaseChangeOn f F i U) ∧
      (FreeNear ((higherDirectImageValue f i).obj F) s ↔
        previousComparisonSurjective f F s i)

/-- In degree zero, surjectivity gives a neighbourhood of finite freeness. -/
def degreeZeroType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S]
    (F : X.Modules), CoherentModules.IsCoherent F → FlatOver f F →
    ∀ (s : S), Function.Surjective (fiberComparison f F s 0) →
      FreeNear ((higherDirectImageValue f 0).obj F) s

end

end Specs.SchemeFoundations.PointwiseCohomologyBaseChange
