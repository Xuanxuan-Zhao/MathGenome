import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Basic.Real.Basic

/-! Statements for Lemma 3.6 of the compactly supported de Rham chapter. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Top03.DeRham.FilteredCohomology

universe u

abbrev RealCochainComplex := CochainComplex (ModuleCat.{u} ℝ) ℤ

/-- Cohomology in degree `q` of an integer-graded real cochain complex. -/
abbrev cohomologyFunctor (q : ℤ) : RealCochainComplex.{u} ⥤ ModuleCat.{u} ℝ :=
  HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) q

/-- The comparison induced on cohomology by the colimit cocone of the complexes. -/
abbrev cohomologyComparison {J : Type u} [Category.{u} J] (C : J ⥤ RealCochainComplex.{u}) (q : ℤ) :
    colimit (C ⋙ cohomologyFunctor q) ⟶ (cohomologyFunctor q).obj (colimit C) :=
  colimit.post C (cohomologyFunctor q)

namespace Spec

/-- In every degree the colimit cocone of complexes gives a colimit cocone of real modules. -/
def DegreewiseColimit : Prop :=
  ∀ {J : Type u} [Category.{u} J] (C : J ⥤ RealCochainComplex.{u}) (q : ℤ),
    PreservesColimit C (HomologicalComplex.eval _ (ComplexShape.up ℤ) q)

/-- On a stage, the comparison is the cohomology map of its canonical inclusion. -/
def CohomologyComparisonOnStage : Prop :=
  ∀ {J : Type u} [Category.{u} J] (C : J ⥤ RealCochainComplex.{u}) (q : ℤ) (j : J),
    colimit.ι (C ⋙ cohomologyFunctor q) j ≫ cohomologyComparison C q =
      (cohomologyFunctor q).map (colimit.ι C j)

/-- Filtered colimits commute with cohomology in every integer degree. -/
def CohomologyComparisonIsIso : Prop :=
  ∀ {J : Type u} [Category.{u} J] [IsFiltered J] (C : J ⥤ RealCochainComplex.{u}) (q : ℤ),
    IsIso (cohomologyComparison C q)

/-- The canonical comparison commutes with morphisms of systems. -/
def CohomologyComparisonNatural : Prop :=
  ∀ {J : Type u} [Category.{u} J] {C D : J ⥤ RealCochainComplex.{u}} (f : C ⟶ D) (q : ℤ),
    colimMap (Functor.whiskerRight f (cohomologyFunctor q)) ≫ cohomologyComparison D q =
      cohomologyComparison C q ≫ (cohomologyFunctor q).map (colimMap f)

/-- A compatible family of quasi-isomorphisms induces a quasi-isomorphism on colimits. -/
def ColimitQuasiIso : Prop :=
  ∀ {J : Type u} [Category.{u} J] [IsFiltered J] {C D : J ⥤ RealCochainComplex.{u}} (f : C ⟶ D),
    (∀ j : J, QuasiIso (f.app j)) → QuasiIso (colimMap f)

end Spec
end Top03.DeRham.FilteredCohomology
