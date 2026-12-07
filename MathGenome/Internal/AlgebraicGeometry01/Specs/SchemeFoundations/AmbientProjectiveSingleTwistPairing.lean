import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveTwistCohomology

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.ProjectiveTwistSheaves

noncomputable section

universe u

namespace Specs.SchemeFoundations.AmbientProjectiveSingleTwistPairing

attribute [local instance] HasDerivedCategory.standard

/-- Applying derived sections and the shifted trace induces a bijection for
each signed twist and each cohomological degree. -/
def SingleTwistPairing : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ)
    (M : ProjectiveComparison (CommRingCat.of k) n),
    let R := derivedBaseSectionsValue (Model M.p).hom ⊤ ⋙ DerivedCategory.Plus.ι
    let S := DerivedCategory.Plus.singleFunctor (P M.p).Modules 0
    let W := (S.obj (modelTwist M.p (traceDegree n)))⟦(n : ℤ)⟧
    let V := (DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)
    letI : R.CommShift ℤ := by dsimp [R, derivedBaseSectionsValue]; infer_instance
    ∀ (t : R.obj W ⟶ V) [IsIso t] (a r : ℤ),
      Function.Bijective
        (fun b : S.obj (modelTwist M.p a) ⟶ W⟦r⟧ =>
          R.map b ≫ (R.commShiftIso r).hom.app W ≫ (shiftFunctor _ r).map t)

end Specs.SchemeFoundations.AmbientProjectiveSingleTwistPairing
