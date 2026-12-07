import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHom
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteTwistPresentations

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.AmbientProjectiveTwistDevissage

open ProjectiveTwistSheaves (P Model modelTwist)
open ProjectiveTwistCohomology (ProjectiveComparison)
open DerivedSchemeSections (derivedBaseSectionsValue)
open DerivedSheafHom (BoundedComplex boundedQ)
open FiniteTwistPresentations (TwistSum)

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

abbrev RGamma {A : CommRingCat.{u}} {n : ℕ} (M : ProjectiveComparison A n) :
    DerivedCategory.Plus (P M.p).Modules ⥤ DerivedCategory (ModuleCat.{u} A) :=
  derivedBaseSectionsValue (Model M.p).hom ⊤ ⋙ DerivedCategory.Plus.ι

instance {A : CommRingCat.{u}} {n : ℕ} (M : ProjectiveComparison A n) :
    (RGamma M).CommShift ℤ := by
  unfold RGamma derivedBaseSectionsValue
  infer_instance

abbrev boundedToPlus (X : Scheme.{u}) :
    DerivedCategory.Bounded X.Modules ⥤ DerivedCategory.Plus X.Modules :=
  (DerivedCategory.TStructure.t.bounded).ιOfLE (fun _ h => h.1)

/-- Derived sections followed by the shifted trace. -/
def traceOnHom {A : CommRingCat.{u}} {n : ℕ} (M : ProjectiveComparison A n)
    {G W : DerivedCategory.Plus (P M.p).Modules} {V : DerivedCategory (ModuleCat.{u} A)}
    (t : (RGamma M).obj W ⟶ V) (r : ℤ) (b : G ⟶ W⟦r⟧) :
    (RGamma M).obj G ⟶ V⟦r⟧ :=
  (RGamma M).map b ≫ ((RGamma M).commShiftIso r).hom.app W ≫ (shiftFunctor _ r).map t

/-- The trace comparison on morphisms into all shifts of the receiving object. -/
def twistDevissageType : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ) (M : ProjectiveComparison (CommRingCat.of k) n)
    (W : DerivedCategory.Plus (P M.p).Modules) (V : DerivedCategory (ModuleCat.{u} (CommRingCat.of k)))
    (t : (RGamma M).obj W ⟶ V),
    (∀ (a r : ℤ), Function.Bijective
      (fun b : (DerivedCategory.Plus.singleFunctor (P M.p).Modules 0).obj
          (modelTwist M.p a) ⟶ W⟦r⟧ =>
        traceOnHom M t r b)) →
    ∀ (K : BoundedComplex (P M.p)),
      (∀ i : ℤ, ∃ (m : ℕ) (a : Fin m → ℤ), Nonempty (K.obj.X i ≅ TwistSum M.p a)) →
      ∀ r : ℤ, Function.Bijective
        (fun b : (boundedToPlus (P M.p)).obj ((boundedQ (P M.p)).obj K) ⟶ W⟦r⟧ =>
          traceOnHom M t r b)

end Specs.SchemeFoundations.AmbientProjectiveTwistDevissage
