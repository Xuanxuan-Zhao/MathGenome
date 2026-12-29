import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Sheaves
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

open CategoryTheory CategoryTheory.Limits
universe u
namespace FourVolumes.AN05

def coherentExactType : Prop :=
  ∀ {X : TopCat.{u}} {R : Rings X} (S : ShortComplex (Modules R)), S.ShortExact →
    (coherent S.X₁ → coherent S.X₂ → coherent S.X₃) ∧
    (coherent S.X₂ → coherent S.X₃ → coherent S.X₁) ∧
    (coherent S.X₁ → coherent S.X₃ → coherent S.X₂)

def coherentMorphismType : Prop :=
  ∀ {X : TopCat.{u}} {R : Rings X} {F G : Modules R} (f : F ⟶ G),
    coherent F → coherent G →
    coherent (modKernel f) ∧ coherent (modImage f) ∧ coherent (modCokernel f)

def coherentPresentationType : Prop :=
  ∀ {X : TopCat.{u}} {R : Rings X} (F : Modules R),
    coherent (SheafOfModules.unit R) → finitelyPresented F → coherent F

def coherentQuotientType : Prop :=
  ∀ {X : TopCat.{u}} {R Q : Rings X} {J : Modules R}
    (i : J ⟶ SheafOfModules.unit R) (q : R ⟶ Q),
    coherent (SheafOfModules.unit R) → locallyFG J → ringQuotient J i q →
    coherent (SheafOfModules.unit Q)

end FourVolumes.AN05
