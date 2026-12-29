import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Cohomology
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.Algebra.Homology.ShortComplex.Ab

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05.Godement

abbrev atPoint {X : TopCat.{u}} (x : X) : AbSheaf X ⥤ AddCommGrpCat.{u} :=
  TopCat.Sheaf.forget _ X ⋙ TopCat.Presheaf.stalkFunctor _ x

abbrev onOpen {X : TopCat.{u}} (U : Opens X) : AbSheaf X ⥤ AddCommGrpCat.{u} :=
  TopCat.Sheaf.forget _ X ⋙ (evaluation _ _).obj (op U)

instance {X : TopCat.{u}} (U : Opens X) : (onOpen U).Additive := ⟨by intros; rfl⟩

def stalkShort {X : TopCat.{u}} (S : ShortComplex (AbSheaf X)) : Prop :=
  ∀ x : X, (S.map (atPoint x)).ShortExact

def augmentedType : Prop :=
  ∀ {X : TopCat.{u}} (A : AbSheaf X),
    Mono ((germs X).app A) ∧
    (∃ w : (germs X).app A ≫ ((complex X).obj A).d 0 1 = 0,
      (ShortComplex.mk _ _ w).Exact) ∧
    ∀ n : ℕ, (((complex X).obj A).sc' n (n+1) (n+2)).Exact

def degreewiseType : Prop :=
  ∀ {X : TopCat.{u}} (S : ShortComplex (AbSheaf X)), stalkShort S →
    ∀ (n : ℕ) (U : Opens X),
      (S.map (term (germs X) n)).ShortExact ∧
      (S.map (term (germs X) n ⋙ onOpen U)).ShortExact

def zeroIsoType : Prop :=
  ∀ X : TopCat.{u}, Nonempty (globalSections X ≅ H X 0)

def longExactType : Prop :=
  ∀ {X : TopCat.{u}} (S : ShortComplex (AbSheaf X)), stalkShort S →
    ∃ h : (S.map (cochains X)).ShortExact,
      Mono ((H X 0).map S.f) ∧
      ∀ q : ℕ, (S.map (H X q)).Exact ∧
        Function.Exact ((H X q).map S.g) (h.δ q (q+1) rfl) ∧
        Function.Exact (h.δ q (q+1) rfl) ((H X (q+1)).map S.f)

end FourVolumes.AN05.Godement
