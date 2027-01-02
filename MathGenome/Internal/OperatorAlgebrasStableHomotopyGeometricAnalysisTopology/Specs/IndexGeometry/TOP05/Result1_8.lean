import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Quillen
import Mathlib.CategoryTheory.Localization.Equivalence

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace IndexGeometry.TOP05.OrthogonalComparison
open LevelSpec OrthogonalSpec StableModelSpec Sequential QuillenSpec
universe u

abbrev orthWeak := stable restriction.{u}
abbrev orthQ := orthWeak.{u}.Q

/-- Factor the two legs independently after replacing their common source.
This computes homotopy pushouts for arbitrary spans, including those with
one (cofiber) or both (suspension) outer objects zero. -/
def resolveLegs : Prop :=
  ∀ {A B : Seq.{u}} (f : A ⟶ B), cofibrant A →
    ∃ (T : Seq) (i : A ⟶ T) (p : T ⟶ B),
      cof seq i ∧ cofibrant T ∧ stableEquivalences p ∧ i ≫ p = f

/-- Preservation on cofibrant models. A span with cofibrant source and
cofibration legs is a cofibrant diagram, as is a discrete family of
cofibrant objects. We require preservation of the actual colimit cocones,
including the empty wedge, and of the weak comparisons between models. -/
def cofibrantColimits : Prop :=
  (∀ {A B C D : Seq.{u}} {i : A ⟶ B} {j : A ⟶ C} {g : B ⟶ D} {h : C ⟶ D},
    IsPushout i j g h → cofibrant A → cof seq i → cof seq j → cofibrant D) ∧
  (∀ {I : Type u} {F : Discrete I ⥤ Seq.{u}} (c : Cocone F), IsColimit c →
    (∀ i, cofibrant (F.obj i)) → cofibrant c.pt)

def preservesModels (L : Seq.{u} ⥤ OrthogonalSpectrum.{u}) : Prop :=
  (∀ X, cofibrant X → ∃ Z, Nonempty (IsInitial Z) ∧
    ∃ i : Z ⟶ L.obj X, cof orth i) ∧
  (∀ {A B : Seq} (i : A ⟶ B), cof seq i → cof orth (L.map i)) ∧
  (∀ {A B : Seq} (f : A ⟶ B), cofibrant A → cofibrant B →
    stableEquivalences f → orthWeak (L.map f)) ∧
  (∀ {A B C D : Seq} {i : A ⟶ B} {j : A ⟶ C} {g : B ⟶ D} {h : C ⟶ D},
    IsPushout i j g h → IsPushout (L.map i) (L.map j) (L.map g) (L.map h)) ∧
  (∀ (I : Type u), PreservesColimitsOfShape (Discrete I) L) ∧
  (∀ {Z : Seq}, IsInitial Z → Nonempty (IsInitial (L.obj Z)))

/-- The comparison map to underived prolongation is natural on all
spectra and invertible on cofibrant objects. Its source uses the same
equivalence whose inverse is induced by restriction. -/
def comparison : Prop :=
  ∃ (L : Seq.{u} ⥤ OrthogonalSpectrum.{u}) (a : L ⊣ restriction)
    (e : StableHomotopyCategory.{u} ≌ orthWeak.{u}.Localization)
    (R : Seq ⥤ Seq) (p : R ⟶ 𝟭 _),
    (∀ X, (L.obj X).val = prolongation X) ∧
    (∀ K : Spaces.Objects.{u}, ∃ h : IsSpectrum (free 0 K),
      Nonempty (L.obj (suspensionSpectrumOf K) ≅ ⟨free 0 K,h⟩) ∧
      Nonempty (suspensionSpectrumOf K ≅ restrict ⟨free 0 K,h⟩) ∧
      IsIso (a.unit.app (suspensionSpectrumOf K))) ∧
    Nonempty (orthQ ⋙ e.inverse ≅ restriction ⋙ localizeSpectrum) ∧
    (∀ X, cofibrant (R.obj X) ∧ stableEquivalences (p.app X)) ∧
    Nonempty (localizeSpectrum ⋙ e.functor ≅ R ⋙ L ⋙ orthQ) ∧
    (∀ X, cofibrant X → IsIso (orthQ.map (L.map (p.app X)))) ∧
    resolveLegs.{u} ∧ cofibrantColimits.{u} ∧ preservesModels L

end IndexGeometry.TOP05.OrthogonalComparison
