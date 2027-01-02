import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Localization

noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
universe u
namespace IndexGeometry.TOP05.FiniteApproximationSpec
open TriangleSpec CompactSpec TelescopeSpec LocalizationSpec
open OrthogonalComparison ConvolutionSpec LevelSpec

variable [Preadditive H.{u}]

/-- Element criterion for the filtered colimit on all integer homotopy groups. -/
def Computes {I : Type u} [PartialOrder I] {D : I ⥤ H.{u}} (c : Cocone D) : Prop :=
  ∀ A : H, Sphere A →
    (∀ x : A ⟶ c.pt, ∃ i, ∃ y : A ⟶ D.obj i, y ≫ c.ι.app i = x) ∧
    ∀ i (y : A ⟶ D.obj i), y ≫ c.ι.app i = 0 →
      ∃ k, ∃ h : i ≤ k, y ≫ D.map (homOfLE h) = 0

/-- Includes the Hurewicz map given by the unit of MU. -/
def Detects {I : Type u} [PartialOrder I] {D : I ⥤ H.{u}} (c : Cocone D)
    (T : H ⥤ H) : Prop :=
  Computes (T.mapCocone c) ∧
  ∀ (η : 𝟭 H ⟶ T) (A : H), Sphere A → ∀ x : A ⟶ c.pt, x ≫ η.app c.pt = 0 →
    ∃ i, ∃ y : A ⟶ D.obj i, y ≫ c.ι.app i = x ∧ y ≫ η.app (D.obj i) = 0

/-- A projectively cofibrant diagram computes the homotopy colimit by its
ordinary colimit. The lifting test is against objectwise trivial fibrations. -/
def Projective [ModelCategory Sp.{u}] {I : Type u} [PartialOrder I]
    (F : I ⥤ Sp.{u}) : Prop :=
  ∀ {B C : I ⥤ Sp} (f : B ⟶ C), (∀ i, Fibration (f.app i) ∧ WeakEquivalence (f.app i)) →
    ∀ g : F ⟶ C, ∃ l : F ⟶ B, l ≫ f = g

/-- Localize a strict filtered homotopy colimit termwise. The point map is
also a localization, so this presents the colimit in p-local spectra. -/
def Presentation [ModelCategory Sp.{u}] (e : O.{u} ≌ H.{u})
    (S : Submonoid ℤ) {I : Type u} [PartialOrder I] {D : I ⥤ H.{u}} (c : Cocone D) : Prop :=
  ∃ (F : I ⥤ Sp) (s : Cocone F), Projective F ∧ Nonempty (IsColimit s) ∧
    (∀ i, IsCofibrant (F.obj i) ∧ Cell ((orthQ ⋙ e.functor).obj (F.obj i))) ∧
    ∃ (a : F ⋙ orthQ ⋙ e.functor ⟶ D) (b : (orthQ ⋙ e.functor).obj s.pt ⟶ c.pt),
      Inverts S b ∧ ∀ i, Inverts S (a.app i) ∧
        a.app i ≫ c.ι.app i = (orthQ ⋙ e.functor).map (s.ι.app i) ≫ b

def result : Prop :=
  ∀ [_p : Preadditive H.{u}]
    [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [MonoidalClosed Sp.{u}] [(cofibrantObjects Sp.{u}).IsMonoidal]
    (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B)),
    (∀ {A B C D : Sp.{u}} (i : A ⟶ B) (j : C ⟶ D),
      PushoutProductSpec.induced (d A C) (d B D) i j (i ⊗ₘ j)) →
    weakEquivalences Sp.{u} = orthWeak → cofibrations Sp.{u} = cof orth →
    ∀ [MonoidalCategory O.{u}] [(CofibrantObject.ι ⋙ orthQ.{u}).Monoidal]
      (e : O.{u} ≌ H.{u}),
      Nonempty (orthQ ⋙ e.functor ≅ OrthogonalSpec.restriction ⋙ L) →
      (∀ Z : O.{u}, (tensorLeft Z).IsLeftAdjoint) →
      ∀ (p : ℕ) (hp : p.Prime) (X : H), Local (away p hp) X →
      ∃ (I : Type u) (_ : PartialOrder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
        (D : I ⥤ H) (c : Cocone D), Nonempty (c.pt ≅ X) ∧
        Presentation e (away p hp) c ∧ Computes c ∧ ∀ Z, Detects c (smashBy e Z)
end IndexGeometry.TOP05.FiniteApproximationSpec
