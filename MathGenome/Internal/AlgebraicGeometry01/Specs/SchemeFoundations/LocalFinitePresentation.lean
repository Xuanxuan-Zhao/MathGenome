import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory

universe u v w

namespace Specs.SchemeFoundations

def finitePresentationType : Type (u + 1) :=
  ∀ {X S : Scheme.{u}}, (X ⟶ S) → Prop

def finitePresentationValue : finitePresentationType.{u} :=
  fun f => LocallyOfFinitePresentation f ∧ QuasiCompact f ∧ QuasiSeparated f

def locallyOfFinitePresentationIffAffineCharts : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S),
    LocallyOfFinitePresentation f ↔
      ∀ {V : S.Opens} (_ : IsAffineOpen V) {U : X.Opens} (_ : IsAffineOpen U)
        (h : U ≤ f ⁻¹ᵁ V), (f.appLE V U h).hom.FinitePresentation

def locallyOfFinitePresentationIffAffineCovers : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (𝒱 : S.OpenCover.{v}) [∀ i, IsAffine (𝒱.X i)]
    (𝒰 : ∀ i, ((𝒱.pullback₁ f).X i).OpenCover.{w}) [∀ i j, IsAffine ((𝒰 i).X j)],
    LocallyOfFinitePresentation f ↔
      ∀ i j, ((𝒰 i).f j ≫ 𝒱.pullbackHom f i).appTop.hom.FinitePresentation

def locallyOfFinitePresentationComp : Prop :=
  ∀ {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S),
    LocallyOfFinitePresentation f → LocallyOfFinitePresentation g →
      LocallyOfFinitePresentation (f ≫ g)

def locallyOfFinitePresentationBaseChange : Prop :=
  ∀ {X S T P : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : P ⟶ X} {q : P ⟶ T},
    IsPullback p q f g → LocallyOfFinitePresentation f → LocallyOfFinitePresentation q

def locallyOfFinitePresentationIffLocallyOfFiniteType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S],
    LocallyOfFinitePresentation f ↔ LocallyOfFiniteType f

def locallyOfFinitePresentationOfFiniteType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S],
    LocallyOfFiniteType f → QuasiCompact f → LocallyOfFinitePresentation f

end Specs.SchemeFoundations
