import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory

universe u v w

namespace SchemeFoundations

/-- A morphism of finite presentation is locally of finite presentation,
quasi-compact, and quasi-separated. -/
def FinitePresentation {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  LocallyOfFinitePresentation f ∧ QuasiCompact f ∧ QuasiSeparated f

/-- Local finite presentation is tested on every compatible pair of affine opens. -/
theorem locallyOfFinitePresentation_iff_affineCharts {X S : Scheme.{u}} (f : X ⟶ S) :
    LocallyOfFinitePresentation f ↔
      ∀ {V : S.Opens} (_ : IsAffineOpen V) {U : X.Opens} (_ : IsAffineOpen U)
        (h : U ≤ f ⁻¹ᵁ V), (f.appLE V U h).hom.FinitePresentation :=
  locallyOfFinitePresentation_iff f

/-- For each affine open of the target cover, use an affine open cover of its inverse image. -/
theorem locallyOfFinitePresentation_iff_affineCovers {X S : Scheme.{u}} (f : X ⟶ S)
    (𝒱 : S.OpenCover.{v}) [∀ i, IsAffine (𝒱.X i)]
    (𝒰 : ∀ i, ((𝒱.pullback₁ f).X i).OpenCover.{w}) [h𝒰 : ∀ i j, IsAffine ((𝒰 i).X j)] :
    LocallyOfFinitePresentation f ↔
      ∀ i j, ((𝒰 i).f j ≫ 𝒱.pullbackHom f i).appTop.hom.FinitePresentation := by
  have : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFinitePresentation)
  refine (IsZariskiLocalAtTarget.iff_of_openCover
    (P := @LocallyOfFinitePresentation) (f := f) 𝒱).trans ?_
  refine forall_congr' fun i => ?_
  have : ∀ j, IsAffine ((𝒰 i).X j) := h𝒰 i
  exact HasRingHomProperty.iff_of_source_openCover (P := @LocallyOfFinitePresentation)
    (f := 𝒱.pullbackHom f i) (𝒰 i)

theorem locallyOfFinitePresentation_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    (hf : LocallyOfFinitePresentation f) (hg : LocallyOfFinitePresentation g) :
    LocallyOfFinitePresentation (f ≫ g) :=
  MorphismProperty.comp_mem @LocallyOfFinitePresentation f g hf hg

theorem locallyOfFinitePresentation_baseChange {X S T P : Scheme.{u}} {f : X ⟶ S}
    {g : T ⟶ S} {p : P ⟶ X} {q : P ⟶ T} (h : IsPullback p q f g)
    (hf : LocallyOfFinitePresentation f) : LocallyOfFinitePresentation q :=
  MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) h hf

theorem locallyOfFinitePresentation_iff_locallyOfFiniteType {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian S] : LocallyOfFinitePresentation f ↔ LocallyOfFiniteType f :=
  LocallyOfFinitePresentation.iff_locallyOfFiniteType

theorem locallyOfFinitePresentation_of_finiteType {X S : Scheme.{u}} (f : X ⟶ S)
    [IsLocallyNoetherian S] (hf : LocallyOfFiniteType f) (_ : QuasiCompact f) :
    LocallyOfFinitePresentation f :=
  (locallyOfFinitePresentation_iff_locallyOfFiniteType f).mpr hf

end SchemeFoundations
