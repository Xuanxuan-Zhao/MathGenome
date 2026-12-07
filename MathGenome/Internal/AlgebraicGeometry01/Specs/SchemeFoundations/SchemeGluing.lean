import Mathlib.AlgebraicGeometry.Gluing

/-! G01: gluing schemes along prescribed open subschemes. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace Specs.SchemeFoundations.SchemeGluing

/-- The transition from the triple overlap in chart `i` to chart `j`. -/
noncomputable def toChart {I : Type u} {X : I → Scheme.{u}} (U : ∀ i, I → (X i).Opens)
    (φ : ∀ i j, (U i j).toScheme ≅ (U j i).toScheme) (i j k : I) :
    (U i j ⊓ U i k : (X i).Opens).toScheme ⟶ X j :=
  (X i).homOfLE inf_le_left ≫ (φ i j).hom ≫ (U j i).ι

/-- The open sets and transition isomorphisms in the source statement. -/
structure OpenGluingData {I : Type u} (X : I → Scheme.{u}) where
  opens : ∀ i, I → (X i).Opens
  transition : ∀ i j, (opens i j).toScheme ≅ (opens j i).toScheme
  self_open : ∀ i, opens i i = ⊤
  self_transition : ∀ i, (transition i i).hom = 𝟙 _
  inverse_transition : ∀ i j, transition j i = (transition i j).symm
  overlap_image : ∀ i j k,
    Set.range (toChart opens transition i j k) = (↑(opens j i ⊓ opens j k) : Set (X j))
  /-- The restriction of the first transition to the triple overlap factors through
  `U_jk`, and following it by the second transition agrees with the direct
  transition as a morphism to chart `k`. -/
  cocycle : ∀ i j k,
    ∃ r : (opens i j ⊓ opens i k : (X i).Opens).toScheme ⟶ (opens j k).toScheme,
      r ≫ (opens j k).ι = toChart opens transition i j k ∧
      r ≫ (transition j k).hom ≫ (opens k j).ι =
        (X i).homOfLE inf_le_right ≫ (transition i k).hom ≫ (opens k i).ι

variable {I : Type u} {X : I → Scheme.{u}}

/-- The chart copies cover the glued scheme. The pullback expresses that the
overlap as a scheme is the prescribed one, with the prescribed transition. -/
structure Realization (D : OpenGluingData X) (Z : Scheme.{u}) where
  chart : ∀ i, X i ⟶ Z
  isOpenImmersion : ∀ i, IsOpenImmersion (chart i)
  covers : ∀ z : Z, ∃ (i : I) (x : X i), chart i x = z
  overlap : ∀ i j, IsPullback (D.opens i j).ι
    ((D.transition i j).hom ≫ (D.opens j i).ι) (chart i) (chart j)

def gluing_exists : Prop :=
  ∀ {I : Type u} {X : I → Scheme.{u}} (D : OpenGluingData X), ∃ Z, Nonempty (Realization D Z)

def overlap_eq_intersection : Prop :=
  ∀ {I : Type u} {X : I → Scheme.{u}} (D : OpenGluingData X) (Z : Scheme.{u}) (G : Realization D Z) (i j : I),
    Set.range ((D.opens i j).ι ≫ G.chart i) =
      Set.range (G.chart i) ∩ Set.range (G.chart j)

def gluing_unique : Prop :=
  ∀ {I : Type u} {X : I → Scheme.{u}} (D : OpenGluingData X) (Z Z' : Scheme.{u})
    (G : Realization D Z) (G' : Realization D Z'),
    ∃! e : Z ≅ Z', ∀ i, G.chart i ≫ e.hom = G'.chart i

def glue_morphisms : Prop :=
  ∀ {I : Type u} {X : I → Scheme.{u}} (D : OpenGluingData X) (Z : Scheme.{u}) (G : Realization D Z) (Y : Scheme.{u})
    (f : ∀ i, X i ⟶ Y),
    (∀ i j, (D.opens i j).ι ≫ f i = (D.transition i j).hom ≫ (D.opens j i).ι ≫ f j) →
    ∃! g : Z ⟶ Y, ∀ i, G.chart i ≫ g = f i

/-- Matching on the pullbacks, which for open inclusions are precisely the open
intersections, is equivalent to being the restrictions of a unique morphism. -/
def open_cover_morphisms : Prop :=
  ∀ (Z Y : Scheme.{u}) (C : Z.OpenCover.{v}) (f : ∀ i, C.X i ⟶ Y),
    (∀ i j, pullback.fst (C.f i) (C.f j) ≫ f i = pullback.snd _ _ ≫ f j) ↔
      ∃! g : Z ⟶ Y, ∀ i, C.f i ≫ g = f i

end Specs.SchemeFoundations.SchemeGluing
