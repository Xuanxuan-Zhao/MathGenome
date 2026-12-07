import Mathlib.AlgebraicGeometry.Morphisms.Separated
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GluedAffineLines

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Specs.SchemeFoundations.DoubledOriginNonseparated

open GluedAffineLines

noncomputable section

variable (k : Type u) [Field k]

/-- The two distinct charts of the identity gluing, multiplied over the affine line. -/
abbrev mixedProduct : Scheme.{u} :=
  pullback (chart k .identity false ≫ doubledOriginProjection k)
    (chart k .identity true ≫ doubledOriginProjection k)

/-- The map from the mixed product of charts to the relative square of the glued line. -/
def productChart :
    mixedProduct k ⟶ pullback (doubledOriginProjection k) (doubledOriginProjection k) :=
  pullback.map _ _ _ _ (chart k .identity false) (chart k .identity true) (𝟙 _)
    (Category.comp_id _) (Category.comp_id _)

/-- The projection to either factor identifies the mixed product with the affine line. -/
def product_chart : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ e : affineLine k ≅ mixedProduct k,
      e.hom ≫ pullback.fst _ _ = 𝟙 (affineLine k) ∧
      e.hom ≫ pullback.snd _ _ = 𝟙 (affineLine k) ∧
      IsOpenImmersion (productChart k)

/-- In the mixed product chart the relative diagonal meets exactly the punctured line. -/
def diagonal_on_product_chart : Prop :=
  ∀ (k : Type u) [Field k] (e : affineLine k ≅ mixedProduct k),
    e.hom ≫ pullback.fst _ _ = 𝟙 (affineLine k) →
    e.hom ≫ pullback.snd _ _ = 𝟙 (affineLine k) →
    let j := e.hom ≫ productChart k
    let Δ := pullback.diagonal (doubledOriginProjection k)
    let D : Set (affineLine k) := puncturedOpen k
    j ⁻¹' Set.range Δ = D ∧ Set.range Δ ∩ Set.range j = j '' D

/-- The punctured affine line contains the generic point and omits the origin. -/
def generic_point_and_origin : Prop :=
  ∀ (k : Type u) [Field k],
    ∃ η : affineLine k, IsGenericPoint η Set.univ ∧
      η ∈ puncturedOpen k ∧ origin k ∉ puncturedOpen k

/-- The doubled-origin projection is nonseparated over every field. -/
def projection_not_separated : Prop :=
  ∀ (k : Type u) [Field k], ¬ IsSeparated (doubledOriginProjection k)

end

end Specs.SchemeFoundations.DoubledOriginNonseparated
