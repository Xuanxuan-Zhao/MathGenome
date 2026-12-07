import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeFiberProducts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace SchemeFoundations.SchemeFiberProducts

noncomputable section

/-- The fibre product of two schemes over a common base. -/
abbrev fiberProduct {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) : Scheme.{u} :=
  pullback f g

/-- Projection of the fibre product onto its first factor. -/
abbrev fst {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) : fiberProduct f g ⟶ X :=
  pullback.fst f g

/-- Projection of the fibre product onto its second factor. -/
abbrev snd {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) : fiberProduct f g ⟶ Y :=
  pullback.snd f g

theorem condition {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) :
    fst f g ≫ f = snd f g ≫ g :=
  pullback.condition

/-- A map to the fibre product is equivalent to a compatible pair of maps to its factors. -/
def homEquiv {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (T : Scheme.{u}) :
    (T ⟶ fiberProduct f g) ≃ CompatibleMaps f g T where
  toFun h := ⟨(h ≫ fst f g, h ≫ snd f g), by
    rw [Category.assoc, Category.assoc, condition]⟩
  invFun p := pullback.lift p.val.1 p.val.2 p.property
  left_inv h := by
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

/-- The equivalence commutes with precomposition by any map of test schemes. -/
theorem homEquiv_natural {X Y S T T' : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (a : T' ⟶ T) (h : T ⟶ fiberProduct f g) :
    homEquiv f g T' (a ≫ h) = CompatibleMaps.precomp a (homEquiv f g T h) :=
  Subtype.ext (Prod.ext (Category.assoc a h (fst f g)) (Category.assoc a h (snd f g)))

end

end SchemeFoundations.SchemeFiberProducts
