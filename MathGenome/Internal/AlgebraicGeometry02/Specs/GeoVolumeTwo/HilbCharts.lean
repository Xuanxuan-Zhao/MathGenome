import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FiniteSupportOpens
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbClosed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo GeoVolumeTwo.Hilb
universe u
noncomputable section

namespace GeoVolumeTwo.Hilb
variable {B : Scheme.{u}} {X T : Over B} {d : ℕ}

/-- The image of the whole closed family in X lies in the given open. -/
def Supported (I : Family X d T) (U : X.left.Opens) : Prop :=
  Set.range (I.val.subschemeι ≫ pullback.fst X.hom T.hom) ⊆ U

end GeoVolumeTwo.Hilb

namespace Specs.GeoVolumeTwo.HilbCharts

def supportOpen : Prop :=
  ∀ {B : Scheme.{u}} (X T : Over B) (d : ℕ) (I : Family X d T) (U : X.left.Opens),
    ∃ V : T.left.Opens, ∀ (S : Over B) (f : S ⟶ T),
      Set.range ((inverseIdeal X f I.val).subschemeι ≫ pullback.fst X.hom S.hom) ⊆ U ↔
        Set.range f.left ⊆ V

def extendClosed : Prop :=
  ∀ {B : Scheme.{u}} (X T : Over B) [IsSeparated X.hom]
    {W D : Scheme.{u}} (j : W ⟶ space X T) [IsOpenImmersion j]
    (i : D ⟶ W) [IsClosedImmersion i] [IsFinite ((i ≫ j) ≫ proj X T)],
    IsClosedImmersion (i ≫ j)

def represents : Prop :=
  ∀ {k : Type u} [Field k] (X : SchemeOverRing k), ClassicallyProjective X.hom →
    ∀ (d : ℕ) (h : Laws X d), ∃ H : SchemeOverRing k,
      (d = 0 → H = Over.mk (𝟙 _)) ∧ IsSeparated H.hom ∧
      LocallyOfFiniteType H.hom ∧ QuasiCompact H.hom ∧
      ∃ r : (presheaf X d h).RepresentableBy H, ∀ (T : SchemeOverRing k) (f : T ⟶ H),
        (show Family X d T from r.homEquiv f).val =
          inverseIdeal X f (universal X d h H r).val

end Specs.GeoVolumeTwo.HilbCharts
