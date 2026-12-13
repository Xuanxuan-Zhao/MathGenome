import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFiltered

open CategoryTheory
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.CellTests

def Orthogonal {C : SSet.{u}} (a : C _⦋1⦌) (z : Vertex C) : Prop :=
  ∃ p : mappingSpace (C.δ 0 a) z ⟶ mappingSpace (C.δ 1 a) z,
    (∃ h : mappingSpace (C.δ 0 a) z ⟶ Mapping Δ[2] C,
      h ≫ edgeRestriction C 2 = SSet.const (Named (SSet.yonedaEquiv.symm a)) ∧
      h ≫ edgeRestriction C 0 = forgetEndpoints _ _ ∧
      h ≫ edgeRestriction C 1 = p ≫ forgetEndpoints _ _) ∧ WeakEquivalence p

namespace Expected

def closed : Prop :=
  ∀ (κ : Cardinal.{v}), κ.IsRegular → Cardinal.aleph0 < κ →
    ∀ (C : SSet.{u}) [C.Quasicategory] (a : C _⦋1⦌),
      CompactAt κ (C.δ 1 a) → CompactAt κ (C.δ 0 a) →
      ∀ (J : SSet.{u}), Small.{v} J.N → FilteredAt κ J → ∀ f : J ⟶ C,
        (∀ j : Vertex J, Orthogonal a (f.app _ j)) →
        ∀ c, IsColimit f c → Orthogonal a (apex f c)

def transport : Prop :=
  ∀ (κ : Cardinal.{v}), κ.IsRegular → Cardinal.aleph0 < κ →
    ∀ (C D : SSet.{u}) [C.Quasicategory] [D.Quasicategory] (i : D ⟶ C),
      Function.Injective (i.app (Opposite.op ⦋0⦌)) →
      (∀ (T : SSet.{u}) (f : T ⟶ C), (∀ t : Vertex T, ∃ z : Vertex D, i.app _ z = f.app _ t) →
        ∃! g : T ⟶ D, g ≫ i = f) →
      (∀ (J : SSet.{u}), Small.{v} J.N → FilteredAt κ J →
        ∀ (f : J ⟶ D) c, IsColimit f c →
          ∃ d, Diagram.imageCocone i f c d ∧ IsColimit _ d) →
      ∀ (x : Vertex C) (y : Vertex D) (a : C _⦋1⦌), C.δ 1 a = x → C.δ 0 a = i.app _ y →
        CompactAt κ x → (∀ z : Vertex D, Orthogonal a (i.app _ z)) → CompactAt κ y

end Expected
end GeoVolumeTwo.Mot.CellTests
