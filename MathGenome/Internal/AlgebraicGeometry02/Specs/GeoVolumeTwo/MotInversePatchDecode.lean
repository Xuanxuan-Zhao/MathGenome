import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversePatchEncode

open CategoryTheory Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotInverseLargeExtensions.Prism
open Mot Mot.Monoidal SSet

def Expected.decode : Prop :=
  ∀ (i : Relations.Arrow Ambient.{u}) (G : Vertex Ambient.{u})
    (e : SSet.Edge (Ambient.δ 1 i) G) (F : Vertex (mappingSpace (Ambient.δ 1 i) G)),
    (forgetEndpoints _ _).app _ F = Named (SSet.yonedaEquiv.symm e.edge) →
    ∀ (T : SSet.{u+1}) (b : Patch (firstTile i G) (longTile i e) T),
    ∃ (a : T ⟶ mappingSpace (Ambient.δ 0 i) G)
      (t : T ⟶ Mapping Δ[2] Ambient.{u})
      (p : T ⟶ Mapping Δ[1] (mappingSpace (Ambient.δ 1 i) G)),
      t ≫ edgeRestriction _ 2 = SSet.const (Named (SSet.yonedaEquiv.symm i)) ∧
      t ≫ edgeRestriction _ 0 = a ≫ forgetEndpoints _ _ ∧
      (p ≫ evalAt _ 1 0) ≫ forgetEndpoints _ _ = t ≫ edgeRestriction _ 1 ∧
      p ≫ evalAt _ 1 1 = SSet.const F ∧
      (∀ m d x, (b.tri m d x).val = Raw.read t m d x) ∧
      (∀ m r s x, (b.sq m r s x).val = Raw.square p m r s x)

end GeoVolumeTwo.MotInverseLargeExtensions.Prism
