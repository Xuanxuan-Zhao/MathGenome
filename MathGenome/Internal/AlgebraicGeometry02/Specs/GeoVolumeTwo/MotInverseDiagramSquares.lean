import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMappingCore

open CategoryTheory SSet
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotInverseDiagramSquares.Expected
open GeoVolumeTwo.Mot

def diagramSquare : Prop :=
  ∀ {J C : SSet.{u}} (A B : J ⟶ C) {i j : Vertex J} (e : Edge i j),
    ∃ (d : mappingSpace (Named A) (Named B) ⟶ mappingSpace (A.app _ i) (B.app _ j))
      (p q : mappingSpace (Named A) (Named B) ⟶ Mapping Δ[2] C),
      p ≫ edgeRestriction C 2 = SSet.const (Named (SSet.yonedaEquiv.symm (e.map A).edge)) ∧
      p ≫ edgeRestriction C 0 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map (MappingCore.evaluate C j) ∧
      p ≫ edgeRestriction C 1 = d ≫ forgetEndpoints _ _ ∧
      q ≫ edgeRestriction C 2 = forgetEndpoints _ _ ≫ (ihom Δ[1]).map (MappingCore.evaluate C i) ∧
      q ≫ edgeRestriction C 0 = SSet.const (Named (SSet.yonedaEquiv.symm (e.map B).edge)) ∧
      q ≫ edgeRestriction C 1 = d ≫ forgetEndpoints _ _

def mapFace : Prop :=
  ∀ {C D T : SSet.{u}} (P : C ⟶ D) (t : T ⟶ Mapping Δ[2] C) (k : Fin 3),
    (t ≫ (ihom Δ[2]).map P) ≫ edgeRestriction D k =
      (t ≫ edgeRestriction C k) ≫ (ihom Δ[1]).map P

def mapNamedEdge : Prop :=
  ∀ {C D : SSet.{u}} (P : C ⟶ D) {i j : Vertex C} (e : Edge i j),
    ((ihom Δ[1]).map P).app _ (Named (SSet.yonedaEquiv.symm e.edge)) =
      Named (SSet.yonedaEquiv.symm (e.map P).edge)

end GeoVolumeTwo.MotInverseDiagramSquares.Expected
