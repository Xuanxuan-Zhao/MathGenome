import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInverseLargeExtensions

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Inverse
open Monoidal Relations GeoVolumeTwo.MotYonedaFree GeoVolumeTwo.MotYonedaFree.Transport

def Universal (i : Arrow Ambient.{u}) (T : Vertex (Ob (Ambient.δ 1 i))) : Prop :=
  ∀ G : Vertex Ambient.{u}, Segal G →
    let M := mappingSpace (Ambient.δ 1 i) G
    let V := fullPart M (fun f => ∃ a : SSet.Edge (Ambient.δ 1 i) G,
      (forgetEndpoints _ _).app _ f = Named (SSet.yonedaEquiv.symm a.edge) ∧
      Invertible (unname G)
        ((eqToHom (congrArg Ob a.tgt_eq)).app _
          (image a.edge ((eqToHom (congrArg Ob a.src_eq).symm).app _ T))))
    ∃ p : mappingSpace (Ambient.δ 0 i) G ⟶ V.toSSet,
      Restriction i G (p ≫ V.ι) ∧ WeakEquivalence p

def Expected.inversion : Prop :=
  ∀ (A : Vertex SM.{u}) (T : Vertex (Ob A.val)),
    ∃ (B : Vertex SM.{u}) (i : SSet.Edge A B), Construction T i ∧
      let f := i.map inc
      Universal f.edge ((eqToHom (congrArg Ob f.src_eq).symm).app _ T) ∧
      ∃ j : Arrow Ambient.{max u v}, Raises.{u,v} f.edge j ∧
        Segal (Ambient.δ 1 j) ∧ Segal (Ambient.δ 0 j) ∧
        ∃ h : SSet.uliftFunctor.{v,u}.obj (Ob A.val) = Ob (Ambient.δ 1 j),
          Universal j ((eqToHom h).app _ (ULift.up T))
end GeoVolumeTwo.Mot.Inverse
