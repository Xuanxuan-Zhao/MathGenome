import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInverseSmallExtensions

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
open scoped Simplicial
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Inverse
open Monoidal Relations GeoVolumeTwo.MotYonedaFree GeoVolumeTwo.MotYonedaFree.Transport
def changeArity : PointedArity.{u} ⥤ PointedArity.{v} where
  obj n := ⟨n.size⟩
  map f := f

def LiftSimplex {n : SimplexCategory} (a : Categories.{u}.obj (op n))
    (b : Categories.{max u v}.obj (op n)) : Prop :=
  ∃ h : ∀ i, SSet.uliftFunctor.{v,u}.obj (a.ob i).val = (b.ob i).val,
    ∀ i j m s (d : Admissible i j s) (x : (a.ob i).val.obj (op m)),
      (eqToHom (h j)).app _ (ULift.up (run (a.act i j m s d) x)) =
        run (b.act i j m s d) ((eqToHom (h i)).app _ (ULift.up x))

/-- Compare the entire coherent prism, including all higher operations. -/
def Raises (i : Arrow Ambient.{u}) (j : Arrow Ambient.{max u v}) : Prop :=
  ∀ (n : SimplexCategory) (a : (nerve PointedArity.{u+1}).obj (op n)) (t : n ⟶ ⦋1⦌),
    LiftSimplex.{u,v} (n := n)
      ((uncurry (SSet.yonedaEquiv.symm i)).app _ (a, SSet.stdSimplex.objEquiv.symm t))
      ((uncurry (SSet.yonedaEquiv.symm j)).app _
        (a ⋙ changeArity, SSet.stdSimplex.objEquiv.symm t))

def Expected.largeExtensions : Prop :=
  ∀ (i : Arrow Ambient.{u}), Segal (Ambient.δ 1 i) → Segal (Ambient.δ 0 i) →
    ∀ T : Vertex (Ob (Ambient.δ 1 i)), Extensions i T →
      ∀ j : Arrow Ambient.{max u v}, Raises.{u,v} i j →
        Segal (Ambient.δ 1 j) → Segal (Ambient.δ 0 j) →
        ∀ h : SSet.uliftFunctor.{v,u}.obj (Ob (Ambient.δ 1 i)) = Ob (Ambient.δ 1 j),
          Extensions j ((eqToHom h).app _ (ULift.up T))

end GeoVolumeTwo.Mot.Inverse
