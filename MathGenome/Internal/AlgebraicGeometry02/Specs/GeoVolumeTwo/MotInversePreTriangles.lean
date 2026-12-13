import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCategories

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.PreTriangles
open SmallCategories

abbrev L (X Y : InfinityCategory.{u}) :=
  SSet.uliftFunctor.{u+1,u}.obj (core (Mapping X.val Y.val)).toSSet

/-- Description of the endpoint-forgotten comparison on every flag.
Crossing labels use the greatest vertex in the lower part of each set. -/
def Comparison (X Y : InfinityCategory.{u}) (J : L X Y ⟶ Mapping Δ[1] Categories) : Prop :=
  ∀ (n : SimplexCategory) (p : n ⟶ ⦋1⦌) (z : (L X Y).obj (op n)),
    let U : CoherentSimplex Quasicategory true n :=
      (uncurry J).app _ (stdSimplex.objEquiv.symm p,z)
    (∀ i, U.ob i = if p.toOrderHom i = 0 then X else Y) ∧
    ∀ (i j : Index n) (m : SimplexCategory) (s : Flag n m) (h : Admissible i j s),
      (p.toOrderHom i = p.toOrderHom j →
        HEq (U.act i j m s h) (snd (stdSimplex.obj m) (U.ob i).val)) ∧
      (p.toOrderHom i = 0 → p.toOrderHom j = 1 →
        ∃ a : m ⟶ n, (∀ t, IsGreatest {k ∈ s t | p.toOrderHom k = 0} (a.toOrderHom t)) ∧
        HEq (U.act i j m s h) ((stdSimplex.map a ▷ X.val) ≫
          (β_ (stdSimplex.obj n) X.val).hom ≫
          uncurry ((SSet.yonedaEquiv (X := Mapping X.val Y.val) (n := n)).symm z.down.val)))

def Represents (A B : InfinityCategory.{u}) (f : A.val ⟶ B.val)
    (E : CoherentSimplex Quasicategory true ⦋1⦌) : Prop :=
  E.ob 0 = A ∧ E.ob 1 = B ∧ HEq (edgeFunctor E) f

namespace Expected
def preTriangles : Prop :=
  ∀ (A B D : InfinityCategory.{u}) (f : A.val ⟶ B.val),
  ∃ (J : L B D ⟶ Mapping Δ[1] Categories) (K : L A D ⟶ Mapping Δ[1] Categories)
    (U : L B D ⟶ L A D) (E : CoherentSimplex Quasicategory true ⦋1⦌),
    Comparison B D J ∧ Comparison A D K ∧ Represents A B f E ∧
    (∀ n z, (U.app n z).down.val = ((pre f).app D.val).app n z.down.val) ∧
    ∃ h : L B D ⟶ Mapping Δ[2] Categories,
      h ≫ edgeRestriction _ 2 = SSet.const (Named ((SSet.yonedaEquiv (X := Categories) (n := ⦋1⦌)).symm E)) ∧
      h ≫ edgeRestriction _ 0 = J ∧ h ≫ edgeRestriction _ 1 = U ≫ K

def intoVertex : Prop :=
  ∀ (A B : InfinityCategory.{u}) (f : A.val ⟶ B.val),
  ∃ (J : L A B ⟶ Mapping Δ[1] Categories) (E : CoherentSimplex Quasicategory true ⦋1⦌)
    (z : Vertex (L A B)), Comparison A B J ∧ Represents A B f E ∧
    z.down.val = Named f ∧ J.app _ z = Named ((SSet.yonedaEquiv (X := Categories) (n := ⦋1⦌)).symm E)
end Expected
end GeoVolumeTwo.Mot.PreTriangles
