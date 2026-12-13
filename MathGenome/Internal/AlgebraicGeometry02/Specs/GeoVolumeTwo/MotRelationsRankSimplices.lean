import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotSpaces

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial
universe u v
namespace GeoVolumeTwo.Mot.RelationsRankSimplices.Expected

noncomputable def vertex {n : ℕ} (i : Fin (n+2)) : Vertex (∂Δ[n+1] : SSet.{u}) :=
  ⟨stdSimplex.obj₀Equiv.symm i, by rw [boundary_obj_eq_univ 0 (n+1) (by omega)]; trivial⟩

def representatives : Prop :=
  ∀ (C : SSet.{u}) [C.Quasicategory] (n : ℕ) (a : (∂Δ[n+1] : SSet) ⟶ C),
    SmallMapping.{u,v} (a.app _ (vertex 0)) (a.app _ (vertex (Fin.last _))) →
    ∃ S : Set (Δ[n+1] ⟶ C), Small.{v} S ∧
      (∀ g ∈ S, ∂Δ[n+1].ι ≫ g = a) ∧
      ∀ f : Δ[n+1] ⟶ C, ∂Δ[n+1].ι ≫ f = a →
        ∃ g ∈ S, ∃ H : Δ[n+1] ⊗ Δ[1] ⟶ C,
          ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ (∂Δ[n+1].ι ▷ _) ≫ H = fst _ _ ≫ a

end GeoVolumeTwo.Mot.RelationsRankSimplices.Expected
