import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayMotionHorns

open CategoryTheory SSet Opposite
open scoped Simplicial
noncomputable section
universe v
namespace GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing

/-- The two fixed sides of the triangle together with the parameter boundary. -/
def fixedRegion (N : ℕ) : (domain.{v} Δ[N]).Subcomplex where
  obj _ := { y | ¬ (1 ∈ Set.range (stdSimplex.asOrderHom y.1) ∧
    2 ∈ Set.range (stdSimplex.asOrderHom y.1) ∧
    Function.Surjective (stdSimplex.asOrderHom y.2.2)) }
  map := by
    intro n m f y hy h
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩,hs⟩ := h
    apply hy
    refine ⟨⟨f.unop.toOrderHom i,hi⟩,⟨f.unop.toOrderHom j,hj⟩,?_⟩
    intro r
    obtain ⟨k,hk⟩ := hs r
    exact ⟨f.unop.toOrderHom k,hk⟩

def Expected.filtration : Prop :=
  ∀ {N : ℕ} {Z : SSet.{v+1}} (p : Z ⟶ domain Δ[N]),
    innerFibrations p → ActiveLift p → OutputLift p →
      Ext (fixedRegion N).ι p (𝟙 (domain Δ[N]))

end GeoVolumeTwo.MotDay.Restriction.Relative.Filling.Gluing
