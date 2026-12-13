import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotMonoidal
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
open CategoryTheory
open scoped Simplicial
noncomputable section
universe v
namespace GeoVolumeTwo.MotDay.Restriction.Graded
open Mot SSet
def lastPoint (n : ℕ) : (∂Δ[n+2] : SSet.{v}) _⦋1⦌ :=
  ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ (Fin.last _)),
    (mem_boundary_iff_notMem_range _).mpr ⟨0,by
      rintro ⟨a,e⟩
      change Fin.last (n+2) = 0 at e
      have q := congrArg Fin.val e
      simp at q⟩⟩

/-- The common boundary has dimension n+2. Its given endpoint is the
product object. For every output the horn extends the same boundary
along its last face and has the corresponding projection as final edge. -/
def ProjectionHorns : Prop :=
  ∀ (n l : ℕ) (E : SymmetricMonoidal.{v})
    (B : (∂Δ[n+2] : SSet) ⟶ Categories.{v})
    (H : Fin l → ((Λ[n+3,Fin.last _] : SSet) ⟶ Categories.{v})),
    ((B.app _ (lastPoint n)).ob 0).val = value E.val l →
    (∀ o, Monoidal.Realizes ((H o).app _ (horn.edge₃ _ (Fin.last _)
      (Fin.last (n+2)).castSucc (Fin.last _) (Fin.le_last _) (by omega)))
        (projection E.val l o)) →
    (∀ o (i : Fin (n+3)),
      Categories.δ (Fin.last _) (SSet.yonedaEquiv
        (horn.ι (Fin.last _) i.castSucc (Fin.castSucc_lt_last i).ne ≫ H o)) =
      SSet.yonedaEquiv (boundary.ι i ≫ B)) →
    ∃ y : Categories.{v} _⦋n+2⦌,
      (∀ i, Categories.δ i y = SSet.yonedaEquiv (boundary.ι i ≫ B)) ∧
      ∀ o, ∃ z : Categories.{v} _⦋n+3⦌, Categories.δ (Fin.last _) z = y ∧
        ∀ i (hi : i ≠ Fin.last _), Categories.δ i z =
          SSet.yonedaEquiv (horn.ι (Fin.last _) i hi ≫ H o)

end GeoVolumeTwo.MotDay.Restriction.Graded
