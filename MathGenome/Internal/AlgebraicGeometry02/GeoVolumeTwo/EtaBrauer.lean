import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaBrauer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTsen
import MathGenome.Internal.RingModuleAssociativeAlgebra.RM03.CSA.ReducedNorm
import MathGenome.Internal.RingModuleAssociativeAlgebra.RM03.Brauer.Equivalence

universe u v w

namespace GeoVolumeTwo

open RM03.CSA RM03.Brauer

private theorem divisionEquiv (k : Type u) (F : Type v) [Field k] [Field F]
    [Algebra k F] [IsAlgClosed k] (ht : Algebra.trdeg k F = 1)
    (D : Type w) [DivisionRing D] [Algebra F D] (hD : IsCentralDivision F D) :
    Nonempty (F ≃ₐ[F] D) := by
  let : FiniteDimensional F D := hD.2
  have h := isCentralSimple_of_isCentralDivision F D hD
  have hp := degree_pos h
  apply Module.nonempty_algEquiv_iff_finrank_eq_one.mpr
  rw [finrank_eq_degree_sq h]
  suffices degree F D = 1 by simp [this]
  by_contra hn
  have hgt : 1 < degree F D := by omega
  let b := Module.finBasis F D
  have hlt : degree F D < Fintype.card (Fin (Module.finrank F D)) := by
    rw [Fintype.card_fin, finrank_eq_degree_sq h, sq]
    exact lt_mul_of_one_lt_right hp hgt
  obtain ⟨x, hx, hz⟩ := etaTsen k F ht _ _ hp hlt _ (genericReducedNorm_homogeneous h b)
  rw [genericReducedNorm_eval] at hz
  apply (reducedNorm_ne_zero_iff_isUnit h _).mpr _ hz
  apply isUnit_iff_ne_zero.mpr
  rw [← Module.Basis.equivFun_symm_apply]
  exact fun he => hx (b.equivFun.symm.injective (he.trans (map_zero _).symm))

/-- The Brauer group vanishes for fields of transcendence degree one over
an algebraically closed field. -/
theorem etaBrauer (k : Type u) (F : Type v) [Field k] [Field F] [Algebra k F]
    [IsAlgClosed k] (ht : Algebra.trdeg k F = 1) : Subsingleton (BrauerGroup.{v,w} F) := by
  constructor
  intro a b
  obtain ⟨D, _, _, hD, rfl⟩ := exists_division_representative F a
  obtain ⟨E, _, _, hE, rfl⟩ := exists_division_representative F b
  obtain ⟨e⟩ := divisionEquiv k F ht D hD
  obtain ⟨f⟩ := divisionEquiv k F ht E hE
  exact (classOf_division_eq_iff F D E hD hE).mpr ⟨e.symm.trans f⟩

end GeoVolumeTwo
