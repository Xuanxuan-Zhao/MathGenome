import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApGauss
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZResidue
import Mathlib.RingTheory.Ideal.GoingUp

namespace OrdinaryV89.ApGauss

open LocalUniformity.Eisenstein

noncomputable section

attribute [local instance] complexAlgebra

theorem gauss_sum_mem : GaussSumMemStatement := by
  intro roots ι s c z hz
  apply (gaussAlgebra roots).sum_mem
  intro i hi
  exact (gaussAlgebra roots).mul_mem ((gaussAlgebra roots).algebraMap_mem (c i))
    (Algebra.subset_adjoin (hz i hi))

theorem finite_integral : FiniteIntegralStatement := by
  intro roots hroots
  -- Adjoin the roots successively, using bounded powers for each monic relation.
  have hfinite : Module.Finite Integer (gaussAlgebra roots) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral roots.finite_toSet fun z hz => by
      obtain ⟨n, hn, hpow⟩ := hroots z hz
      exact IsIntegral.of_pow hn (hpow.symm ▸ isIntegral_one)
  -- The determinant trick applied to the multiplication endomorphism.
  exact ⟨hfinite, IsIntegral.of_finite Integer⟩

private theorem finite_quotient {A : Type*} [CommRing A] [Algebra Integer A]
    [Module.Finite Integer A] (p : Ideal Integer) [Finite (Integer ⧸ p)]
    (J : Ideal A) (hJ : p ≤ J.comap (algebraMap Integer A)) : Finite (A ⧸ J) := by
  let : Algebra (Integer ⧸ p) (A ⧸ J) := Ideal.Quotient.algebraQuotientOfLEComap hJ
  let : IsScalarTower Integer (Integer ⧸ p) (A ⧸ J) :=
    IsScalarTower.of_algebraMap_eq' (Ideal.quotientMap_comp_mk hJ).symm
  let : Module.Finite (Integer ⧸ p) (A ⧸ J) :=
    Module.Finite.of_restrictScalars_finite Integer _ _
  exact Module.finite_of_finite (Integer ⧸ p)

theorem reduction : ReductionStatement := by
  intro roots hroots ρ hρ
  dsimp only
  let A := gaussAlgebra roots
  let p := principal ρ
  let J := p.map (algebraMap Integer A)
  let P : NonzeroIdeal := ⟨p, fun h => hρ.ne_zero (Ideal.span_singleton_eq_bot.mp h)⟩
  have hP : P.val.IsPrime := (Ideal.span_singleton_prime hρ.ne_zero).mpr hρ
  let : p.IsMaximal := (Residue.prime_residue P hP).1
  let : Finite (Integer ⧸ p) := (Residue.prime_residue P hP).2.1
  let : Module.Finite Integer A := (finite_integral roots hroots).1
  have hinj : Function.Injective (algebraMap Integer A) := by
    intro a b h
    exact embedding_injective (congrArg Subtype.val h)
  obtain ⟨M, hM, hcomap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := A) p (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  change M.comap (algebraMap Integer A) = p at hcomap
  have hJM : J ≤ M := Ideal.map_le_iff_le_comap.mpr hcomap.ge
  have hJtop : J ≠ ⊤ := fun h => hM.ne_top (top_le_iff.mp (h ▸ hJM))
  have hρJ : algebraMap Integer A ρ ∈ J :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_singleton ρ))
  have hinv : (embedding ρ)⁻¹ ∉ A := by
    intro h
    let x : A := ⟨_, h⟩
    have hone : x * algebraMap Integer A ρ = 1 := by
      apply Subtype.ext
      change (embedding ρ)⁻¹ * embedding ρ = 1
      apply inv_mul_cancel₀
      simpa only [map_zero] using embedding_injective.ne hρ.ne_zero
    exact hJtop ((Ideal.eq_top_iff_one J).mpr (hone ▸ J.mul_mem_left x hρJ))
  have hJnontrivial : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hJtop
  let f := Ideal.quotientMap M (algebraMap Integer A) hcomap.ge
  exact ⟨hinv, hJnontrivial, finite_quotient p J Ideal.le_comap_map,
    M, hM, hJM, finite_quotient p M hcomap.ge,
    f, Ideal.quotientMap_injective' hcomap.le, rfl⟩

end

end OrdinaryV89.ApGauss
