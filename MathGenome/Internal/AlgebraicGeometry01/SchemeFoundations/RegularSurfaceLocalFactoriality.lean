import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularSurfaceLocalFactoriality
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.RegularLocalLowDimension
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.MaximalModulesOverRegularRings
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Depth.ExactSequence
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.RingTheory.Ideal.UFD

universe u

namespace SchemeFoundations

open AdvCommAlg CategoryTheory

private theorem one_le_depth_quotient_of_prime_lt_maximal {R : Type u}
    [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (p : Ideal R) [p.IsPrime] (hp : p < IsLocalRing.maximalIdeal R) :
    1 ≤ Depth.depth R (R ⧸ p) := by
  obtain ⟨x, hxm, hxp⟩ := Set.not_subset.mp (not_le_of_gt hp)
  have hx : Ideal.Quotient.mk p x ≠ 0 :=
    fun hx => hxp ((Ideal.Quotient.eq_zero_iff_mem).mp hx)
  have hregular : IsSMulRegular (R ⧸ p) x := by
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro y hy
    change Ideal.Quotient.mk p x * y = 0 at hy
    exact (mul_eq_zero.mp hy).resolve_left hx
  have hmem : ∀ a ∈ [x], a ∈ IsLocalRing.maximalIdeal R := by simpa using hxm
  have hseq : RingTheory.Sequence.IsRegular (R ⧸ p) [x] :=
    (IsLocalRing.isRegular_iff_isWeaklyRegular_of_subset_maximalIdeal hmem).mpr
      ((RingTheory.Sequence.isWeaklyRegular_singleton_iff (R ⧸ p) x).mpr hregular)
  have hproper : IsLocalRing.maximalIdeal R • (⊤ : Submodule R (R ⧸ p)) ≠ ⊤ :=
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson _)).symm
  rw [Depth.depth_eq_grade, Depth.grade_of_smul_ne_top _ _ hproper]
  exact le_sSup ⟨[x], hseq, hmem, rfl⟩

private theorem height_one_isPrincipal_of_dim_two {R : Type u} [CommRing R]
    [IsRegularLocalRing R] [IsDomain R] (hd : ringKrullDim R = 2)
    (p : Ideal R) [p.IsPrime] (hp : p.height = 1) : p.IsPrincipal := by
  have hpbot : p ≠ ⊥ := p.ne_bot_of_height_eq_one hp
  let : Nontrivial p := Submodule.nontrivial_iff_ne_bot.mpr hpbot
  have hplt : p < IsLocalRing.maximalIdeal R := by
    apply lt_of_le_of_ne (IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top')
    intro heq
    have hh := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [← heq, hp, hd] at hh
    exact (by decide : (1 : WithBot ℕ∞) ≠ 2) hh
  have hquot := one_le_depth_quotient_of_prime_lt_maximal p hplt
  have hbase : Depth.depth R R = 2 := by
    have h := (CohenMacaulay.maximalCohenMacaulay_iff_sourceDepth R R).mp
      (CohenMacaulay.maximalCohenMacaulay_of_free R R)
    rw [hd] at h
    exact WithBot.coe_inj.mp h
  let S := ShortComplex.moduleCatMk p.subtype p.mkQ (by
    ext x
    exact (Submodule.Quotient.mk_eq_zero p).mpr x.property)
  have hS : S.ShortExact := by
    apply ShortComplex.ShortExact.mk'
    · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr
      exact LinearMap.exact_subtype_mkQ p
    · exact (ModuleCat.mono_iff_injective S.f).mpr p.subtype_injective
    · exact (ModuleCat.epi_iff_surjective S.g).mpr p.mkQ_surjective
  let : Module.Finite R S.X₁ := by
    change Module.Finite R p
    infer_instance
  let : Module.Finite R S.X₂ := by
    change Module.Finite R R
    infer_instance
  let : Module.Finite R S.X₃ := by
    change Module.Finite R (R ⧸ p)
    infer_instance
  have hdepth := Depth.depth_min_add_one_le_left S hS
  change min (Depth.depth R R) (Depth.depth R (R ⧸ p) + 1) ≤ Depth.depth R p at hdepth
  have hlower : (2 : ℕ∞) ≤ Depth.depth R p := by
    rw [hbase] at hdepth
    have hquot' : (2 : ℕ∞) ≤ Depth.depth R (R ⧸ p) + 1 := by
      rw [← one_add_one_eq_two]
      gcongr
    exact (le_min le_rfl hquot').trans hdepth
  have hupper := (Depth.depth_le_supportDim (R := R) p).trans
    (Module.supportDim_le_ringKrullDim R p)
  let : Module.Free R p := CohenMacaulay.free_of_maximalCohenMacaulay R p <|
    (CohenMacaulay.maximalCohenMacaulay_iff_sourceDepth R p).mpr <|
      le_antisymm hupper (hd ▸ WithBot.coe_le_coe.mpr hlower)
  apply p.rank_le_one_iff_isPrincipal.mp
  rw [← CommSemiring.rank_self R]
  exact p.subtype.rank_le_of_injective p.subtype_injective

/-- A regular local ring of Krull dimension at most two is a unique
factorization domain. -/
theorem regularLocal_factorial_of_dim_le_two (R : Type u) [CommRing R]
    [IsRegularLocalRing R] (hd : ringKrullDim R ≤ 2) :
    IsDomain R ∧ UniqueFactorizationMonoid R := by
  let : IsDomain R := Normality.regularLocal_isDomain R
  refine ⟨inferInstance, ?_⟩
  by_cases hzero : ringKrullDim R = 0
  · let : Field R := (Normality.regularLocal_dimension_zero_isField R hzero).toField
    infer_instance
  by_cases hone : ringKrullDim R = 1
  · obtain ⟨hDomain, hDVR⟩ := Normality.regularLocal_dimension_one_isDVR R hone
    let : IsDiscreteValuationRing R := hDVR
    infer_instance
  have htwo : ringKrullDim R = 2 := by
    apply le_antisymm hd
    apply le_of_not_gt
    intro hlt
    have hd' : ringKrullDim R ≤ 1 :=
      ENat.WithBot.lt_add_one_iff.mp (show ringKrullDim R < (1 : WithBot ℕ∞) + 1 by
        rwa [one_add_one_eq_two])
    apply hone
    apply le_antisymm hd'
    apply le_of_not_gt
    intro hlt'
    apply hzero
    exact le_antisymm
      (ENat.WithBot.lt_add_one_iff.mp (by simpa using hlt'))
      ringKrullDim_nonneg_of_nontrivial
  exact UniqueFactorizationMonoid.of_forall_isPrincipal_of_height_eq_one
    (height_one_isPrincipal_of_dim_two htwo)

end SchemeFoundations
