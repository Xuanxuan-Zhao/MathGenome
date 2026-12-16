import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.Eisenstein
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticIdealSizes
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticSieveSymbols
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticNormCharacter

namespace ShiftLimits.Analytic.Eisenstein

open LocalUniformity.Eisenstein
open OrdinaryV89
open scoped BigOperators

noncomputable section

theorem omega_coordinates : Spec.omega_coordinates := LocalUniformity.Eisenstein.omega_coordinates

theorem ramified_prime : Spec.ramified_prime := Eis.ramified_prime

theorem generator : Spec.generator := SexticIdeals.normalized_generator_spec

theorem primary_generator_unique : Spec.primary_generator_unique := Eis.primary_generator

theorem generator_primary : Spec.generator_primary := SexticIdeals.normalized_generator_primary

theorem generator_ramified : Spec.generator_ramified := SexticIdeals.normalized_generator_ramified

theorem generator_mul : Spec.generator_mul := SexticIdeals.normalized_generator_mul

theorem generator_norm : Spec.generator_norm := SexticIdeals.ideal_element_norm

theorem prime_factorization : Spec.prime_factorization := SexticIdeals.prime_ideal_factorization

theorem ideal_count : Spec.ideal_count := SexticIdealSizes.ideal_count

theorem ideals_up_to_finite : Spec.ideals_up_to_finite := ZCount.ideals_up_to_finite

theorem split_primes : Spec.split_primes := SexticIdealSizes.split_primes

theorem inert_primes : Spec.inert_primes := SexticIdealSizes.inert_primes

theorem mobius_divisor_sum : Spec.mobius_divisor_sum := SexticIdeals.mobius_divisor_sum

theorem divisor_power_bound : Spec.divisor_power_bound := SexticIdealSizes.divisor_power_bound

theorem coefficient_exclusions_valid : Spec.coefficient_exclusions_valid := SexticIdeals.coefficient_exclusions_valid

theorem fixed_modulus : Spec.fixed_modulus := ZFixed.modulus

theorem fixed_primary_representatives : Spec.fixed_primary_representatives := ZFixed.representatives

theorem supplementary_characters : Spec.supplementary_characters := ZFixed.characters

theorem norm_character : Spec.norm_character := SexticNormCharacter.norm_character

theorem fixed_residue_data : Spec.fixed_residue_data := SexticNormCharacter.fixed_residue_data

theorem sextic_prime_lift : Spec.sextic_prime_lift := SexticIdeals.sextic_prime_lift

theorem symbol_prime_order : Spec.symbol_prime_order := Symbols.residue_symbol_order

theorem symbol_mul_denominator : Spec.symbol_mul_denominator := Symbols.symbol_mul_denominator

theorem symbol_prime_power : Spec.symbol_prime_power := Symbols.symbol_prime_power

theorem symbol_unit_denominator : Spec.symbol_unit_denominator := Symbols.symbol_unit_denominator

theorem symbol_nonunit : Spec.symbol_nonunit := SexticIdeals.good_symbol_nonunit

theorem sextic_good_powers : Spec.sextic_good_powers := SexticIdeals.sextic_good_powers

theorem residue_phase : Spec.residue_phase := SexticIdeals.residue_phase_mk

theorem symbol_on_representatives : Spec.symbol_on_representatives := Symbols.symbol_mk_eq

theorem finite_residues : Spec.finite_residues := Symbols.finite_residue

theorem gauss_sum : Spec.gauss_sum := SexticIdeals.gauss_sum_formula

theorem cubic_coefficient : Spec.cubic_coefficient := SexticIdeals.coefficient_formula

theorem phase_dual : Spec.phase_dual := SexticIdeals.phase_dual

theorem normalized_cell_area : Spec.normalized_cell_area := Poisson.area

theorem fourier_inversion : Spec.fourier_inversion := Poisson.inversion

theorem radial_transform : Spec.radial_transform := Radial.transform

theorem radial_majorant : Spec.radial_majorant := SexticIdeals.radial_majorant_exists

theorem column_decomposition : Spec.column_decomposition := by
  intro moduli S b hS hb hfree
  obtain ⟨_, a, ⟨hsq, hc, hprod⟩, ha⟩ := SexticSieveSymbols.component_decomposition b hfree
  refine ⟨a, hsq, hc, hprod, SexticSieveSymbols.component_symbol b hfree a ha, ?_⟩
  have hrad := SexticSieveDefs.radical_eq_components b hfree
  simp_rw [← ha] at hrad
  rw [← hrad]
  exact SexticSieveSymbols.primitive_column moduli S b hS hb hfree

theorem majorant_compact_fourier_support : Spec.majorant_compact_fourier_support := by
  intro Φ f CΦ h
  refine (isCompact_closedBall (0 : ℂ) (Real.sqrt CΦ)).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal ?_ Metric.isClosed_closedBall)
  intro w hw
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hlarge
  have hs := Real.sq_sqrt h.1.le
  have hw' : CΦ < normSquared w := by
    unfold normSquared
    nlinarith [Real.sqrt_nonneg CΦ]
  exact hw (SexticIdeals.radial_majorant_fourier_vanishes Φ f CΦ h w hw')

open private normCard_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

@[simp] theorem divisors_membership (I J : NonzeroIdeal) :
    J ∈ Spec.divisors I ↔ I.val ≤ J.val := by
  classical
  have hfinite : ({K : NonzeroIdeal | I.val ≤ K.val} : Set NonzeroIdeal).Finite := by
    refine (ZCount.ideals_up_to_finite (idealNorm I)).subset ?_
    intro K hK
    obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr
      (show I.val ≤ K.val from hK)
    have hL₀ : L ≠ 0 := by
      intro h
      exact I.property (by simpa [h] using hL)
    have hn : idealNorm I = idealNorm K * idealNorm ⟨L, hL₀⟩ := by
      change Nat.card (Integer ⧸ I.val) = _
      rw [hL]
      exact normCard_mul K.property hL₀
    change (idealNorm K : ℝ) ≤ (idealNorm I : ℝ)
    exact_mod_cast (show idealNorm K ≤ idealNorm I by
      rw [hn]
      exact Nat.le_mul_of_pos_right _ (ZCount.ideal_norm_pos _))
  rw [Spec.divisors, dite_eq_left hfinite, Set.Finite.mem_toFinset]
  rfl

private theorem cancel_ideal_le {A B J : Ideal Integer} (hJ : J ≠ ⊥) :
    A * J ≤ B * J ↔ A ≤ B := by
  rw [← Ideal.dvd_iff_le, ← Ideal.dvd_iff_le, mul_dvd_mul_iff_right hJ]

theorem quotient_product : Spec.quotient_product := by
  intro I J h
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr h
  apply le_antisymm
  · apply Ideal.mul_le.mpr
    intro r hr s hs
    exact Submodule.mem_colon.mp hr s hs
  · rw [hK, mul_comm]
    apply Ideal.mul_mono_left
    intro r hr
    apply Submodule.mem_colon.mpr
    intro s hs
    change r * s ∈ I.val
    rw [hK, mul_comm r s]
    exact Ideal.mul_mem_mul hs hr

private theorem quotient_le (I J : NonzeroIdeal) : I.val ≤ (Spec.quotient I J).val :=
  Ideal.le_colon

private theorem quotient_twice {I J : NonzeroIdeal} (h : I.val ≤ J.val) :
    Spec.quotient I (Spec.quotient I J) = J := by
  have h₁ := quotient_product I J h
  have h₂ := quotient_product I (Spec.quotient I J) (quotient_le I J)
  exact Subtype.ext (mul_right_cancel₀ (Spec.quotient I J).property
    (h₂.trans (h₁.symm.trans (mul_comm _ _))))

open Classical in
private theorem sum_interval_mobius (I K : NonzeroIdeal) (hIK : I.val ≤ K.val) :
    (∑ J ∈ (Spec.divisors I).filter (fun J => J.val ≤ K.val),
      idealMobius (Spec.quotient I J)) = if K = I then 1 else 0 := by
  classical
  have hKI := quotient_product I K hIK
  have hmaps : ∀ J ∈ (Spec.divisors I).filter (fun J => J.val ≤ K.val),
      Spec.quotient I J ∈ Spec.divisors (Spec.quotient I K) := by
    intro J hJ
    have ⟨hIJ, hJK⟩ := Finset.mem_filter.mp hJ
    have hJI := quotient_product I J ((divisors_membership I J).mp hIJ)
    rw [divisors_membership, ← cancel_ideal_le K.property, hKI, ← hJI]
    exact Ideal.mul_mono_right hJK
  have hinv : ∀ Q ∈ Spec.divisors (Spec.quotient I K),
      Spec.quotient I Q ∈ (Spec.divisors I).filter (fun J => J.val ≤ K.val) := by
    intro Q hQ
    have hQ' := (divisors_membership _ _).mp hQ
    have hIQ := (quotient_le I K).trans hQ'
    refine Finset.mem_filter.mpr ⟨(divisors_membership _ _).mpr (quotient_le I Q), ?_⟩
    rw [← cancel_ideal_le Q.property, quotient_product I Q hIQ, ← hKI, mul_comm K.val Q.val]
    exact Ideal.mul_mono_left hQ'
  calc
    _ = ∑ Q ∈ Spec.divisors (Spec.quotient I K), idealMobius Q := by
      refine Finset.sum_nbij' (Spec.quotient I) (Spec.quotient I) hmaps hinv ?_ ?_ (fun _ _ => rfl)
      · intro J hJ
        exact quotient_twice ((divisors_membership _ _).mp (Finset.mem_filter.mp hJ).1)
      · intro Q hQ
        exact quotient_twice ((quotient_le I K).trans ((divisors_membership _ _).mp hQ))
    _ = _ := by
      let L := Spec.quotient I K
      have h := mobius_divisor_sum L
      rw [finsum_eq_sum_of_support_subset (s := Spec.divisors L) _
        (fun Q hQ => (divisors_membership L Q).mpr (by
          by_contra hle
          exact hQ (ite_eq_right hle)))] at h
      have htop : L.val = ⊤ ↔ K = I := by
        constructor
        · intro ht
          apply Subtype.ext
          change L.val * K.val = I.val at hKI
          rwa [ht, ← Ideal.one_eq_top, one_mul] at hKI
        · rintro rfl
          exact (Submodule.colon_eq_top_iff_subset _).mpr le_rfl
      rw [← if_congr htop rfl rfl, ← h]
      exact Finset.sum_congr rfl (fun Q hQ => (ite_eq_left ((divisors_membership L Q).mp hQ)).symm)

theorem mobius_inversion : Spec.mobius_inversion := by
  classical
  intro R _ f g hg I
  symm
  calc
    _ = ∑ J ∈ Spec.divisors I, ∑ K ∈ Spec.divisors I,
        if J.val ≤ K.val then idealMobius (Spec.quotient I J) • f K else 0 := by
      apply Finset.sum_congr rfl
      intro J hJ
      have hJ' := (divisors_membership _ _).mp hJ
      have hs : Spec.divisors J = (Spec.divisors I).filter (fun K => J.val ≤ K.val) := by
        ext K
        simp only [divisors_membership, Finset.mem_filter]
        exact ⟨fun h => ⟨hJ'.trans h, h⟩, And.right⟩
      rw [hg J, Finset.smul_sum, hs, Finset.sum_filter]
    _ = ∑ K ∈ Spec.divisors I, (if K = I then (1 : ℤ) else 0) • f K := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro K hK
      rw [← Finset.sum_filter, ← Finset.sum_smul,
        sum_interval_mobius I K ((divisors_membership _ _).mp hK)]
    _ = f I := by
      simp [ite_smul, Finset.sum_ite_eq']

theorem embedding_coordinates : Spec.embedding_coordinates := embedding_apply

theorem ideal_norm_index : Spec.ideal_norm_index := SexticIdealSizes.norm_index

theorem ideal_norm_mul : Spec.ideal_norm_mul := by
  intro I J K hK
  change Nat.card (Integer ⧸ K.val) = _
  rw [hK]
  exact normCard_mul I.property J.property

theorem character_power : Spec.character_power := by
  classical
  intro moduli S I hS hI j x
  split_ifs with hx
  · exact Symbols.symbol_power_of_unit 6 I j x hx
  · exact (symbol_nonunit moduli S I hS hI j x).mpr hx

theorem sixth_power_free : Spec.sixth_power_free := by
  classical
  intro b
  constructor
  · intro hb P hP hP6
    have hle := (Eis.valuation_le_iff P.val b hP P.property 6).mpr hP6
    exact (not_lt_of_ge hle) (hb P.val)
  · intro hb P
    by_cases hP : P.IsPrime ∧ P ≠ ⊥
    · exact Nat.lt_of_not_ge (fun h =>
        hb ⟨P, hP.2⟩ hP.1 ((Eis.valuation_le_iff P b hP.1 hP.2 6).mp h))
    · simp [idealValuation, hP]

theorem simultaneous_fixed_characters : Spec.simultaneous_fixed_characters := by
  intro moduli S hS
  obtain ⟨M, hM, hm⟩ := ZFixed.modulus moduli S hS
  obtain ⟨hfin, hrep, _⟩ := ZFixed.representatives moduli S M hm hS hM
  refine ⟨M, hm, hM, hfin, hrep, ZFixed.characters moduli S M hm hS hM, ?_⟩
  intro q hq ψ
  exact SexticNormCharacter.norm_character ψ (hM.2.2.2.1 _ hq)

end

end ShiftLimits.Analytic.Eisenstein
