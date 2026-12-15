import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdeals
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZRadial

namespace OrdinaryV89.SexticIdeals

open LocalUniformity.Eisenstein

noncomputable section

/-- The complex embedding of the normalized generator used in Appendix B. -/
def idealElement : Spec.idealElementType := Spec.idealElementValue

/-- An ideal counted by a starred sum avoids the excluded primes and is squarefree. -/
def IsStarred : Spec.starType := Spec.starValue

def coefficientExclusions : Spec.coefficientExclusionsType := Spec.coefficientExclusionsValue

def IsRadialMajorant : Spec.majorantType := Spec.majorantValue

def SieveBound : Spec.sieveBoundType := Spec.sieveBoundValue

def ScaleBound : Spec.scaleBoundType := EpsilonBound

theorem coefficient_exclusions_valid : Spec.coefficientExclusionsValid := by
  intro c hc moduli hmoduli hsupport
  let x : Integer := ((6 * c : ℕ) : Integer)
  have hx : x ≠ 0 := by
    intro h
    have hcast : ((6 * c : ℕ) : ℤ) = 0 := congrArg (fun a : Integer => a.re) h
    exact (Nat.mul_ne_zero (by decide : (6 : ℕ) ≠ 0) hc.ne') (by exact_mod_cast hcast)
  let I : NonzeroIdeal := ⟨principal x, fun h => hx (Ideal.span_singleton_eq_bot.mp h)⟩
  refine ⟨hmoduli, (Eis.prime_ideal_factorization I).1.subset ?_, ?_, ?_⟩
  · rintro P ⟨hne, hp, p, _, hdiv, hpP⟩
    have hxP : x ∈ P := by
      obtain ⟨k, hk⟩ := hdiv
      change ((6 * c : ℕ) : Integer) ∈ P
      rw [hk, Nat.cast_mul, mul_comm]
      exact P.mul_mem_left (k : Integer) hpP
    have hle : I.val ≤ P ^ 1 := by
      simpa [I, principal, Ideal.span_le] using hxP
    have hv := (Eis.valuation_le_iff P I hp hne 1).2 hle
    exact Function.mem_support.mpr (Nat.ne_of_gt hv)
  · rintro P ⟨hne, hp, _⟩
    exact ⟨hne, hp⟩
  · intro P hne hp h
    refine ⟨hne, hp, ?_⟩
    rcases h with htwo | hthree | ⟨M, hM, hle⟩
    · exact ⟨2, by decide, dvd_mul_of_dvd_left (by decide : 2 ∣ 6) c, htwo⟩
    · exact ⟨3, by decide, dvd_mul_of_dvd_left (by decide : 3 ∣ 6) c, hthree⟩
    · exact hsupport M hM P hp hle

theorem ideal_element_norm : Spec.idealElementNorm := by
  intro I
  have hg := (Eis.normalized_generator_spec I).1.1
  have hn : normalizedGenerator I ≠ 0 := fun h =>
    I.property (hg.symm.trans (Ideal.span_singleton_eq_bot.mpr h))
  simpa [Spec.idealElementValue, idealNorm, hg] using
    (Eis.norm_index (normalizedGenerator I) hn).symm

theorem good_symbol_nonunit : Spec.goodSymbolNonunit := by
  intro moduli S I hS hI j x
  apply Symbols.symbol_nonunit 6 I j x (Or.inr (Or.inr rfl))
  intro P hp hle h6
  change (6 : Integer) ∈ P.val at h6
  have hmem : (2 : Integer) ∈ P.val ∨ (3 : Integer) ∈ P.val :=
    hp.mem_or_mem (by simpa only [show (2 : Integer) * 3 = 6 by decide] using h6)
  apply hI P.val _ hle
  exact hS.2.2.2 P.val P.property hp (hmem.imp id Or.inl)

theorem sextic_prime_lift : Spec.sexticPrimeLift := by
  intro P hp h6 x hx
  let r := Ideal.Quotient.mk P.val x
  have hr : r ≠ 0 := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hroot := (Symbols.residue_root 6 P (Or.inr (Or.inr rfl)) hp h6).2 r hr
  refine ⟨residueRoot 6 P r, ?_, fun u hu => (hroot u).mp ⟨hu.1, hu.2.1⟩⟩
  obtain ⟨hpow, hred⟩ := (hroot (residueRoot 6 P r)).2 rfl
  exact ⟨hpow, hred, by simp [localSymbolPower, hx, residueSymbol, r]⟩

theorem gauss_sum_formula : Spec.gaussSumFormula := by
  intro I _ j r hr
  exact Symbols.normalized_gauss_eq_sum I j r hr

theorem coefficient_formula : Spec.coefficientFormula := fun _ => rfl

theorem radial_majorant_exists : Spec.majorantExists := Radial.majorant

theorem radial_majorant_fourier_vanishes : Spec.majorantFourierVanishes := by
  intro Φ f CΦ h w hw
  obtain ⟨_, _, _, _, hf, hs⟩ := h
  obtain ⟨_, _, hradial, _⟩ := Radial.transform (fun s => (Φ s : ℂ)) f hf
  rw [hradial w]
  by_contra hn
  have ht : normSquared w ∈ tsupport (RadialSpec.profile (fourier f)) :=
    subset_closure (Function.mem_support.mpr hn)
  have hnonneg : normSquared w ∈ Set.Ici 0 := sq_nonneg ‖w‖
  exact (not_le_of_gt hw) (hs ⟨hnonneg, ht⟩).2

theorem normalized_generator_spec : Spec.normalizedGeneratorStatement :=
  Eis.normalized_generator_spec

theorem normalized_generator_primary : Spec.normalizedGeneratorPrimaryStatement :=
  Eis.normalized_generator_primary

theorem normalized_generator_ramified : Spec.normalizedGeneratorRamifiedStatement :=
  Eis.normalized_generator_ramified

theorem normalized_generator_mul : Spec.normalizedGeneratorMultiplicativeStatement :=
  Eis.normalized_generator_mul

theorem prime_ideal_factorization : Spec.primeFactorizationStatement :=
  Eis.prime_ideal_factorization

theorem mobius_divisor_sum : Spec.mobiusSumStatement := Eis.mobius_divisor_sum

theorem sextic_prime_order : Spec.sexticPrimeOrderStatement := Symbols.residue_symbol_order

theorem sextic_good_powers : Spec.sexticGoodPowersStatement := Symbols.symbol_good_powers

theorem residue_phase_mk : Spec.residuePhaseOnRepresentativesStatement :=
  Symbols.residue_phase_mk

theorem fixed_modulus_exists : Spec.fixedModulusStatement := ZFixed.modulus

theorem fixed_primary_representatives : Spec.fixedPrimaryRepresentativesStatement :=
  ZFixed.representatives

theorem phase_dual : Spec.phaseDualStatement :=
  LocalUniformity.Eisenstein.phase_dual

end

end OrdinaryV89.SexticIdeals
