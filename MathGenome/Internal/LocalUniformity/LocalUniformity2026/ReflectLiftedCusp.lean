import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ReflectLiftedCusp
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Kub
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZLocalReflection
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZResidue
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols
import Batteries.Tactic.OpenPrivate

open scoped BigOperators ContDiff

namespace LocalUniformity.Eisenstein.ReflectLiftedCusp

open ZMaskSpec (localWeight shift)
open ZLocalReflectionSpec
open KubSpec (Group level reduce W)
open ZMellinSpec (CuspExpansion)
open Classical

noncomputable section

open ReflectLiftedCuspSpec

open private W_ne_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Kub
open private norm_phase residue_root_spec from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

set_option allowUnsafeReducibility true in
attribute [local reducible] ZMaskSpec.movingPrimes

noncomputable def residueUnit_conditional : residueUnitType :=
  @residueUnit

noncomputable def localPhase_conditional : localPhaseType :=
  @localPhase

noncomputable def localMultiplier_conditional : localMultiplierType :=
  @localMultiplier

noncomputable def fixedUnit_conditional : fixedUnitType :=
  @fixedUnit

noncomputable def levelUnit_conditional : levelUnitType :=
  @levelUnit

noncomputable def cuspWeight_conditional : cuspWeightType :=
  @cuspWeight

noncomputable def cuspNumerator_conditional : cuspNumeratorType :=
  @cuspNumerator

noncomputable def cuspPhase_conditional : cuspPhaseType :=
  @cuspPhase

private theorem embedding_nonzero {h : Integer} (hn : h ≠ 0) : embedding h ≠ 0 :=
  fun he => hn (embedding_injective (he.trans (map_zero embedding).symm))

private theorem generator_nonzero (I : NonzeroIdeal) : normalizedGenerator I ≠ 0 := by
  intro h
  have he := (Eis.normalized_generator_spec I).1.1
  rw [h, principal, Ideal.span_singleton_eq_bot.mpr rfl] at he
  exact I.property he.symm

private theorem residue_field (P : NonzeroIdeal) (hp : P.val.IsPrime) :
    P.val.IsMaximal := (Residue.prime_residue P hp).1

private theorem good_six {moduli S} (hs : ValidExclusions moduli S)
    {P : NonzeroIdeal} (hp : P.val.IsPrime) (hps : P.val ∉ S) : (6 : Integer) ∉ P.val := by
  intro h
  rw [show (6 : Integer) = 2 * 3 by decide] at h
  exact hps (hs.2.2.2 P.val P.property hp ((hp.mem_or_mem h).elim (fun h₂ => Or.inl h₂) (fun h₃ => Or.inr (Or.inl h₃))))

private theorem good_level {moduli S} (hs : ValidExclusions moduli S)
    {P : NonzeroIdeal} (hp : P.val.IsPrime) (hps : P.val ∉ S) : level ∉ P.val := by
  intro hr
  have hram : ramifiedInteger ∈ P.val := hp.mem_of_pow_mem _ hr
  have hsq := P.val.pow_mem_of_mem hram 2 (by decide)
  have h3 : (3 : Integer) ∈ P.val := by
    have he : ramifiedInteger ^ 2 = -(3 : Integer) := by decide
    rwa [he, Ideal.neg_mem_iff] at hsq
  exact hps (hs.2.2.2 P.val P.property hp (Or.inr (Or.inl h3)))

private theorem generator_not_mem {P Q : NonzeroIdeal} (hp : P.val.IsPrime)
    (hq : Q.val.IsPrime) (hne : Q ≠ P) : normalizedGenerator Q ∉ P.val := by
  intro h
  have hle : Q.val ≤ P.val := (Eis.normalized_generator_spec Q).1.1 ▸
    (Ideal.span_singleton_le_iff_mem _).mpr h
  exact hne (Subtype.ext ((residue_field Q hq).eq_of_le hp.ne_top hle))

private theorem complement_not_mem {s : Finset NonzeroIdeal} {P : NonzeroIdeal}
    (hp : P.val.IsPrime) (hprime : ∀ Q ∈ s, Q.val.IsPrime) :
    complementaryProduct s P ∉ P.val := by
  classical
  let : P.val.IsPrime := hp
  intro hm
  have hx := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [complementaryProduct, activeProduct, map_prod, Finset.prod_eq_zero_iff] at hx
  obtain ⟨Q, hQ, hzero⟩ := hx
  obtain ⟨hne, hQs⟩ := Finset.mem_erase.mp hQ
  exact generator_not_mem hp (hprime Q hQs) hne (Ideal.Quotient.eq_zero_iff_mem.mp hzero)

private theorem norm_localWeight_two {P : NonzeroIdeal} (hp : P.val.IsPrime)
    (h6 : (6 : Integer) ∉ P.val) {v : Integer ⧸ P.val} (hv : v ≠ 0) :
    ‖localWeight P 2 v‖ = 1 := by
  have hroot := (residue_root_spec (Or.inr (Or.inr rfl)) hp h6 hv).1
  have he : residueSymbol 6 P v ^ (6 : ℕ) = 1 := by
    simpa only [residueSymbol, map_pow, map_one] using congrArg embedding hroot
  rw [localWeight, ite_eq_right hv, norm_pow, Complex.norm_eq_one_of_pow_eq_one he (by decide), one_pow]

private theorem local_conj_inverse {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ :=
  (Complex.inv_eq_conj hz).symm

private theorem mem_frequencySupport {ι : Type*} [Fintype ι] {Q : ι → Type*}
    [∀ i, Zero (Q i)] (x : ∀ i, Q i) (i : ι) :
    i ∈ frequencySupport x ↔ x i ≠ 0 := by simp [frequencySupport]

private theorem generator_dvd_sub (P : NonzeroIdeal) {a b : Integer}
    (he : Ideal.Quotient.mk P.val a = Ideal.Quotient.mk P.val b) :
    normalizedGenerator P ∣ a - b := by
  have hm := (Ideal.Quotient.mk_eq_mk_iff_sub_mem a b).mp he
  rw [← (Eis.normalized_generator_spec P).1.1, principal, Ideal.mem_span_singleton] at hm
  exact hm

private theorem activeFamily_congr {S w s} {r r' : NonzeroIdeal → Integer}
    (hr : ActiveFamily S w s r)
    (h : ∀ P ∈ s, Ideal.Quotient.mk P.val (r' P) = Ideal.Quotient.mk P.val (r P)) :
    ActiveFamily S w s r' := by
  intro P hp
  obtain ⟨hprime, hbad, hw, hn⟩ := hr P hp
  exact ⟨hprime, hbad, hw, fun hz => hn (Ideal.Quotient.eq_zero_iff_mem.mp
    ((h P hp).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hz)))⟩

private theorem coe_residueUnit {P : NonzeroIdeal} (hp : P.val.IsPrime)
    {x : Integer ⧸ P.val} (hx : x ≠ 0) :
    (residueUnit x : Integer ⧸ P.val) = x := by
  let : P.val.IsMaximal := residue_field P hp
  let : Field (Integer ⧸ P.val) := Ideal.Quotient.field _
  rw [residueUnit, dite_eq_left (isUnit_iff_ne_zero.mpr hx), IsUnit.unit_spec]

private theorem coe_fixedUnit {S : Set (Ideal Integer)} {L cF : Integer}
    (hs : FixedSpec.Supported S L) (hc : cF ∣ L) {s : Finset NonzeroIdeal}
    {P : NonzeroIdeal} (hp : P.val.IsPrime) (hgood : P.val ∉ S)
    (hprime : ∀ Q ∈ s, Q.val.IsPrime) :
    (fixedUnit cF s P : Integer ⧸ P.val) = Ideal.Quotient.mk P.val
      (cF * complementaryProduct s P) := by
  apply coe_residueUnit hp
  intro hz
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp hz
  rcases hp.mem_or_mem hmem with hc' | hprod
  · exact hgood (hs.2 _ hp (Ideal.mem_of_dvd P.val hc hc'))
  · exact complement_not_mem hp hprime hprod

private theorem determinant_column_dvd (g : Group) :
    g.val 1 0 ∣ g.val 0 0 * g.val 1 1 - 1 := by
  refine ⟨g.val 0 1, ?_⟩
  have hg := g.property
  rw [Matrix.det_fin_two] at hg
  linear_combination hg

theorem norm_localMultiplier : norm_localMultiplierStatement := by
  intro moduli S hS P hp hs u R v h
  let : P.val.IsMaximal := residue_field P hp
  let : Field (Integer ⧸ P.val) := Ideal.Quotient.field _
  have he := norm_localWeight_two hp (good_six hS hp hs) ((u * v).isUnit.ne_zero)
  rw [localMultiplier, norm_mul, norm_inv, ← Units.val_mul, he]
  simp [localPhase, residuePhase, norm_phase]

theorem cuspWeight_ne_zero : cuspWeight_ne_zeroStatement := by
  intro g
  apply W_ne_zero
  unfold KubSpec.Primitive
  refine ⟨g.val 0 1, g.val 1 1, ?_⟩
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  simpa [sub_eq_add_neg, mul_comm, add_comm] using hd

theorem active_shift_period : active_shift_periodStatement := by
  intro S w F inst x ℓ₀ aF cF e hcF he hL hℓ₀ r hr
  classical
  let r' (P : ZMaskSpec.movingPrimes S w) :=
    if P ∈ frequencySupport x then r P.val else (0 : Integer)
  have he' (P : ZMaskSpec.movingPrimes S w) :
      normalizedGenerator P.val ∣ Quotient.out (x P) - r' P := by
    apply generator_dvd_sub
    change Quotient.mk _ (Quotient.out (x P)) = _
    rw [Quotient.out_eq]
    by_cases hP : P ∈ frequencySupport x
    · simp only [r', ite_eq_left hP, hr P hP]
    · have h0 : x P = 0 := not_ne_iff.mp (mt (mem_frequencySupport x P).mpr hP)
      rw [h0]
      simp [r', hP]
  choose b hb using he'
  refine ⟨∑ P, b P, ?_⟩
  have hdiv (P : ZMaskSpec.movingPrimes S w) :
      embedding (Quotient.out (x P)) / embedding (normalizedGenerator P.val) =
        embedding (r' P) / embedding (normalizedGenerator P.val) + embedding (b P) := by
    have h : Quotient.out (x P) = r' P + normalizedGenerator P.val * b P := by
      linear_combination hb P
    rw [h, map_add, map_mul]
    field_simp [embedding_nonzero (generator_nonzero P.val)]
  unfold shift
  dsimp only [Prod.fst, Prod.snd]
  simp only [finsum_eq_sum_of_fintype, hL, hℓ₀, map_mul, mul_div_mul_right _ _ (embedding_nonzero he),
    hdiv, Finset.sum_add_distrib, map_sum]
  suffices H : (∑ P, embedding (r' P) / embedding (normalizedGenerator P.val)) =
      ∑ P ∈ frequencySupport x, embedding (r P.val) / embedding (normalizedGenerator P.val) by
    rw [H]
    have HS := Finset.sum_map (frequencySupport x)
      (⟨Subtype.val, Subtype.val_injective⟩ : ZMaskSpec.movingPrimes S w ↪ NonzeroIdeal)
      (fun P => embedding (r P) / embedding (normalizedGenerator P))
    refine (congrArg (fun q : ℂ => embedding aF / embedding cF + (q + ∑ P, embedding (b P))) HS.symm).trans ?_
    exact (add_assoc _ _ _).symm
  rw [frequencySupport, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro P _
  by_cases hp : P ∈ frequencySupport x
  · simp [r', hp, (mem_frequencySupport x P).mp hp]
  · simp [r', hp, not_ne_iff.mp (mt (mem_frequencySupport x P).mpr hp)]

theorem choose_active_lifts : choose_active_liftsStatement := by
  intro S w inst x
  classical
  let move := (⟨Subtype.val, Subtype.val_injective⟩ :
    ZMaskSpec.movingPrimes S w ↪ NonzeroIdeal)
  let s := (frequencySupport x).map move
  have h (P : NonzeroIdeal) (hp : P ∈ s) :
      ∃ Q ∈ frequencySupport x, move Q = P := Finset.mem_map.mp hp
  choose Q hQ hval using h
  let r (P : NonzeroIdeal) := if hp : P ∈ s then Quotient.out (x (Q P hp)) else 0
  have hz (P : ZMaskSpec.movingPrimes S w) (hp : P ∈ frequencySupport x) :
      r P.val = Quotient.out (x P) := by
    have he : move P ∈ s := Finset.mem_map.mpr ⟨P, hp, rfl⟩
    rw [show r P.val = Quotient.out (x (Q P.val he)) by
      exact dite_eq_left he]
    rw [move.injective (hval P.val he)]
  refine ⟨r, fun P hp => ?_, fun P hp => ?_⟩
  · obtain ⟨P', hp', rfl⟩ := Finset.mem_map.mp hp
    refine ⟨P'.property.1, P'.property.2.1, P'.property.2.2, fun hh => ?_⟩
    have hn := (Ideal.Quotient.eq_zero_iff_mem.mpr hh :
      Ideal.Quotient.mk P'.val.val (r P'.val) = 0)
    rw [hz P' hp'] at hn
    exact (mem_frequencySupport x P').mp hp' ((Quotient.out_eq (x P')).symm.trans hn)
  · rw [hz P hp]
    exact Quotient.out_eq _

theorem scale_cuspExpansion : scale_cuspExpansionStatement := by
  intro θ g g₀ hθ hg d hd
  obtain ⟨C, b, hC, ⟨hs, hbound⟩, hder, hexp⟩ := hd
  let A := star (cuspWeight g / cuspWeight g₀)
  refine ⟨‖A‖ * C, A * b, mul_nonneg (norm_nonneg _) hC, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h hh hs'
    simp [hs h hh hs']
  · intro u m n b hn hns hb
    rw [norm_mul, mul_assoc ‖A‖, mul_assoc ‖A‖]
    exact mul_le_mul_of_nonneg_left (hbound u m n b hn hns hb) (norm_nonneg _)
  · intro ε hε n
    obtain ⟨M, hM, hmajor⟩ := hder ε hε n
    refine ⟨fun h => ‖A‖ * M h, hM.mul_left _, fun h p hp => ?_⟩
    -- An invertible scalar commutes with all iterated derivatives.
    have hA : A ≠ 0 := star_ne_zero.mpr
      (div_ne_zero (cuspWeight_ne_zero g) (cuspWeight_ne_zero g₀))
    let E : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.lsmul ℝ ℂ A) (ContinuousLinearMap.lsmul ℝ ℂ A⁻¹)
      (fun z => by change A⁻¹ * (A * z) = z; simp [hA])
      (fun z => by change A * (A⁻¹ * z) = z; simp [hA])
    let f := fun q => d h.val * ZTranslatesSpec.mode h.val q
    have he : (fun q => (A * d h.val) * ZTranslatesSpec.mode h.val q) = E ∘ f :=
      funext fun q => mul_assoc _ _ _
    rw [he, E.iteratedFDeriv_comp_left]
    have hm : E.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDeriv ℝ n f p) = A • iteratedFDeriv ℝ n f p := by
      ext v
      rfl
    rw [hm, norm_smul]
    exact mul_le_mul_of_nonneg_left (hmajor h p hp) (norm_nonneg _)
  · exact ZLocalReflection.transport θ hθ g g₀ hg b d hexp

theorem lifted_cusp : lifted_cuspStatement := by
  intro moduli S hS L w aF cF t hL hR hcF hac s g₀ hmat
  classical
  -- The cubic scalar is fixed before the residue representatives are chosen.
  let ρ := Ideal.Quotient.mk (principal (fixedModulus L ^ 2)) (activeProduct s)
  obtain ⟨B, hB, hkub⟩ := ZLocalReflection.kubota_factor moduli S hS L aF cF hL hR hcF hac ρ
  refine ⟨star (B / cuspWeight g₀), by rw [norm_star, norm_div, hB, one_div], ?_⟩
  intro r hr
  obtain ⟨r', hrr⟩ := ZLocalReflection.lift_active S w L hL hR s r hr
  have hr' := activeFamily_congr hr (fun P hp => (hrr P hp).1)
  have hl' (P) (hp : P ∈ s) := (hrr P hp).2
  obtain ⟨g, hga, hgc, hgg, hgt⟩ := hmat r' hr' hl'
  obtain ⟨hc, _, hfrac⟩ :=
    ZLocalReflection.reduced_shift moduli S hS w L aF cF hL hcF hac s r' hr'
  refine ⟨r', g, hrr, hgc, hgc ▸ hc, ?_, hgg, fun h => ?_⟩
  · simpa only [cuspNumerator, hga, hgc] using hfrac
  let u := fun P => fixedUnit cF s P
  let R := levelUnit
  let v := fun P : NonzeroIdeal => residueUnit (Ideal.Quotient.mk P.val (r P))
  have hu (P) (hp : P ∈ s) : (u P : Integer ⧸ P.val) =
      Ideal.Quotient.mk P.val (cF * complementaryProduct s P) :=
    coe_fixedUnit hL hcF (hr P hp).1 (hr P hp).2.1 (fun Q hQ => (hr Q hQ).1)
  have hv (P) (hp : P ∈ s) : (v P : Integer ⧸ P.val) =
      Ideal.Quotient.mk P.val (r P) :=
    coe_residueUnit (hr P hp).1 (fun hz => (hr P hp).2.2.2 (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  have hR' (P) (hp : P ∈ s) : (R P : Integer ⧸ P.val) = Ideal.Quotient.mk P.val level :=
    coe_residueUnit (hr P hp).1 (fun hz => good_level hS (hr P hp).1 (hr P hp).2.1
      (Ideal.Quotient.eq_zero_iff_mem.mp hz))
  have hδ : denominator cF s ∣ numerator aF cF s r' * g.val 1 1 - 1 := by
    rw [← hga, ← hgc]
    exact determinant_column_dvd g
  have ht : level * cF ∣ activeProduct s * t - g.val 1 1 := by
    exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hgt)
  have hphase :=
    ZLocalReflection.additive_crt moduli S hS w L aF cF hL hR hcF hac s r' hr' _ t hδ ht u v R
      (fun P hp => ⟨hu P hp, (hv P hp).trans (hrr P hp).1.symm, hR' P hp⟩) h
  have hw := hkub w s r' hr' hl' rfl
  have hphase' : cuspPhase g h = fixedAdditiveFactor cF t h * ∏ P ∈ s, localPhase P (u P) (R P) (v P) h := by
    rw [cuspPhase, hgc, ← map_mul, ← map_neg, ← map_mul]
    exact hphase
  have hw' : cuspWeight g = B * ∏ P ∈ s, localWeight P 2 ((u P : Integer ⧸ P.val) * (v P : Integer ⧸ P.val)) := by
    rw [cuspWeight, hgc, hga, hw]
    congr 1
    apply Finset.prod_congr rfl
    intro P hp
    rw [hu P hp, hv P hp, map_mul, (hrr P hp).1]
  rw [hw', hphase', mul_div_right_comm, star_mul, star_prod]
  let A (P : NonzeroIdeal) := star (localWeight P 2 ((u P : Integer ⧸ P.val) * (v P : Integer ⧸ P.val)))
  let B' (P : NonzeroIdeal) := localPhase P (u P) (R P) (v P) h
  have hP : ∏ P ∈ s, (A P * B' P) = ∏ P ∈ s, localMultiplier P (u P) (R P) (v P) h := by
    apply Finset.prod_congr rfl
    intro P hp
    let : P.val.IsMaximal := residue_field P (hr P hp).1
    let : Field (Integer ⧸ P.val) := Ideal.Quotient.field _
    have hnorm := norm_localWeight_two (hr P hp).1
      (good_six hS (hr P hp).1 (hr P hp).2.1) ((u P * v P).isUnit.ne_zero)
    simp only [A, B', localMultiplier, ← Units.val_mul, local_conj_inverse hnorm]
  rw [Finset.prod_mul_distrib] at hP
  rw [← hP]
  ring

theorem lifted_fourier_cusp : lifted_fourier_cuspStatement := by
  intro moduli S hS w F inst ℓ₀ aF cF e t hL hR hcF he hac hden hnum s g₀ hmat
  have hdiv : cF ∣ normalizedGenerator F := ⟨e, hden⟩
  obtain ⟨K, hK, hmatrix⟩ :=
    lifted_cusp hS hL hR hdiv hac s g₀ hmat
  refine ⟨K, hK, fun x hx => ?_⟩
  subst s
  obtain ⟨r, hr, hrx⟩ := choose_active_lifts x
  obtain ⟨r', g, hres, hc, hc0, hfraction, hg, hphase⟩ := hmatrix r hr
  have hmem (P : ZMaskSpec.movingPrimes S w) (hp : P ∈ frequencySupport x) :
      P.val ∈ activePrimes x := Finset.mem_map.mpr ⟨P, hp, rfl⟩
  have hrx' (P : ZMaskSpec.movingPrimes S w) (hp : P ∈ frequencySupport x) :
      Ideal.Quotient.mk P.val.val (r' P.val) = x P :=
    (hres P.val (hmem P hp)).1.trans (hrx P hp)
  obtain ⟨b, hb⟩ := active_shift_period x ℓ₀ aF cF e hcF he hden hnum r' hrx'
  refine ⟨r', g, b, hrx', fun P hp => (hres P hp).2, hc, hc0, ?_, hg, fun h => ?_⟩
  · rw [hfraction]
    exact hb
  · rw [hphase]
    congr 1
    rw [show activePrimes x =
      (frequencySupport x).map (⟨Subtype.val, Subtype.val_injective⟩ :
        ZMaskSpec.movingPrimes S w ↪ NonzeroIdeal) from rfl, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro P hp
    change localMultiplier P.val _ _ (residueUnit (Ideal.Quotient.mk P.val.val (r P.val))) h =
      localMultiplier P.val _ _ (residueUnit (x P)) h
    rw [hrx P hp]
    rfl

def residueUnit : residueUnitType :=
  @ReflectLiftedCuspSpec.residueUnit

def localPhase : localPhaseType :=
  @ReflectLiftedCuspSpec.localPhase

def localMultiplier : localMultiplierType :=
  @ReflectLiftedCuspSpec.localMultiplier

def fixedUnit : fixedUnitType :=
  @ReflectLiftedCuspSpec.fixedUnit

def levelUnit : levelUnitType :=
  @ReflectLiftedCuspSpec.levelUnit

def cuspWeight : cuspWeightType :=
  @ReflectLiftedCuspSpec.cuspWeight

def cuspNumerator : cuspNumeratorType :=
  @ReflectLiftedCuspSpec.cuspNumerator

def cuspPhase : cuspPhaseType :=
  @ReflectLiftedCuspSpec.cuspPhase

end
end LocalUniformity.Eisenstein.ReflectLiftedCusp
