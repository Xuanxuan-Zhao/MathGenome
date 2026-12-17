import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.VectorRecovery
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleTight
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleDecode
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Extract
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set TopologicalSpace
open scoped Classical ENNReal Topology
open ArithmeticShiftLaws.ResidueSpecs ArithmeticShiftLaws.ResidueQuotientSpec

namespace ArithmeticShiftLaws.VectorRecovery

open CoreSpec RetainedModuleSpec ScaleDecodeSpec ScaleTablesSpec ShiftLawSpec
open StableSpanSpec PhaseClassSpec RecoverDilatesSpec VectorRecoverySpec
open ExtractSpec (TightLaws)
open ShiftLimits.ProcessSpec (marginal shiftedRow)

noncomputable section


open private probability_map_comp from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private residue_marginal from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleDecode
open private residueNatDvd leValuationDivides from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleTables

private theorem prefix_mass (N : ℕ) (hN : 0 < N) (S : Set ℕ) :
    (uniformPrefix N hN : Measure ℕ) S =
      (N : ℝ≥0∞)⁻¹ * ((S ∩ Icc 1 N).ncard : ℝ≥0∞) := by
  change ProbabilityTheory.uniformOn (Icc 1 N) S = _
  have hp : Measure.count (Icc 1 N : Set ℕ) = (N : ℝ≥0∞) := by
    rw [← Finset.coe_Icc, Measure.count_apply_finset]
    simp [Nat.card_Icc]
  have hf : (S ∩ Icc 1 N).Finite := (finite_Icc _ _).subset inter_subset_right
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.of_discrete, hp, Measure.count_apply_finite _ hf,
    Set.ncard_eq_toFinset_card _ hf]

private theorem tightScaleReading {A : Type*} [CommRing A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] (V : ℕ → A) (hV : IsMultiplicative V)
    {r : ℕ} (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (N : ℕ → ℕ+) (hN : IsCutoffSequence (fun i => (N i).val))
    (ht : IsTight _ hN (fun i => observe V (L i))) (c d : ℕ+) :
    IsTight _ hN (fun i => ScaleReadingsSpec.scaleReading c d (observe V (L i))) := by
  intro ε hε
  have reading_eq (i n : ℕ) :
      ScaleReadingsSpec.scaleReading c d (observe V (L i)) n =
        if d.val ∣ n then observe V (L i) (c.val * n / d.val) else 0 :=
    scaleReading_eq (observe V (L i)) c d n
  have hc : (0 : ℝ) < c.val := by exact_mod_cast c.pos
  have hC : (1 : ℝ) ≤ c.val := by exact_mod_cast c.pos
  have ht' := tight_enlargedPrefix V hV _ hN L ht (c.val : ℝ) hC
  obtain ⟨K, hK⟩ := ht' (ε / c.val) (div_pos hε hc)
  refine ⟨max 0 K, fun i => ?_⟩
  let m := (N i).val
  let S : Set ℕ := {n | max 0 K < ‖ScaleReadingsSpec.scaleReading c d (observe V (L i)) n‖}
  let T : Set ℕ := {n | K < ‖observe V (L i) n‖}
  have H := hK i
  change (uniformPrefix ⌊(c.val : ℝ) * ((N i).val : ℝ)⌋₊ _ : Measure ℕ) T < _ at H
  have hfloor : ⌊(c.val : ℝ) * ((N i).val : ℝ)⌋₊ = c.val * m := by
    rw [← Nat.cast_mul, Nat.floor_natCast]
  simp only [hfloor] at H
  have hcards : (S ∩ Icc 1 m).ncard ≤ (T ∩ Icc 1 (c.val * m)).ncard := by
    apply ncard_le_ncard_of_injOn (fun n => c.val * (n / d.val))
    · rintro n ⟨hn, hlo, hhi⟩
      change max 0 K < ‖ScaleReadingsSpec.scaleReading c d (observe V (L i)) n‖ at hn
      rw [reading_eq] at hn
      have hd : d.val ∣ n := by
        by_contra hd
        rw [ite_eq_right hd, norm_zero] at hn
        exact (not_lt_of_ge (le_max_left _ _)) hn
      rw [ite_eq_left hd, Nat.mul_div_assoc _ hd] at hn
      have hq : 0 < n / d.val := Nat.div_pos (Nat.le_of_dvd hlo hd) d.pos
      exact ⟨(le_max_right 0 K).trans_lt hn,
        Nat.mul_pos c.pos hq, Nat.mul_le_mul_left _ ((Nat.div_le_self _ _).trans hhi)⟩
    · intro a ha b hb hab
      have hd (n) (hn : n ∈ S ∩ Icc 1 m) : d.val ∣ n := by
        by_contra hh
        have hx := hn.1
        change max 0 K < ‖ScaleReadingsSpec.scaleReading c d (observe V (L i)) n‖ at hx
        rw [reading_eq, ite_eq_right hh, norm_zero] at hx
        exact (not_lt_of_ge (le_max_left _ _)) hx
      have he := Nat.eq_of_mul_eq_mul_left c.pos hab
      calc
        a = a / d.val * d.val := (Nat.div_mul_cancel (hd a ha)).symm
        _ = b := he ▸ Nat.div_mul_cancel (hd b hb)
  change (uniformPrefix m _ : Measure ℕ) S < _
  rw [prefix_mass] at H ⊢
  have hc₀ : (c.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast c.ne_zero
  calc
    _ ≤ (m : ℝ≥0∞)⁻¹ * ((T ∩ Icc 1 (c.val * m)).ncard : ℝ≥0∞) := by gcongr
    _ = (c.val : ℝ≥0∞) *
          ((↑(c.val * m) : ℝ≥0∞)⁻¹ * ((T ∩ Icc 1 (c.val * m)).ncard : ℝ≥0∞)) := by
      rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl hc₀) (Or.inl (by simp)), ← mul_assoc, ← mul_assoc,
        ENNReal.mul_inv_cancel hc₀ (by simp), one_mul]
    _ < (c.val : ℝ≥0∞) * ENNReal.ofReal (ε / c.val) :=
      ENNReal.mul_lt_mul_right hc₀ (by simp) H
    _ = _ := by
      rw [← ENNReal.ofReal_natCast c.val, ← ENNReal.ofReal_mul hc.le]
      congr 1
      field_simp

private theorem tight_prod {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y]
    (laws : ℕ → ProbabilityMeasure (X × Y))
    (hf : TightLaws (fun i => (laws i).map Prod.fst))
    (hs : TightLaws (fun i => (laws i).map Prod.snd)) : TightLaws laws := by
  apply IsTightMeasureSet.prodMk
  · simpa only [TightLaws, Measure.fst, ← range_comp, Function.comp_def,
      ProbabilityMeasure.toMeasure_map] using hf
  · simpa only [TightLaws, Measure.snd, ← range_comp, Function.comp_def,
      ProbabilityMeasure.toMeasure_map] using hs

private theorem polishPi {ι X : Type*} [Countable ι] [TopologicalSpace X] [PolishSpace X] :
    PolishSpace (ι → X) := by
  have : IsCompletelyMetrizableSpace (ι → X) := IsCompletelyMetrizableSpace.pi_countable
  infer_instance

private theorem tight_ordinary_coordinate {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y]
    [MeasurableSpace Y] [BorelSpace Y] (N : ℕ → ℕ+)
    (hN : IsCutoffSequence (fun i => (N i).val)) (default : Y) (rows : ℕ → ℕ → Y)
    (ht : IsTight _ hN rows) (h : ℤ) :
    TightLaws (fun i => marginal h (ordinaryEmpiricalLaw default (rows i) (N i))) :=
  Extract.tightTranslate N _ hN.2
    ((Extract.tightNormTails N default rows hN.2).mp ht) h

theorem extraction : extractionStatement := by
  intro A _ _ _ W D G V r hV L xiDefault default N Q hN hG hQ hW hred ht
  have hxi : ∀ (C : ℝ) (hC : 1 ≤ C),
      IsTight _ (enlargedCutoff _ hN C hC) (fun i n => coordinates D G V (xi D G V L i n)) :=
    fun C hC => scaleTight V hV _ hQ W hW D G hG hred r _ hN L ht C hC _
      (Module.finBasis ℂ (M D G V))
  refine ⟨hxi, ?_⟩
  let laws := empiricalLaw D G V L xiDefault default N
  have hz : TightLaws (fun i => (laws i).map Prod.fst) := by
    rw [TightLaws, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    exact fun ε _ => ⟨univ, isCompact_univ, by simp⟩
  have hx : TightLaws (fun i => (laws i).map (fun x => x.2.1)) := by
    apply Extract.tightCountableProduct
    intro h
    have ht₁ := hxi 1 le_rfl
    simp only [one_mul, Nat.floor_natCast] at ht₁
    convert tight_ordinary_coordinate N hN (coordinates D G V xiDefault)
      (fun i n => coordinates D G V (xi D G V L i n)) ht₁ h using 1
    funext i
    unfold laws empiricalLaw marginal
    unfold ordinaryEmpiricalLaw ShiftLawSpec.ordinaryEmpiricalLaw
    simp only [
      ShiftLimits.ProcessSpec.empiricalLaw, probability_map_comp _ (measurable_of_countable _)
        (measurable_pi_apply _), probability_map_comp _ (measurable_of_countable _)
        measurable_snd.fst, Function.comp_def]
    have he : (fun n : ℕ => (sample D G V L xiDefault default i n).2.1 h) =
        (fun n => shiftedRow (signedExtension (coordinates D G V xiDefault)
          (fun n => coordinates D G V (xi D G V L i n))) n h) := by
      funext n
      simp only [sample, shiftedRow, CoreSpec.signedExtension]
      split <;> rfl
    rw [he]
    rfl
  have hy : TightLaws (fun i => (laws i).map (fun x => x.2.2)) := by
    apply Extract.tightCountableProduct
    rintro ⟨h, c, d⟩
    convert tight_ordinary_coordinate N hN (default c d)
      (fun i => ScaleReadingsSpec.scaleReading c d (observe V (L i)))
        (tightScaleReading V hV L N hN ht c d) h using 1
    funext i
    unfold laws empiricalLaw marginal
    unfold ordinaryEmpiricalLaw ShiftLawSpec.ordinaryEmpiricalLaw
    simp only [
      ShiftLimits.ProcessSpec.empiricalLaw, probability_map_comp _ (measurable_of_countable _)
        (measurable_pi_apply _), probability_map_comp _ (measurable_of_countable _)
        measurable_snd.snd, Function.comp_def]
    rfl
  have hj : TightLaws laws := by
    apply tight_prod laws hz
    apply tight_prod
    · simpa only [probability_map_comp _ measurable_snd measurable_fst, Function.comp_def] using hx
    · simpa only [probability_map_comp _ measurable_snd measurable_snd, Function.comp_def] using hy
  refine ⟨hj, ?_⟩
  let : PolishSpace OrdinaryV89.ProfiniteInt :=
    inferInstanceAs (PolishSpace (∀ p : Nat.Primes, OrdinaryV89.PrimeIntegers p))
  let : PolishSpace (Coordinates D G V (r := r)) := by
    change PolishSpace (Fin (Module.finrank ℂ (M D G V)) → Fin r → ℂ)
    infer_instance
  let : PolishSpace (ℤ → Coordinates D G V (r := r)) := polishPi
  let : PolishSpace ((ℤ → Coordinates D G V (r := r)) ×
      (ℤ × ℕ+ × ℕ+ → Fin r → ℂ)) := inferInstance
  let : PolishSpace (JointSpace D G V (r := r)) := by
    change PolishSpace (OrdinaryV89.ProfiniteInt × (ℤ → Coordinates D G V (r := r)) ×
      (ℤ × ℕ+ × ℕ+ → Fin r → ℂ))
    infer_instance
  let : BorelSpace (JointSpace D G V (r := r)) := by
    change BorelSpace (OrdinaryV89.ProfiniteInt × (ℤ → Coordinates D G V (r := r)) ×
      (ℤ × ℕ+ × ℕ+ → Fin r → ℂ))
    let : SecondCountableTopology OrdinaryV89.ProfiniteInt := inferInstance
    exact Prod.borelSpace
  constructor
  · obtain ⟨φ, μ, hφ, hμ⟩ := Extract.probabilitySubsequence laws hj
    exact ⟨μ, φ, hφ, hN.2.comp hφ.tendsto_atTop, hμ⟩
  intro Y _ _ _ _ f hf ν hν
  obtain ⟨φ, hφ, hφN, hφlim⟩ := hν
  have hjφ : TightLaws (laws ∘ φ) := hj.subset (by
    rintro _ ⟨i, rfl⟩
    exact ⟨φ i, rfl⟩)
  obtain ⟨ψ, μ, hψ, hμ⟩ := Extract.probabilitySubsequence (laws ∘ φ) hjφ
  refine ⟨μ, ⟨φ ∘ ψ, hφ.comp hψ, hφN.comp hψ.tendsto_atTop, hμ⟩, ?_⟩
  exact Extract.preserveMarginal (laws ∘ φ) μ ν f ψ hf hψ hφlim hμ

open private unitValue_coe primesThrough mem_primesThrough from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleTables

private def primeSupport (n : ℕ) : Finset Nat.Primes :=
  n.primeFactors.subtype Nat.Prime

private theorem factorization_eq_zero_off {n : ℕ} {p : Nat.Primes}
    (hp : p ∉ primeSupport n) : n.factorization p.val = 0 :=
  Finsupp.notMem_support_iff.mp fun h =>
    hp (Finset.mem_subtype.mpr (Nat.support_factorization n ▸ h))

private def stripDenominator (P : Finset Nat.Primes) (z : profiniteIntValue) : ℕ+ :=
  ⟨residuePrimePart P z, Finset.prod_pos fun p _ => pow_pos p.property.pos _⟩

private theorem strip_factorization (P : Finset Nat.Primes) (z : profiniteIntValue) (p : Nat.Primes) :
    (stripDenominator P z).val.factorization p.val =
      if p ∈ P then valuationValue p z else 0 := by
  change (∏ q ∈ P, q.val ^ valuationValue q z).factorization p.val = _
  rw [Nat.factorization_prod_apply (fun q _ => pow_ne_zero _ q.property.ne_zero)]
  trans ∑ q ∈ P, if q = p then valuationValue p z else 0
  · apply Finset.sum_congr rfl
    intro q _
    rw [Nat.factorization_pow, q.property.factorization]
    by_cases h : q = p
    · subst q
      simp
    · have hv : q.val ≠ p.val := fun he => h (Subtype.ext he)
      simp [h, Ne.symm hv]
  · simp

private theorem strip_divides (P : Finset Nat.Primes) (z : profiniteIntValue) :
    let d := stripDenominator P z
    letI : NeZero d.val := ⟨d.ne_zero⟩
    dividesValue d.val z := by
  let d := stripDenominator P z
  let : NeZero d.val := ⟨d.ne_zero⟩
  let a := (residueValue d.val z).val
  have hdiv : d.val ∣ a := by
    change (∏ p ∈ P, p.val ^ valuationValue p z) ∣ a
    apply Finset.prod_dvd_of_isRelPrime
    · intro p _ q _ hpq
      exact Nat.coprime_iff_isRelPrime.mp
        (((Nat.coprime_primes p.property q.property).mpr
          (fun h => hpq (Subtype.ext h))).pow _ _)
    · intro p hp
      let k := valuationValue p z
      have hpd : p.val ^ k ∣ d.val := Finset.dvd_prod_of_mem _ hp
      have hz := leValuationDivides (p := p) (z := z) (k := k) le_rfl
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      calc
        (a : ZMod (p.val ^ k)) = ZMod.castHom hpd (ZMod (p.val ^ k)) (a : ZMod d.val) :=
          (map_natCast (ZMod.castHom hpd (ZMod (p.val ^ k))) a).symm
        _ = 0 := by
          change ZMod.castHom hpd (ZMod (p.val ^ k))
            (((residueValue d.val z).val : ℕ) : ZMod d.val) = 0
          rw [ZMod.natCast_zmod_val, residueCompatible _ _ hpd z]
          exact hz
  exact (ZMod.natCast_zmod_val (residueValue d.val z)).symm.trans
    ((ZMod.natCast_eq_zero_iff _ _).mpr hdiv)

variable {A : Type*} [CommRing A] [Algebra ℂ A]
  {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
  (V : ℕ → A) {r : ℕ}

private def projectedValue (c : ℕ+) : M D G V :=
  ⟨(e D G : A) * V c.val, Submodule.mem_map.mpr
    ⟨V c.val, Submodule.subset_span ⟨c.val, c.pos, rfl⟩, rfl⟩⟩

/- After stripping all primes in P, the decoder has the same coefficient as
at the integer denominator itself. -/
set_option maxHeartbeats 700000 in
private theorem decode_strip (Q P : Finset Nat.Primes) (hQP : Q ⊆ P)
    (hV : IsMultiplicative V) (hG : IsMultiplicative G)
    (hQ : IsStablePrimeSet V (Q.image fun p => p.val))
    (hred : ∀ n, 0 < n → (G n : A) = primeReducedMap V (Q.image fun p => p.val) n)
    (z : profiniteIntValue) (hz : ∀ p, z p ≠ 0)
    (hP : Function.mulSupport (removedFactor D G z) ⊆ (P : Set Nat.Primes))
    (c : ℕ+) (hcP : primeSupport c.val ⊆ P) (ξ : E D G V r) :
    let d := stripDenominator P z
    decode D G V Q c d z ξ =
      evaluate D G V ξ ((e D G : A) * V c.val *
        (embed D G (↑((unitValue D G (H D G d.val))⁻¹) : B D G) : A)) := by
  let d := stripDenominator P z
  let : NeZero d.val := ⟨d.ne_zero⟩
  let : NeZero c.val := ⟨c.ne_zero⟩
  let t : Divisible d.val := ⟨z, strip_divides P z⟩
  let zn : Divisible d.val := ⟨(d.val : profiniteIntValue),
    (residueNatDvd d.val d.val).mpr dvd_rfl⟩
  let w := rescale c.val d.val t
  have hwn : rescale c.val d.val zn = (c.val : profiniteIntValue) := by
    have h := ResidueQuotient.rescaleNat c.val d.val d.val dvd_rfl
    simpa [Nat.div_self d.pos] using h
  have hp (p : Nat.Primes) (h : p ∈ P) :
      valuationValue p w = c.val.factorization p.val := by
    have he := ResidueQuotient.rescaleValuation c.val d.val t p (hz p)
    rw [strip_factorization P z p, ite_eq_left h] at he
    change (valuationValue p w : ℤ) = _ at he
    change (valuationValue p w : ℤ) =
      (valuationValue p z : ℤ) + (c.val.factorization p.val : ℤ) -
      (valuationValue p z : ℤ) at he
    omega
  have hp' (p : Nat.Primes) (h : p ∉ P) :
      valuationValue p w = valuationValue p z := by
    have he := ResidueQuotient.rescaleValuation c.val d.val t p (hz p)
    rw [strip_factorization P z p, ite_eq_right h,
      factorization_eq_zero_off (fun hc => h (hcP hc))] at he
    change (valuationValue p w : ℤ) = (valuationValue p z : ℤ) + 0 - 0 at he
    omega
  have valNat (p : Nat.Primes) (n : ℕ) :
      valuationValue p (n : profiniteIntValue) = n.factorization p.val :=
    ComplexShiftLimits.ResidueSampling.valuationNatCast p n
  have hprime : residuePrimePart Q w = residuePrimePart Q (c.val : profiniteIntValue) := by
    apply Finset.prod_congr rfl
    intro p h
    rw [hp p (hQP h), valNat]
  have hs := RetainedModule.split W D G hG
  have hremoved : residueRemoved D G w = residueRemoved D G (c.val : profiniteIntValue) := by
    apply congrArg finprod
    funext p
    by_cases hm : p ∈ P
    · simp only [removedFactor, hp p hm, valNat]
    · have hr : removedFactor D G z p = 1 := by
        by_contra h
        exact hm (hP h)
      simpa [removedFactor, hp' p hm, valNat,
        factorization_eq_zero_off (fun hc => hm (hcP hc)), hs.2.1.1] using hr
  have hratio : scaleRatio D G c.val d.val t = scaleRatio D G c.val d.val zn := by
    unfold scaleRatio
    apply Finset.prod_congr rfl
    intro p _
    let q : Nat.Primes := ⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩
    have hq : q ∈ P := by
      by_contra hnot
      have ha := factorization_eq_zero_off (fun hc => hnot (hcP hc))
      have hb := strip_factorization P z q
      rw [ite_eq_right hnot] at hb
      have hmem : (c.val * d.val).factorization q.val ≠ 0 :=
        Finsupp.mem_support_iff.mp ((Nat.support_factorization (c.val * d.val)).symm ▸ p.property)
      rw [Nat.factorization_mul c.ne_zero d.ne_zero, Finsupp.add_apply] at hmem
      exact hmem (show c.val.factorization q.val + d.val.factorization q.val = 0 by rw [ha, hb, add_zero])
    change unitValue D G (H D G (q.val ^ valuationValue q w)) /
        unitValue D G (H D G (q.val ^ valuationValue q z)) =
      unitValue D G (H D G (q.val ^ valuationValue q (rescale c.val d.val zn))) /
        unitValue D G (H D G (q.val ^ valuationValue q (d.val : profiniteIntValue)))
    rw [hwn, hp q hq, valNat q c.val, valNat q d.val,
      strip_factorization P z q, ite_eq_left hq]
  have hratioNat : scaleRatio D G c.val d.val zn =
      unitValue D G (H D G c.val) / unitValue D G (H D G d.val) := by
    have h := ScaleTables.ratioNat D G hG c.val d.val d.val c.pos d.pos dvd_rfl
    simpa [Nat.div_self d.pos] using h
  let S := Q.image (fun p => p.val)
  have hparts := primeParts_spec S c.val hQ.1 c.pos
  have hv : V c.val = V (primePart S c.val) * (G c.val : A) := by
    rw [hred c.val c.pos]
    change V c.val = V (primePart S c.val) * V (PrimePartsSpec.primeFreePart S c.val)
    rw [← hV.2 _ _ hparts.1 hparts.2.1 hparts.2.2.2.2.1, hparts.2.2.2.2.2]
  have harg :
      coefficient D G V (primePart S c.val)
        (R D G c.val * ↑(unitValue D G (H D G c.val) / unitValue D G (H D G d.val))) =
      (e D G : A) * V c.val *
        (embed D G (↑((unitValue D G (H D G d.val))⁻¹) : B D G) : A) := by
    let b : B D G := ↑((unitValue D G (H D G d.val))⁻¹)
    change coefficient D G V (primePart S c.val)
        (R D G c.val * ↑(unitValue D G (H D G c.val) / unitValue D G (H D G d.val))) =
      (e D G : A) * V c.val * (embed D G b : A)
    have hprod : R D G c.val *
        ↑(unitValue D G (H D G c.val) / unitValue D G (H D G d.val)) =
        project D G (G c.val) * b := by
      rw [div_eq_mul_inv, Units.val_mul, unitValue_coe D G _ (hs.2.2.1 _),
        hs.2.2.2.1 _ c.pos, ← mul_assoc, mul_comm (R D G c.val)]
    have hemul (a b : B D G) : embed D G (a * b) = embed D G a * embed D G b :=
      RetainedModule.embed_mul D G a b
    have heproj (w : W) : embed D G (project D G w) = e D G * w :=
      RetainedModule.embed_project D G w
    rw [coefficient, hprod, hemul, Subalgebra.coe_mul,
      ← mul_assoc, heproj, Subalgebra.coe_mul, hv]
    have he : (e D G : A) * (e D G : A) = (e D G : A) := by
      change ((embed D G (1 : B D G) : W) : A) * (embed D G 1 : A) = _
      rw [← Subalgebra.coe_mul, ← hemul, one_mul]
      rfl
    calc
      _ = ((e D G : A) * e D G) * (V (primePart S c.val) * G c.val) *
          (embed D G b : A) := by ac_rfl
      _ = _ := by rw [he]
  change decode D G V Q c d z ξ = _
  unfold decode
  rw [dite_eq_left t.property]
  change evaluate D G V ξ
    (coefficient D G V (residuePrimePart Q w)
      (residueRemoved D G w * (scaleRatio D G c.val d.val t : B D G))) = _
  rw [hprime, hremoved, hratio, hratioNat, ScaleTables.primePartNat,
    ScaleTables.removedNat D G hG _ c.pos, harg]

private theorem projectedValue_spans :
    Submodule.span ℂ (range (projectedValue D G V)) = ⊤ := by
  apply Submodule.map_injective_of_injective (M D G V).injective_subtype
  rw [Submodule.map_subtype_top, Submodule.map_span]
  conv_rhs => unfold M; rw [Submodule.map_span]
  congr 1
  ext a
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨V c.val, ⟨c.val, c.pos, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨projectedValue D G V ⟨n, hn⟩, mem_range_self _, rfl⟩

private def actionEquiv {M' : Type*} [AddCommGroup M'] [Module ℂ M']
    (act : B D G →+* Module.End ℂ M') (u : (B D G)ˣ) : M' ≃ₗ[ℂ] M' :=
  LinearEquiv.ofLinearMap (f := act ↑u) (g := act ↑(u⁻¹))
    (show act ↑u * act ↑(u⁻¹) = 1 by rw [← map_mul, Units.mul_inv, map_one])
    (show act ↑(u⁻¹) * act ↑u = 1 by rw [← map_mul, Units.inv_mul, map_one])

variable [FiniteDimensional ℂ A]

private theorem measurable_countable_choice {Z K Y : Type*}
    [MeasurableSpace Z] [MeasurableSpace K] [MeasurableSingletonClass K] [Countable K]
    [MeasurableSpace Y] (index : Z → K) (f : K → Z → Y)
    (hi : Measurable index) (hf : ∀ k, Measurable (f k)) :
    Measurable (fun z => f (index z) z) :=
  (measurable_from_prod_countable_left (f := fun x : Z × K => f x.2 x.1) hf).comp
    (measurable_id.prodMk hi)

private theorem measurable_basis_coordinates {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ (M D G V)) (c : ι → ℕ+) (d : ℕ+) :
    Measurable (fun y : Readings r => coordinates D G V
      (b.constr ℂ (fun i => y (c i) d))) := by
  apply Measurable.of_eval
  intro j
  change Measurable (fun y : Readings r =>
    (b.constr ℂ (fun i => y (c i) d)) (Module.finBasis ℂ (M D G V) j))
  simp only [Module.Basis.constr_apply_fintype]
  apply Finset.measurable_sum
  intro i _
  have hy : Measurable (fun y : Readings r => y (c i) d) :=
    (measurable_pi_apply d).comp (measurable_pi_apply (c i))
  exact (measurable_const : Measurable (fun _ : Readings r =>
    b.equivFun (Module.finBasis ℂ (M D G V) j) i)).smul hy

local instance : MeasurableSpace ℕ+ := inferInstanceAs (MeasurableSpace {n : ℕ // 0 < n})

local instance : MeasurableSingletonClass ℕ+ :=
  inferInstanceAs (MeasurableSingletonClass {n : ℕ // 0 < n})

omit [FiniteDimensional ℂ A] in
private theorem selectPrimeSet (base : Finset Nat.Primes) (hG : IsMultiplicative G) :
    ∃ selected : profiniteIntValue → Finset Nat.Primes,
      (∀ z, base ⊆ selected z) ∧
      Measurable (fun z => stripDenominator (selected z) z) ∧
      ∀ᵐ z ∂haarValue, Function.mulSupport (removedFactor D G z) ⊆
        (selected z : Set Nat.Primes) := by
  let P (k : ℕ) := base ∪ primesThrough k
  let good (k : ℕ) (z : profiniteIntValue) :=
    Function.mulSupport (removedFactor D G z) ⊆ (P k : Set Nat.Primes)
  have hm (k : ℕ) : MeasurableSet {z | good k z} := by
    have he : {z | good k z} = ⋂ p : Nat.Primes, (valuationValue p) ⁻¹'
        {n : ℕ | p ∉ P k → R D G (p.val ^ n) = 1} := by
      ext z
      simp only [good, mem_ofPred_eq, mem_iInter, mem_preimage, Function.mulSupport_subset_iff']
      rfl
    rw [he]
    exact MeasurableSet.iInter fun p => ComplexShiftLimits.measurableValuation p
      MeasurableSet.of_discrete
  have hex (z : profiniteIntValue) : ∃ k, good k z ∨ ¬ ∃ k, good k z := by
    by_cases h : ∃ k, good k z
    · obtain ⟨k, hk⟩ := h
      exact ⟨k, Or.inl hk⟩
    · exact ⟨0, Or.inr h⟩
  -- The fallback makes the choice total on residues with infinite removed support.
  let cut z := Nat.find (hex z)
  have hmcut : Measurable cut := by
    apply measurable_find
    intro k
    have he : {x | good k x ∨ ¬∃ j, good j x} =
        {x | good k x} ∪ (⋃ j, {x | good j x})ᶜ := by
      ext x
      simp
    rw [he]
    exact (hm k).union (MeasurableSet.iUnion hm).compl
  let selected z := P (cut z)
  have hmdenom : Measurable (fun z => stripDenominator (selected z) z) := by
    have hfixed (k : ℕ) : Measurable (stripDenominator (P k)) := by
      apply Measurable.subtype_mk
      exact Finset.measurable_prod _ fun p _ =>
        (measurable_of_countable (fun n : ℕ => p.val ^ n)).comp
          (ComplexShiftLimits.measurableValuation p)
    exact measurable_countable_choice cut (fun k => stripDenominator (P k)) hmcut hfixed
  refine ⟨selected, fun _ _ hp => Finset.mem_union_left _ hp, hmdenom, ?_⟩
  filter_upwards [ScaleTables.finiteSupport D G hG] with z hfinite
  have hexgood : ∃ k, good k z := by
    refine ⟨hfinite.toFinset.sup Subtype.val, fun p hp => ?_⟩
    exact Finset.mem_union_right _ ((mem_primesThrough _ _).mpr
      (Finset.le_sup (hfinite.mem_toFinset.mpr hp)))
  exact (Nat.find_spec (hex z)).resolve_right (not_not_intro hexgood)

private theorem exists_projected_basis :
    ∃ (m : ℕ) (b : Module.Basis (Fin m) ℂ (M D G V)) (c : Fin m → ℕ+),
      ∀ i, projectedValue D G V (c i) = b i := by
  let b := Module.Basis.ofSpan (projectedValue_spans D G V).ge
  have hu (i : _) : ∃ c, projectedValue D G V c = b i :=
    show b i ∈ range (projectedValue D G V) from
      Module.Basis.ofSpan_subset (projectedValue_spans D G V).ge (mem_range_self i)
  choose c hc using hu
  let fi := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 _ _)
  let f := @Fintype.equivFin _ fi
  refine ⟨_, b.reindex f, c ∘ f.symm, fun i => ?_⟩
  rw [Module.Basis.reindex_apply]
  exact hc (f.symm i)

set_option maxHeartbeats 650000 in
private theorem recoveryMap (Q : Finset Nat.Primes)
    (hV : IsMultiplicative V) (hG : IsMultiplicative G)
    (hQ : IsStablePrimeSet V (Q.image fun p => p.val))
    (hW : W.toSubmodule = primeAvoidingSpan V (Q.image fun p => p.val))
    (hred : ∀ n, 0 < n → (G n : A) = primeReducedMap V (Q.image fun p => p.val) n) :
    ∃ recover : profiniteIntValue × Readings r → Coordinates D G V (r := r),
      Measurable recover ∧
      ∀ᵐ z ∂haarValue, ∀ ξ : E D G V r,
        recover (z, fun c d => decode D G V Q c d z ξ) = coordinates D G V ξ := by
  obtain ⟨m, b, c, hc⟩ := exists_projected_basis D G V
  let base := Q ∪ Finset.univ.biUnion (fun i => primeSupport (c i).val)
  obtain ⟨selected, hbase, hmdenom, hselected⟩ := selectPrimeSet D G base hG
  let denom z := stripDenominator (selected z) z
  let S : Finset ℕ := Q.image (fun p : Nat.Primes => p.val)
  have hq : ArithmeticShiftLaws.IsStablePrimeSet V S := hQ
  have hw : W.toSubmodule = ArithmeticShiftLaws.primeAvoidingSpan V S := hW
  let action := RetainedModule.action D G V S hV hq hw
  let act : B D G →+* Module.End ℂ (M D G V) := action
  let transformed (d : ℕ+) : Module.Basis (Fin m) ℂ (M D G V) := b.map
    (actionEquiv D G act ((unitValue D G (H D G d.val))⁻¹))
  let lin (d : ℕ+) (y : Readings r) : E D G V r :=
    (transformed d).constr ℂ (fun i => y (c i) d)
  let recover (zy : profiniteIntValue × Readings r) : Coordinates D G V (r := r) :=
    coordinates D G V (lin (denom zy.1) zy.2)
  have hmrecover : Measurable recover := by
    have hmfixed (d : ℕ+) : Measurable (fun y => coordinates D G V (lin d y)) :=
      measurable_basis_coordinates D G V (r := r) (transformed d) c d
    have hf (d : ℕ+) : Measurable (fun zy : profiniteIntValue × Readings r =>
        coordinates D G V (lin d zy.2)) := (hmfixed d).comp measurable_snd
    exact measurable_countable_choice (fun zy : profiniteIntValue × Readings r => denom zy.1)
      (fun d zy => coordinates D G V (lin d zy.2)) (hmdenom.comp measurable_fst) hf
  refine ⟨recover, hmrecover, ?_⟩
  filter_upwards [ResidueQuotient.coordinatesNonzero, hselected] with z hz hgood ξ
  change coordinates D G V (lin (denom z) _) = coordinates D G V ξ
  apply congrArg (coordinates D G V)
  apply (transformed (denom z)).ext
  intro i
  rw [show lin (denom z) (fun c d => decode D G V Q c d z ξ) (transformed (denom z) i) =
      decode D G V Q (c i) (denom z) z ξ from
    (transformed (denom z)).constr_basis ℂ _ i]
  have hQsubset : Q ⊆ selected z := fun p hp => hbase z (Finset.mem_union_left _ hp)
  have hcsubset : primeSupport (c i).val ⊆ selected z := fun p hp =>
    hbase z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hp⟩))
  rw [decode_strip D G V Q (selected z) hQsubset hV hG hQ hred z hz hgood (c i) hcsubset]
  have hx : ((transformed (denom z) i : M D G V) : A) =
      (e D G : A) * V (c i).val *
        (embed D G (↑((unitValue D G (H D G (denom z).val))⁻¹) : B D G) : A) := by
    change ((b i : M D G V) : A) * _ = _
    rw [← hc i]
    rfl
  rw [← hx]
  simp [evaluate]

theorem interrecovery : interrecoveryStatement := by
  intro A _ _ _ W D G V Q r hV hG hQ hW hred
  obtain ⟨recover, hm, hinv⟩ := recoveryMap D G V (r := r) Q hV hG hQ hW hred
  refine ⟨recover, hm, ?_⟩
  intro L xiDefault default N μ hlim
  obtain ⟨φ, _, hφ⟩ := hlim
  have hf : IsPrefixLimitAlong (N ∘ φ)
      (empiricalLaw D G V (L ∘ φ) xiDefault default (N ∘ φ)) μ := hφ
  have hdec := ScaleDecode.recovery D G V Q hV hG hQ hW hred
    (L ∘ φ) xiDefault default (N ∘ φ) μ hf
  have hmar := residue_marginal D G V (L ∘ φ) xiDefault default (N ∘ φ) μ hf
  have hsite (h : ℤ) :
      ∀ᵐ x ∂(μ : Measure (JointSpace D G V (r := r))), ∀ ξ : E D G V r,
        recover (translateValue h x.1, fun c d => decode D G V Q c d (translateValue h x.1) ξ) =
          coordinates D G V ξ := by
    have ht : MeasurePreserving (translateValue h) haarValue haarValue :=
      ResidueLimits.translationInvariant (diagonalValue h)
    have hh := hinv
    rw [← ht.map_eq] at hh
    have him := ae_of_ae_map ht.measurable.aemeasurable hh
    rw [← hmar] at him
    exact ae_of_ae_map measurable_fst.aemeasurable him
  constructor
  · filter_upwards [hdec, ae_all_iff.mpr hsite] with x hx hr h
    refine ⟨hx h, ?_⟩
    have he : (fun c d => x.2.2 (h, c, d)) =
        (fun c d => decode D G V Q c d (translateValue h x.1) (ofCoordinates D G V (x.2.1 h))) :=
      funext fun c => funext fun d => hx h c d
    rw [he, hr h]
    funext j
    exact ((Module.finBasis ℂ (M D G V)).constr_basis ℂ (x.2.1 h) j).symm
  · intro hempty
    have hsub := (RetainedModule.empty V W D G r hempty).2.2.1
    filter_upwards [hdec] with x hx
    constructor
    · funext h j
      have hzero : ofCoordinates D G V (x.2.1 h) = 0 := hsub.elim _ _
      have he := congrArg (fun ξ : E D G V r => ξ (Module.finBasis ℂ (M D G V) j)) hzero
      simpa [ofCoordinates, Module.Basis.constr_basis] using he
    · funext p
      obtain ⟨h, c, d⟩ := p
      change x.2.2 (h, c, d) = 0
      rw [hx]
      exact (ScaleDecode.decode_eq_zero_of_isEmpty D G V hempty _ Q c d _).2

theorem zeroAlgebra : zeroAlgebraStatement := by
  intro A _ _ _ V r L i n c d
  have h : ∀ m, observe V (L i) m = 0 := fun m => by
    change L i (V m) = 0
    rw [Subsingleton.elim (V m) 0, map_zero]
  rw [show ScaleReadingsSpec.scaleReading c d (CoreSpec.observe V (L i)) n =
    (if d.val ∣ n then observe V (L i) (c.val * n / d.val) else 0) from
      scaleReading_eq (CoreSpec.observe V (L i)) c d n]
  simp [h]

end
end ArithmeticShiftLaws.VectorRecovery
