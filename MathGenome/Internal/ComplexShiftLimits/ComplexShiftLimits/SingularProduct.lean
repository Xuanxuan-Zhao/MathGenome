import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.AffineFactors
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.SingularProduct
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ComplexShiftLimits.SingularProduct

open SingularProductSpec

noncomputable section

private theorem affine_continuous {k : ℕ} (forms : AffineForms k) (j : Fin k) :
    Continuous (profiniteAffineArgument forms j) :=
  (continuous_const.mul continuous_id).add continuous_const

private theorem affine_residue {k q : ℕ} [NeZero q] (forms : AffineForms k)
    (j : Fin k) (z : ProfiniteInt) :
    residue q (profiniteAffineArgument forms j z) =
      ((forms.slope j : ℕ) : ZMod q) * residue q z + (forms.intercept j : ZMod q) := by
  simp [AffineFactorsSpec.profiniteAffineArgument, ResidueSpec.diagonal]

theorem affineValuationTail : affineValuationTailStatement := by
  intro k forms j p hp a
  let q := p.val ^ a
  let _ : NeZero q := ⟨pow_ne_zero _ p.property.ne_zero⟩
  have hu : IsUnit ((forms.slope j : ℕ) : ZMod q) :=
    (ZMod.isUnit_iff_coprime _ _).2
      (((p.property.coprime_iff_not_dvd).2 hp).symm.pow_right _)
  obtain ⟨u, hu⟩ := hu
  let b : ZMod q := forms.intercept j
  let r : ZMod q := ↑u⁻¹ * (-b)
  have heq : {z | (a : WithTop ℤ) ≤ extendedValuation p (profiniteAffineArgument forms j z)} =
      {z | residue q z = r} := by
    ext z
    change (a : WithTop ℤ) ≤ extendedValuation p (profiniteAffineArgument forms j z) ↔
      residue q z = r
    rw [leExtendedValuationIffResidueZero, affine_residue, ← hu]
    change (↑u : ZMod q) * residue q z + b = 0 ↔ residue q z = ↑u⁻¹ * (-b)
    rw [add_eq_zero_iff_eq_neg]
    constructor
    · intro h
      simpa [← mul_assoc] using congrArg (fun x : ZMod q => (↑u⁻¹ : ZMod q) * x) h
    · intro h
      rw [h, ← mul_assoc]
      simp
  rw [heq]
  simpa only [q, Nat.cast_pow] using OrdinaryV89.ProfiniteInt.haar_residue_mass q r

theorem affineValuationsFinite : affineValuationsFiniteStatement := by
  intro k forms
  apply ae_all_iff.2
  intro j
  apply ae_all_iff.2
  intro p
  let L := profiniteAffineArgument forms j
  have hn : ∀ z, extendedValuation p (L z) = ⊤ ↔ L z p = 0 := by
    intro z
    constructor
    · intro h
      by_contra h'
      change ResidueSpec.extendedValuation p (L z) = ⊤ at h
      rw [extendedValuationOfNonzero p _ h'] at h
      exact WithTop.coe_ne_top h
    · exact extendedValuationAtZero p (L z)
  by_cases h : ∃ w, L w p = 0
  · obtain ⟨w, hw⟩ := h
    have hpres := ResidueHaar.translationInvariant (-w)
    have hzero : ∀ᵐ z ∂residueHaar, z p ≠ 0 := by
      filter_upwards [ResidueBasics.valuationsFinite] with z hz
      simpa [ResidueSpec.translate, ResidueSpec.diagonal] using
        (fun (he : (translate 0 z) p = 0) =>
          hz p 0 (extendedValuationAtZero p (translate 0 z) he))
    filter_upwards [hpres.quasiMeasurePreserving.ae hzero] with z hz
    intro he
    have hs : (((forms.slope j : ℕ) : ℤ) : OrdinaryV89.PrimeIntegers p) ≠ 0 := by
      exact_mod_cast (forms.slope j).ne_zero
    have hzw : z p = w p := by
      have he' := (hn z).1 he
      change (((forms.slope j : ℕ) : ℤ) : OrdinaryV89.PrimeIntegers p) * z p +
        (forms.intercept j : OrdinaryV89.PrimeIntegers p) = 0 at he'
      change (((forms.slope j : ℕ) : ℤ) : OrdinaryV89.PrimeIntegers p) * w p +
        (forms.intercept j : OrdinaryV89.PrimeIntegers p) = 0 at hw
      exact mul_left_cancel₀ hs (add_right_cancel (he'.trans hw.symm))
    exact hz (show -w p + z p = 0 by rw [hzw, neg_add_cancel])
  · exact ae_of_all _ fun z hz => h ⟨z, (hn z).1 hz⟩

theorem affineUntwisted_atOne {k : ℕ} {q₀ : ShiftSpec.Positive}
    (row : AffineRow k q₀) (χ : Fin k → ModelCharacter) (t : Fin k → ℝ) (j : Fin k) :
    affineUntwisted row χ t j 1 = 1 := by
  change row.functions j 1 * star ((ResidueSpec.characterStar (χ j) 1 : Circle) : ℂ) *
    ((ShiftSpec.twist (-t j) 1 : Circle) : ℂ) = 1
  simp [row.atOne, ShiftLimits.Phase.one_apply]

theorem norm_affineUntwisted_le_one {k : ℕ} {q₀ : ShiftSpec.Positive}
    (row : AffineRow k q₀) (χ : Fin k → ModelCharacter) (t : Fin k → ℝ)
    (j : Fin k) (n : ShiftSpec.Positive) : ‖affineUntwisted row χ t j n‖ ≤ 1 := by
  simpa [affineUntwisted, AffineFactorsSpec.affineUntwisted, norm_mul] using row.bounded j n

theorem affineSmallPrimeFactors : affineSmallPrimeFactorsStatement := by
  intro k q₀ forms row χ t Y
  let F (j : Fin k) (z : ProfiniteInt) :=
    (localCharacter (χ j) (profiniteAffineArgument forms j z) : ℂ) *
      profiniteSmallPrimePart Y (affineUntwisted row χ t j) (profiniteAffineArgument forms j z)
  have hF (j : Fin k) : Measurable (F j) ∧ ∀ z, ‖F j z‖ ≤ 1 := by
    constructor
    · apply Measurable.mul
      · exact Circle.measurable_coe.comp
          ((measurableLocalCharacter (χ j)).comp (affine_continuous forms j).measurable)
      · apply Finset.measurable_prod
        intro p _
        exact (measurable_of_countable (fun v : ℕ => affineUntwisted row χ t j (affinePrimePower p v))).comp
          ((measurableValuation p).comp (affine_continuous forms j).measurable)
    · intro z
      simp only [F, norm_mul, Circle.norm_coe, one_mul]
      apply (Finset.norm_prod_le _ _).trans
      apply Finset.prod_le_one₀
      · intro p _
        positivity
      · intro p _
        exact norm_affineUntwisted_le_one row χ t j _
  have hw : Measurable (profiniteAffineWeight row) := by
    let _ : NeZero (q₀ : ℕ) := ⟨q₀.ne_zero⟩
    exact (measurable_of_countable (fun r : ZMod (q₀ : ℕ) => row.weight (r.val : ℤ))).comp
      (OrdinaryV89.ProfiniteInt.continuous_residue (q₀ : ℕ)).measurable
  have hb z : ‖profiniteAffineWeight row z * ∏ j, F j z‖ ≤ 1 := by
    rw [norm_mul]
    have hprod : ‖∏ j, F j z‖ ≤ 1 := (Finset.norm_prod_le _ _).trans
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => (hF j).2 z))
    exact (mul_le_of_le_one_left (norm_nonneg _) (row.weightBounded _)).trans hprod
  let _ : IsProbabilityMeasure residueHaar := ResidueHaar.haarCharacterization.1
  exact ⟨hF, hw.mul (Finset.measurable_prod _ fun j _ => (hF j).1), hb,
    by
      change ‖∫ z, profiniteAffineWeight row z * ∏ j, F j z ∂residueHaar‖ ≤ 1
      simpa using (norm_integral_le_of_norm_le_const (μ := residueHaar) (ae_of_all _ hb))⟩

private theorem summable_geometric_weight (p : Nat.Primes) (g : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖ ≤ 1) :
    Summable (fun n => g n * ((↑((p.val : ℝ)⁻¹) : ℂ) ^ n)) := by
  have hr : (p.val : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
  apply (summable_geometric_of_lt_one (by positivity) hr).of_norm_bounded
  intro n
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (hg n)

theorem affinePrimeMeanEstimate : affinePrimeMeanEstimateStatement := by
  intro H p h1 hH
  let r : ℝ := (p.val : ℝ)⁻¹
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
  let g (v : ℕ) := H (affinePrimePower p v)
  have hg (v : ℕ) : ‖g v‖ ≤ 1 := hH _
  have hg₀ : g 0 = 1 := by
    convert h1 using 1
    exact congrArg H (Subtype.ext (pow_zero _))
  let T : ℂ := ∑' v : ℕ, g (v + 1) * (r : ℂ)^v
  have hs := summable_geometric_weight p g hg
  have hT : ‖T‖ ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr₀ hr₁]
    apply (norm_tsum_le_tsum_norm ((summable_geometric_weight p _ (fun n => hg (n + 1))).norm)).trans
    apply Summable.tsum_le_tsum _ (summable_geometric_weight p _ (fun n => hg (n + 1))).norm
      (summable_geometric_of_lt_one hr₀ hr₁)
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀]
    exact mul_le_of_le_one_left (by positivity) (hg _)
  have he : affinePrimeMean H p = (1 - (r : ℂ)) * (1 + (r : ℂ) * T) := by
    unfold affinePrimeMean AffineFactorsSpec.affinePrimeMean
    simp only [div_eq_mul_inv, one_mul, ← inv_pow]
    rw [show ((p.val : ℂ)⁻¹) = (r : ℂ) by simp [r]]
    change (1 - (r : ℂ)) * (∑' n : ℕ, g n * (r : ℂ)^n) = _
    congr 1
    rw [← hs.sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, hg₀, pow_zero, mul_one]
    rw [add_right_inj]
    unfold T
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by rw [pow_succ]; ring
  have hA : ‖(1 - (r : ℂ)) * T‖ ≤ 1 := by
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr hr₁.le)]
    exact (mul_le_mul_of_nonneg_left hT (by linarith)).trans_eq
      (mul_inv_cancel₀ (by linarith))
  have hb : ‖affinePrimeMean H p - 1‖ ≤ 2 / (p.val : ℝ) := by
    rw [he, show (1 - (r : ℂ)) * (1 + (r : ℂ) * T) - 1 =
        (r : ℂ) * ((1 - (r : ℂ)) * T - 1) by ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀, div_eq_mul_inv, mul_comm 2]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by rw [norm_one]; linarith)) hr₀
  refine ⟨hb, fun hp hzero => ?_⟩
  change affinePrimeMean H p = 0 at hzero
  rw [hzero, zero_sub, norm_neg, norm_one] at hb
  have : (2 : ℝ) / p.val < 1 := (div_lt_iff₀ (by positivity)).mpr (by simpa using (show (2 : ℝ) < p.val by exact_mod_cast hp))
  linarith

theorem affinePrimeHitsExclusive : affinePrimeHitsExclusiveStatement := by
  intro k K Y q₀ C forms hY p hp z i j hij h
  obtain ⟨hi, hj⟩ := h
  change (1 : WithTop ℤ) ≤ ResidueSpec.extendedValuation p (profiniteAffineArgument forms i z) at hi
  change (1 : WithTop ℤ) ≤ ResidueSpec.extendedValuation p (profiniteAffineArgument forms j z) at hj
  have hres (l : Fin k) (hl : (1 : WithTop ℤ) ≤
      ResidueSpec.extendedValuation p (profiniteAffineArgument forms l z)) :
      ((forms.slope l : ℕ) : ZMod p.val) * residue p.val z +
        (forms.intercept l : ZMod p.val) = 0 := by
    have cast_zero (q : ℕ) [NeZero q] (hq : q = p.val)
        (hz : residue q (profiniteAffineArgument forms l z) = 0) :
        residue p.val (profiniteAffineArgument forms l z) = 0 := by
      subst q
      exact hz
    have hz := cast_zero (p.val ^ 1) (pow_one _)
      ((leExtendedValuationIffResidueZero p (profiniteAffineArgument forms l z) 1).mp hl)
    rw [affine_residue] at hz
    exact hz
  have hi' := hres i hi
  have hj' := hres j hj
  let d : ℤ := ((forms.slope i : ℕ) : ℤ) * forms.intercept j -
      ((forms.slope j : ℕ) : ℤ) * forms.intercept i
  have hz : (d : ZMod p.val) = 0 := by
    push_cast [d]
    linear_combination ((forms.slope i : ℕ) : ZMod p.val) * hj' -
      ((forms.slope j : ℕ) : ZMod p.val) * hi'
  have hdiv := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  have hd : d ≠ 0 := by
    intro hd
    have hcross : (((forms.slope i : ℕ) : ℝ) * forms.intercept j -
        ((forms.slope j : ℕ) : ℝ) * forms.intercept i) = 0 := by exact_mod_cast hd
    apply hij
    apply forms.distinctRatios
    have ha (l : Fin k) : ((forms.slope l : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (forms.slope l).ne_zero
    exact (div_eq_div_iff (ha i) (ha j)).2 (by linarith)
  have hlt : d.natAbs < p.val := (hY.2.2.2.2.2 i j hij).trans hp
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) (by simpa using hdiv))

theorem integral_affine_prime {k : ℕ} (forms : AffineForms k) (j : Fin k)
    (p : Nat.Primes) (hp : ¬ p.val ∣ (forms.slope j : ℕ)) (H : ShiftSpec.Positive → ℂ)
    (hH : ∀ n, ‖H n‖ ≤ 1) :
    (∫ z, H (affinePrimePower p (valuation p (profiniteAffineArgument forms j z)))
      ∂residueHaar) = affinePrimeMean H p := by
  let V : ProfiniteInt → ℕ := fun z => valuation p (profiniteAffineArgument forms j z)
  let g : ℕ → ℂ := fun v => H (affinePrimePower p v)
  let r : ℝ := (p.val : ℝ)⁻¹
  let μ := residueHaar.map V
  let _ : IsProbabilityMeasure residueHaar := ResidueHaar.haarCharacterization.1
  have hV : Measurable V := (measurableValuation p).comp (affine_continuous forms j).measurable
  have hg : Measurable g := measurable_of_countable g
  let _ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  have ht (n : ℕ) : residueHaar.real {z | n ≤ V z} = r ^ n := by
    rw [measureReal_def]
    have he : residueHaar {z | n ≤ V z} =
        residueHaar {z | (n : WithTop ℤ) ≤ extendedValuation p (profiniteAffineArgument forms j z)} := by
      apply measure_congr
      filter_upwards [affineValuationsFinite forms] with z hz
      have hn := fun h => hz j p (extendedValuationAtZero p (profiniteAffineArgument forms j z) h)
      apply propext
      change n ≤ V z ↔ (n : WithTop ℤ) ≤
        ResidueSpec.extendedValuation p (profiniteAffineArgument forms j z)
      rw [extendedValuationOfNonzero p _ hn]
      exact_mod_cast Iff.rfl
    rw [he, affineValuationTail forms j p hp n, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_natCast, inv_pow]
  have hm (n : ℕ) : μ.real {n} = r ^ n * (1 - r) := by
    let A (n : ℕ) : Set ProfiniteInt := {z | n ≤ V z}
    have hA (n : ℕ) : MeasurableSet (A n) :=
      hV (measurableSet_Ici : MeasurableSet (Set.Ici n))
    have hset : V ⁻¹' {n} = A n \ A (n + 1) := by
      ext z
      change V z = n ↔ n ≤ V z ∧ ¬ n + 1 ≤ V z
      omega
    rw [measureReal_def, Measure.map_apply hV (measurableSet_singleton n), hset,
      ← measureReal_def, measureReal_sdiff (show A (n + 1) ⊆ A n from fun z hz => n.le_succ.trans hz)
        (hA (n + 1)), ht, ht, pow_succ]
    ring
  have hgi : Integrable g μ :=
    (integrable_const (1 : ℝ)).mono' hg.aestronglyMeasurable (ae_of_all _ fun n => hH _)
  change (∫ z, g (V z) ∂residueHaar) = _
  rw [← integral_map hV.aemeasurable hg.aestronglyMeasurable, integral_countable hgi]
  unfold affinePrimeMean AffineFactorsSpec.affinePrimeMean
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [hm, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one]
  simp only [r, Complex.ofReal_inv, Complex.ofReal_natCast, g, div_eq_mul_inv, ← inv_pow, one_mul]
  ring

theorem affineJointPrimeMean : affineJointPrimeMeanStatement := by
  intro k K Y q₀ C forms hY H h1 hH p hp θ
  let g (j : Fin k) (z : ProfiniteInt) :=
    H j (affinePrimePower p (valuation p (profiniteAffineArgument forms j z)))
  let c (j : Fin k) := Complex.exp ((↑(-θ j / ((p.val : ℝ) - 1)) : ℂ) * Complex.I)
  let _ : IsProbabilityMeasure residueHaar := ResidueHaar.haarCharacterization.1
  have hg (j : Fin k) : Integrable (g j) residueHaar :=
    (integrable_const (1 : ℝ)).mono'
      (((measurable_of_countable (fun v : ℕ => H j (affinePrimePower p v))).comp
        ((measurableValuation p).comp (affine_continuous forms j).measurable)).aestronglyMeasurable) (ae_of_all _ fun z => hH _ _)
  have hmean (j : Fin k) : (∫ z, g j z ∂residueHaar) = affinePrimeMean (H j) p := by
    apply integral_affine_prime forms j p _ _ (hH j)
    exact fun hd => (not_le_of_gt ((hY.2.2.2.2.1 j).trans hp))
      (Nat.le_of_dvd (forms.slope j).pos hd)
  have hprod : ∀ᵐ z ∂residueHaar, (∏ j, g j z) = 1 + ∑ j, (g j z - 1) := by
    classical
    filter_upwards [affineValuationsFinite forms] with z hz
    have hsupport (j : Fin k) : g j z ≠ 1 →
        (1 : WithTop ℤ) ≤ ResidueSpec.extendedValuation p (profiniteAffineArgument forms j z) := by
      intro hj
      have hnon := fun h => hz j p (extendedValuationAtZero p (profiniteAffineArgument forms j z) h)
      have hpos : 1 ≤ valuation p (profiniteAffineArgument forms j z) := by
        by_contra h
        have he : valuation p (profiniteAffineArgument forms j z) = 0 := by omega
        apply hj
        dsimp [g]
        change H j (affinePrimePower p (ResidueSpec.valuation p (profiniteAffineArgument forms j z))) = 1
        change ResidueSpec.valuation p (profiniteAffineArgument forms j z) = 0 at he
        rw [he, show affinePrimePower p 0 = 1 from Subtype.ext (pow_zero _), h1]
      rw [extendedValuationOfNonzero p _ hnon]
      exact_mod_cast hpos
    by_cases he : ∃ j, g j z ≠ 1
    · obtain ⟨j, hj⟩ := he
      have ho : ∀ i, i ≠ j → g i z = 1 := by
        intro i hi
        by_contra hh
        exact affinePrimeHitsExclusive forms hY p hp z i j hi ⟨hsupport i hh, hsupport j hj⟩
      rw [Finset.prod_eq_single j (fun i _ hi => ho i hi) (by simp),
        Finset.sum_eq_single j (fun i _ hi => by rw [ho i hi, sub_self]) (by simp)]
      ring
    · push Not at he
      simp [he]
  have hc : (∏ j, c j) =
      Complex.exp ((↑(- (∑ j, θ j) / ((p.val : ℝ) - 1)) : ℂ) * Complex.I) := by
    dsimp only [c]
    rw [← Complex.exp_sum]
    congr 1
    simp only [← Finset.sum_mul, ← Complex.ofReal_sum, neg_div, Finset.sum_neg_distrib,
      Finset.sum_div]
  change (∫ z, ∏ j, c j * g j z ∂residueHaar) = _
  simp only [Finset.prod_mul_distrib, integral_const_mul]
  rw [integral_congr_ae hprod, hc]
  congr 1
  have hi (j : Fin k) : Integrable (fun z => g j z - 1) residueHaar :=
    (hg j).sub (integrable_const 1)
  rw [integral_add (integrable_const 1) (integrable_finsetSum Finset.univ (fun j _ => hi j)),
    integral_finsetSum Finset.univ (fun j _ => hi j)]
  have hf (j : Fin k) : (∫ z, g j z - 1 ∂residueHaar) = affinePrimeMean (H j) p - 1 := by
    rw [integral_sub (hg j) (integrable_const 1), hmean j]
    simp
  simp [hf, integral_const, measureReal_def]

theorem affineJointPrimeMean_uncentered {k K Y : ℕ} {q₀ : ShiftSpec.Positive} {C : ℝ}
    (forms : AffineForms k) (hY : AffineCutoffAdmissible forms q₀ K C Y)
    (H : Fin k → ShiftSpec.Positive → ℂ) (h1 : ∀ j, H j 1 = 1)
    (hH : ∀ j n, ‖H j n‖ ≤ 1) (p : Nat.Primes) (hp : Y < p.val) :
    (∫ z, ∏ j, H j (affinePrimePower p (valuation p (profiniteAffineArgument forms j z)))
      ∂residueHaar) = 1 + ∑ j, (affinePrimeMean (H j) p - 1) := by
  simpa using affineJointPrimeMean forms hY H h1 hH p hp (fun _ => 0)

private theorem finite_product_estimates {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (ha : ∀ i, ‖a i‖ ≤ u) :
    ‖(∏ i ∈ s, (1 + a i)) - 1‖ ≤ (3 : ℝ)^s.card * u ∧
    ‖(∏ i ∈ s, (1 + a i)) - (1 + ∑ i ∈ s, a i)‖ ≤ (3 : ℝ)^s.card * u^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using And.intro hu (sq_nonneg u)
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, Finset.sum_insert hi, pow_succ]
    let P := ∏ j ∈ s, (1 + a j)
    let S := ∑ j ∈ s, a j
    let A := (3 : ℝ)^s.card
    have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
    have hb : ‖1 + a i‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith [ha i])
    constructor
    · rw [show (1 + a i) * P - 1 = (1 + a i) * (P - 1) + a i by ring]
      calc
        _ ≤ 2 * (A * u) + u := norm_add_le_of_le
          ((norm_mul_le _ _).trans (mul_le_mul hb ih.1 (norm_nonneg _) (by norm_num))) (ha i)
        _ ≤ A * 3 * u := by nlinarith
    · rw [show (1 + a i) * P - (1 + (a i + S)) =
        (P - (1 + S)) + a i * (P - 1) by ring]
      calc
        _ ≤ A * u^2 + u * (A * u) := norm_add_le_of_le ih.2
          ((norm_mul_le _ _).trans (mul_le_mul (ha i) ih.1 (norm_nonneg _) hu))
        _ ≤ A * 3 * u^2 := by nlinarith [mul_nonneg (show 0 ≤ A by positivity) (sq_nonneg u)]

theorem affineSingularFactorEstimate : affineSingularFactorEstimateStatement := by
  intro k
  refine ⟨(3 : ℝ)^k * 4 / (1/2 : ℝ)^k, by positivity, ?_⟩
  intro H h1 hH p hp
  let E (j : Fin k) := affinePrimeMean (H j) p
  let u : ℝ := 2 / (p.val : ℝ)
  have hu : 0 ≤ u := by positivity
  have hhalf : u ≤ 1/2 := by
    have hfour : (4 : ℝ) ≤ p.val := by exact_mod_cast (show 4 ≤ p.val by omega)
    dsimp [u]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hdist (j : Fin k) : ‖E j - 1‖ ≤ u := (affinePrimeMeanEstimate (H j) p (h1 j) (hH j)).1
  have hnorm (j : Fin k) : 1/2 ≤ ‖E j‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (E j)
    rw [norm_one, norm_sub_rev] at h
    linarith [hdist j]
  have hden : (1/2 : ℝ)^k ≤ ‖∏ j, E j‖ := by
    rw [norm_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (f := fun _ : Fin k => (1/2 : ℝ)) (g := fun j => ‖E j‖)
      (fun _ _ => by norm_num) (fun j _ => hnorm j)
  have hn : (∏ j, E j) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hden)
  have hnum : ‖(∏ j, E j) - (1 + ∑ j, (E j - 1))‖ ≤ (3 : ℝ)^k * u^2 := by
    simpa using (finite_product_estimates Finset.univ (fun j => E j - 1) u hu (by linarith) hdist).2
  change ‖(1 + ∑ j, (E j - 1)) / (∏ j, E j) - 1‖ ≤ _
  rw [div_sub_one hn, norm_div, norm_sub_rev]
  calc
    _ ≤ (3 : ℝ)^k * u^2 / (1/2 : ℝ)^k :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = _ := by unfold u; ring

private theorem finite_product_bound {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, ‖f i - 1‖ ≤ w i) :
    ‖∏ i ∈ s, f i‖ ≤ Real.exp (∑ i ∈ s, w i) := by
  apply (Finset.norm_prod_le _ _).trans
  apply le_trans _ (Real.prod_one_add_le_exp_sum s hw)
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  have h := norm_le_norm_sub_add (f i) 1
  rw [norm_one] at h
  linarith [hf i]

private theorem infinite_product_estimates {ι : Type*} (f : ι → ℂ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (hf : ∀ i, ‖f i - 1‖ ≤ w i) :
    Multipliable f ∧ ‖∏' i, f i‖ ≤ Real.exp (∑' i, w i) ∧
      ‖(∏' i, f i) - 1‖ ≤ Real.exp (∑' i, w i) * (∑' i, w i) := by
  have hm : Multipliable f := by
    simpa using multipliable_one_add_of_summable (f := fun i => f i - 1)
      (hs.of_nonneg_of_le (fun _ => norm_nonneg _) hf)
  have ht : Tendsto (fun s : Finset ι => ∏ i ∈ s, f i) atTop (𝓝 (∏' i, f i)) := hm.hasProd
  refine ⟨hm, le_of_tendsto ht.norm (Eventually.of_forall fun s => ?_), ?_⟩
  · exact (finite_product_bound s f w hw hf).trans (Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun i _ => hw i)))
  · have ht := (ht.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
    apply le_of_tendsto ht
    apply Eventually.of_forall
    intro s
    have he := s.norm_prod_one_add_sub_one_le (fun i => f i - 1)
    simp only [add_sub_cancel] at he
    have hsum : ∑ i ∈ s, ‖f i - 1‖ ≤ ∑' i, w i :=
      (Finset.sum_le_sum fun i _ => hf i).trans (hs.sum_le_tsum _ fun i _ => hw i)
    apply he.trans
    apply (sub_le_sub_right (Real.exp_le_exp.mpr hsum) 1).trans
    have hb := Real.add_one_le_exp (-∑' i, w i)
    rw [Real.exp_neg] at hb
    have hmul := mul_le_mul_of_nonneg_left hb (Real.exp_nonneg (∑' i, w i))
    rw [mul_inv_cancel₀ (Real.exp_ne_zero _)] at hmul
    nlinarith

theorem affineSingularProductEstimate : affineSingularProductEstimateStatement := by
  classical
  intro k
  obtain ⟨A, hA, hfac⟩ := affineSingularFactorEstimate k
  let w (n : ℕ) : ℝ := A * ((n : ℝ)^2)⁻¹
  let W := ∑' n : ℕ, w n
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hs : Summable w := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left A
  have hW : 0 ≤ W := tsum_nonneg hw
  let B := Real.exp W + Real.exp W * (Real.exp W * A)
  refine ⟨B, by positivity, ?_⟩
  intro H h1 hH Y hY
  let J (N : ℕ) := {p : Nat.Primes // N < p.val}
  let f (N : ℕ) (p : J N) := affineSingularFactor H p.val
  let n (N : ℕ) (p : J N) := p.val.val
  have hn (N : ℕ) : Function.Injective (n N) :=
    fun _ _ he => Subtype.ext (Subtype.ext he)
  have hbound (N : ℕ) (hN : 3 ≤ N) (p : J N) : ‖f N p - 1‖ ≤ w (n N p) := by
    simpa [f, w, n, div_eq_mul_inv] using hfac H h1 hH p.val (hN.trans_lt p.property)
  have hsum (N : ℕ) : Summable (w ∘ n N) := hs.comp_injective (hn N)
  have hsumle (N : ℕ) : (∑' p : J N, w (n N p)) ≤ W :=
    (hsum N).tsum_le_tsum_of_inj (n N) (hn N) (fun i _ => hw i) (fun _ => le_rfl) hs
  have hest (N : ℕ) (hN : 3 ≤ N) := infinite_product_estimates (f N)
    (w ∘ n N) (fun p => hw (n N p)) (hsum N) (hbound N hN)
  refine ⟨(hest Y hY).1, ?_, ?_⟩
  · change ‖∏' p, f Y p‖ ≤ B
    exact (hest Y hY).2.1.trans ((Real.exp_le_exp.mpr (hsumle Y)).trans (by
      exact le_add_of_nonneg_right (by positivity)))
  · intro M hM
    let s : Finset (J Y) := (primesThrough M).subtype (fun p : Nat.Primes => Y < p.val)
    have hmem (p : J Y) : p ∈ s ↔ p.val.val ≤ M := by
      have h₁ : p ∈ s ↔ p.val ∈ primesThrough M := Finset.mem_subtype
      have h₂ : p.val ∈ primesThrough M ↔ p.val.val ∈ Finset.range (M + 1) := Finset.mem_subtype
      rw [h₁, h₂, Finset.mem_range]
      omega
    have hsplit : (∏' p, f Y p) = (∏ p ∈ s, f Y p) * (∏' p, f M p) := by
      let e : J M ≃ {p : J Y // p ∉ s} :=
        { toFun := fun p => ⟨⟨p.val, hM.trans_lt p.property⟩, fun h => (not_le_of_gt p.property) ((hmem _).mp h)⟩
          invFun := fun p => ⟨p.val.val, lt_of_not_ge (fun h => p.property ((hmem _).mpr h))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsm : Multipliable (fun p : s => f Y p) := Multipliable.of_finite
      have hcm : Multipliable (fun p : {p : J Y // p ∉ s} => f Y p.val) :=
        (e.multipliable_iff).1 (hest M (hY.trans hM)).1
      have hsplit' := Multipliable.tprod_mul_tprod_compl
        (s := (s : Set (J Y))) (f := f Y) hsm hcm
      rw [Finset.tprod_subtype'] at hsplit'
      rw [← hsplit']
      congr 1
      exact (e.tprod_eq (fun p => f Y p.val)).symm
    have hfin : (∏ p ∈ s, f Y p) =
        ∏ p ∈ (primesThrough M).filter (fun p => Y < p.val), affineSingularFactor H p := by
      exact Finset.prod_bij' (fun p _ => p.val)
        (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩)
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hp, p.property⟩)
        (fun p hp => Finset.mem_subtype.mpr (Finset.mem_filter.mp hp).1)
        (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    have hfinb : ‖∏ p ∈ s, f Y p‖ ≤ Real.exp W :=
      (finite_product_bound s (f Y) _ (fun p => hw (n Y p)) (hbound Y hY)).trans
        (Real.exp_le_exp.mpr (((hsum Y).sum_le_tsum _ (fun p _ => hw (n Y p))).trans (hsumle Y)))
    let T : ℝ := ∑' p : J M, ((p.val.val : ℝ)^2)⁻¹
    have hT : 0 ≤ T := tsum_nonneg (fun p => by positivity)
    have htail : ‖(∏' p, f M p) - 1‖ ≤ Real.exp W * (A * T) := by
      have hwt : (∑' p : J M, w (n M p)) = A * T := by simp only [w, n, T, tsum_mul_left]
      exact (hest M (hY.trans hM)).2.2.trans
        (mul_le_mul (Real.exp_le_exp.mpr (hsumle M)) hwt.le
          (tsum_nonneg (fun p => hw (n M p))) (Real.exp_nonneg W))
    change ‖(∏' p, f Y p) -
      ∏ p ∈ (primesThrough M).filter (fun p => Y < p.val), affineSingularFactor H p‖ ≤ B * T
    rw [hsplit, ← hfin, ← mul_sub_one, norm_mul]
    calc
      _ ≤ Real.exp W * (Real.exp W * (A * T)) :=
        mul_le_mul hfinb htail (norm_nonneg _) (Real.exp_nonneg W)
      _ ≤ B * T := by
        dsimp [B]
        nlinarith [mul_nonneg (Real.exp_nonneg W) hT]

/-- The reciprocal-square majorant in the product estimate vanishes independently of the row. -/
theorem tendsto_prime_inverse_square_tail :
    Tendsto (fun M : ℕ => ∑' p : {p : Nat.Primes // M < p.val},
      ((p.val.val : ℝ)^2)⁻¹) atTop (𝓝 0) := by
  let f (n : ℕ) := ((n : ℝ)^2)⁻¹
  have hf : Summable f := Real.summable_nat_pow_inv.mpr (by decide)
  have hlim : Tendsto (fun M : ℕ => ∑' n : ℕ, f (n + (M + 1))) atTop (𝓝 0) :=
    (tendsto_sum_nat_add f).comp (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun M => tsum_nonneg fun _ => by positivity) (fun M => ?_)
  let J := {p : Nat.Primes // M < p.val}
  let e (p : J) := p.val.val - (M + 1)
  have he (p : J) : e p + (M + 1) = p.val.val := Nat.sub_add_cancel p.property
  have hinj : Function.Injective e := by
    intro p q hpq
    exact Subtype.ext (Subtype.ext (by rw [← he p, ← he q, hpq]))
  have hs : Summable (fun n : ℕ => f (n + (M + 1))) :=
    hf.comp_injective (fun a b hab => Nat.add_right_cancel hab)
  have hJ : Summable (fun p : J => f p.val.val) :=
    hf.comp_injective (fun p q hpq => Subtype.ext (Subtype.ext hpq))
  exact hJ.tsum_le_tsum_of_inj e hinj (fun _ _ => by dsimp [f]; positivity)
    (fun p => by rw [he p]) hs

end
end ComplexShiftLimits.SingularProduct
