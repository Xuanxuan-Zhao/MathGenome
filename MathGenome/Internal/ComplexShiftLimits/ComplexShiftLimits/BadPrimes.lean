import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BadPrimes
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace ComplexShiftLimits.BadPrimes

open BadPrimesSpec
open ShiftSpec (Positive uniformPrefix extend)
open ResidueSpec (ProfiniteInt residueHaar translate valuation extendedValuation)
open ResidueSamplingSpec (residuePositionEmpirical residuePositionLaw positionMeasure)
open private prefix_initial_tendsto
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

noncomputable section

private theorem residuePrefix_tendsto :
    Tendsto (fun N : Positive => (uniformPrefix N).map (fun n : ℕ => (n : ProfiniteInt)))
      atTop (𝓝 (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt)) := by
  apply Filter.tendsto_of_seq_tendsto
  intro N hN
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (ResidueSampling.residuePosition N (tendsto_PNat_val_atTop_atTop.comp hN)) continuous_fst
  convert ht using 1
  · funext j
    apply Subtype.ext
    simp [residuePositionEmpirical, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst (measurable_of_countable _), Function.comp_def]
  · congr 1
    apply Subtype.ext
    change residueHaar = ((residuePositionLaw.map Prod.fst : ProbabilityMeasure ProfiniteInt) : Measure ProfiniteInt)
    rw [ProbabilityMeasure.toMeasure_map]
    change residueHaar = (residueHaar.prod positionMeasure).map Prod.fst
    let : IsProbabilityMeasure positionMeasure := ⟨by simp [positionMeasure]⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]

private def threshold (p : Nat.Primes) (j : ℕ) (h : ℤ) : Set ProfiniteInt :=
  {z | (j : WithTop ℤ) ≤ extendedValuation p (translate h z)}

private theorem threshold_clopen (p : Nat.Primes) (j : ℕ) (h : ℤ) :
    IsClopen (threshold p j h) := by
  let : NeZero (p.val ^ j) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  have he : threshold p j h =
      (fun z => ResidueSpec.residue (p.val ^ j) (translate h z)) ⁻¹' {0} := by
    ext z
    exact ComplexShiftLimits.leExtendedValuationIffResidueZero p (translate h z) j
  rw [he]
  apply (isClopen_discrete _).preimage
  exact (OrdinaryV89.ProfiniteInt.continuous_residue _).comp (continuous_id.add continuous_const)

private def retained (higher : Bool) (B : Finset Nat.Primes) (h : ℤ) : Set ProfiniteInt :=
  ⋂ p ∈ B, (threshold p 1 h \ (if higher then threshold p 2 h else ∅))ᶜ

private theorem retained_clopen (higher : Bool) (B : Finset Nat.Primes) (h : ℤ) :
    IsClopen (retained higher B h) := by
  apply isClopen_biInter_finset
  intro p hp
  cases higher <;> simp only [Bool.false_eq_true, ite_false, ite_true, sdiff_empty]
  · exact (threshold_clopen _ _ _).compl
  · exact ((threshold_clopen _ _ _).inter (threshold_clopen _ _ _).compl).compl

private def localRetained (higher : Bool) : Set ℕ :=
  (Ici 1 \ (if higher then Ici 2 else ∅))ᶜ

private def localMass (higher : Bool) (p : Nat.Primes) : ℝ :=
  1 - (p.val : ℝ)⁻¹ + if higher then ((p.val : ℝ) ^ 2)⁻¹ else 0

private theorem local_retained_mass (higher : Bool) (p : Nat.Primes) (h : ℤ) :
    residueHaar.real ((fun z => valuation p (translate h z)) ⁻¹' localRetained higher) =
      localMass higher p := by
  let V := fun z => valuation p (translate h z)
  have hm (j : ℕ) : residueHaar.real (V ⁻¹' Ici j) = ((p.val : ℝ) ^ j)⁻¹ := by
    change (residueHaar {z | j ≤ valuation p (translate h z)}).toReal = _
    rw [ResidueBasics.valuationTail]
    simp [ENNReal.toReal_inv, ENNReal.toReal_pow]
  have meas (S : Set ℕ) : MeasurableSet (V ⁻¹' S) :=
    (ComplexShiftLimits.measurableValuation p).comp
      (continuous_id.add continuous_const).measurable ((Set.to_countable _).measurableSet)
  cases higher
  · simp only [localRetained, localMass, Bool.false_eq_true, ite_false, sdiff_empty,
      preimage_compl, add_zero]
    rw [probReal_compl_eq_one_sub (meas _), hm, pow_one]
  · simp only [localRetained, localMass, ite_true, preimage_compl, preimage_sdiff]
    rw [probReal_compl_eq_one_sub ((meas _).diff (meas _)),
      measureReal_sdiff (preimage_mono (Ici_subset_Ici.mpr (by decide))) (meas _),
      hm, hm, pow_one]
    ring

private theorem retained_mass (higher : Bool) (B : Finset Nat.Primes) (h : ℤ) :
    residueHaar.real (retained higher B h) = ∏ p ∈ B, localMass higher p := by
  have he : retained higher B h =ᵐ[residueHaar]
      (⋂ p ∈ B, (fun z => valuation p (translate h z)) ⁻¹' localRetained higher) := by
    filter_upwards [ResidueBasics.valuationsFinite] with z hz
    have ht (p : Nat.Primes) (j : ℕ) :
        z ∈ threshold p j h ↔ j ≤ valuation p (translate h z) := by
      have hn : translate h z p ≠ 0 := fun he => hz p h
        (ComplexShiftLimits.extendedValuationAtZero p _ he)
      change (j : WithTop ℤ) ≤ ResidueSpec.extendedValuation p (translate h z) ↔ _
      rw [ComplexShiftLimits.extendedValuationOfNonzero p _ hn]
      exact_mod_cast Iff.rfl
    cases higher <;> simp [retained, localRetained, ht]
  rw [measureReal_congr he, measureReal_def,
    (ResidueBasics.valuationsIndependent h).measure_inter_preimage_eq_mul B
      (sets := fun _ => localRetained higher) (fun _ _ => (Set.to_countable _).measurableSet),
    ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun p _ => local_retained_mass higher p h

private theorem empirical_retained_tendsto (higher : Bool) (B : Finset Nat.Primes) (h : ℤ) :
    Tendsto (fun N : Positive => (uniformPrefix N : Measure ℕ).real
      {n | (n : ProfiniteInt) ∈ retained higher B h}) atTop
      (𝓝 (∏ p ∈ B, localMass higher p)) := by
  have ht := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto residuePrefix_tendsto
    (retained_clopen higher B h)
  have hm := NNReal.continuous_coe.tendsto _ |>.comp ht
  convert hm using 1
  · funext N
    rw [Function.comp_apply, ← ProbabilityMeasure.measureReal_eq_coe_coeFn,
      measureReal_def, measureReal_def, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_of_countable _)
        (retained_clopen higher B h).isOpen.measurableSet]
    rfl
  · congr 1
    exact (retained_mass higher B h).symm

private theorem threshold_nat (p : Nat.Primes) (j : ℕ) (h : ℤ) (n m : ℕ)
    (hm : (m : ℤ) = (n : ℤ) + h) :
    (n : ProfiniteInt) ∈ threshold p j h ↔ p.val ^ j ∣ m := by
  have he : translate h (n : ProfiniteInt) = (m : ProfiniteInt) := by
    change (n : ProfiniteInt) + (h : ProfiniteInt) = (m : ProfiniteInt)
    exact_mod_cast congrArg (fun x : ℤ => (x : ProfiniteInt)) hm.symm
  change (j : WithTop ℤ) ≤ ResidueSpec.extendedValuation p (translate h (n : ProfiniteInt)) ↔ _
  rw [ComplexShiftLimits.leExtendedValuationIffResidueZero, he, map_natCast,
    ZMod.natCast_eq_zero_iff]

private theorem zero_of_bad_divisor (f : Positive → ℂ) (higher : Bool)
    (hmul : ShiftSpec.IsMultiplicative f)
    (hcomplete : higher = false → ShiftSpec.IsCompletelyMultiplicative f)
    (p : Nat.Primes) (hp : f ⟨p.val, p.property.pos⟩ = 0)
    (m : Positive) (hd : p.val ∣ m.val)
    (hs : higher = true → ¬ p.val ^ 2 ∣ m.val) : f m = 0 := by
  obtain ⟨q, hq⟩ := hd
  have hpos : 0 < q := by
    by_contra! h
    have : q = 0 := by omega
    simp [this] at hq
  let P : Positive := ⟨p.val, p.property.pos⟩
  let Q : Positive := ⟨q, hpos⟩
  have he : m = P * Q := Subtype.ext hq
  rw [he]
  cases higher with
  | false => rw [hcomplete rfl P Q, hp, zero_mul]
  | true =>
    have hc : Nat.Coprime p.val q := p.property.coprime_iff_not_dvd.mpr (by
      rintro ⟨r, hr⟩
      exact hs rfl ⟨r, by rw [hq, hr, pow_two, mul_assoc]⟩)
    rw [hmul P Q hc, hp, zero_mul]

private theorem positive_support_subset (f : Positive → ℂ) (higher : Bool)
    (hmul : ShiftSpec.IsMultiplicative f)
    (hcomplete : higher = false → ShiftSpec.IsCompletelyMultiplicative f)
    (B : Finset Nat.Primes) (hB : ∀ p ∈ B, f ⟨p.val, p.property.pos⟩ = 0)
    (n : ℕ) (h : ℤ) (hn : 0 < (n : ℤ) + h)
    (hf : extend f ((n : ℤ) + h) ≠ 0) : (n : ProfiniteInt) ∈ retained higher B h := by
  let m : Positive := ⟨((n : ℤ) + h).toNat, by omega⟩
  have hm : (m.val : ℤ) = (n : ℤ) + h := Int.toNat_of_nonneg hn.le
  have hfm : f m ≠ 0 := by simpa [ShiftSpec.extend, hn, m] using hf
  simp only [retained, mem_iInter, mem_compl_iff, Set.mem_sdiff]
  intro p hp hz
  apply hfm
  apply zero_of_bad_divisor f higher hmul hcomplete p (hB p hp) m
  · simpa using (threshold_nat p 1 h n m.val hm).mp hz.1
  · intro he hd
    exact hz.2 (by simpa [he] using (threshold_nat p 2 h n m.val hm).mpr hd)

private theorem initial_mass_tendsto (b : ℕ) :
    Tendsto (fun N : Positive => (uniformPrefix N : Measure ℕ).real (Iic b))
      atTop (𝓝 0) := by
  apply Filter.tendsto_of_seq_tendsto
  intro N hN
  simpa [measureReal_def, Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (prefix_initial_tendsto N (tendsto_PNat_val_atTop_atTop.comp hN) b)

private theorem shifted_support_bound (f : Positive → ℂ) (higher : Bool)
    (hmul : ShiftSpec.IsMultiplicative f)
    (hcomplete : higher = false → ShiftSpec.IsCompletelyMultiplicative f)
    (B : Finset Nat.Primes) (hB : ∀ p ∈ B, f ⟨p.val, p.property.pos⟩ = 0)
    (h : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in (atTop : Filter Positive),
      windowSupportMass f {h} N ≤ (∏ p ∈ B, localMass higher p) + ε := by
  have hlt := (tendsto_order.mp (empirical_retained_tendsto higher B h)).2 _
    (lt_add_of_pos_right _ (half_pos hε))
  have hinit := (tendsto_order.mp (initial_mass_tendsto (-h).toNat)).2 _ (half_pos hε)
  filter_upwards [hlt, hinit] with N hN hinitN
  have hsubset :
      {n : ℕ | ∃ k ∈ ({h} : Finset ℤ), extend f ((n : ℤ) + k) ≠ 0} ⊆
      {n | (n : ProfiniteInt) ∈ retained higher B h} ∪ Iic (-h).toNat := by
    intro n hn
    simp only [mem_ofPred_eq, Finset.mem_singleton, exists_eq_left] at hn
    by_cases hh : 0 < (n : ℤ) + h
    · exact Or.inl (positive_support_subset f higher hmul hcomplete B hB n h hh hn)
    · exact Or.inr (show n ≤ (-h).toNat by omega)
  calc
    windowSupportMass f {h} N ≤ (uniformPrefix N : Measure ℕ).real
        ({n | (n : ProfiniteInt) ∈ retained higher B h} ∪ Iic (-h).toNat) :=
      measureReal_mono hsubset
    _ ≤ _ := (measureReal_union_le _ _).trans (by linarith)

theorem finiteSupportBound : BadPrimesSpec.finiteSupportBound := by
  intro f hf B hB ε hε
  simpa [localMass] using
    shifted_support_bound f true hf (by simp) B hB 0 hε

theorem finiteSupportBoundComplete : BadPrimesSpec.finiteSupportBoundComplete := by
  intro f hf B hB ε hε
  simpa [localMass] using
    shifted_support_bound f false (fun m n _ => hf m n) (fun _ => hf) B hB 0 hε

private theorem small_product {f : Positive → ℂ} (hf : DivergentBadPrimes f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset Nat.Primes, (∀ p ∈ B, f ⟨p.val, p.property.pos⟩ = 0) ∧
      (∏ p ∈ B, localMass true p) < ε := by
  classical
  let w : Nat.Primes → ℝ :=
    fun p => if f ⟨p.val, p.property.pos⟩ = 0 then (p.val : ℝ)⁻¹ else 0
  have hw : ∀ p, 0 ≤ w p := fun p => by dsimp [w]; split <;> positivity
  have hsum : ∃ B : Finset Nat.Primes, -2 * Real.log ε < ∑ p ∈ B, w p := by
    by_contra! hn
    exact hf (summable_of_sum_le hw hn)
  obtain ⟨S, hS⟩ := hsum
  let B := S.filter fun p => f ⟨p.val, p.property.pos⟩ = 0
  have hB : ∀ p ∈ B, f ⟨p.val, p.property.pos⟩ = 0 := fun p hp =>
    (Finset.mem_filter.mp hp).2
  refine ⟨B, hB, ?_⟩
  have hsumB : -2 * Real.log ε < ∑ p ∈ B, (p.val : ℝ)⁻¹ := by
    rwa [Finset.sum_filter]
  have hlocal (p : Nat.Primes) :
      0 ≤ localMass true p ∧ localMass true p ≤ Real.exp (-(p.val : ℝ)⁻¹ / 2) := by
    have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
    have hnon : 0 ≤ (p.val : ℝ)⁻¹ := by positivity
    have hhalf : (p.val : ℝ)⁻¹ ≤ 1 / 2 := by
      simpa [one_div] using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp)
    simp only [localMass, ite_true, ← inv_pow]
    constructor
    · nlinarith [sq_nonneg ((p.val : ℝ)⁻¹)]
    · refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith [mul_nonneg hnon (sub_nonneg.mpr hhalf)]
  calc
    (∏ p ∈ B, localMass true p) ≤ ∏ p ∈ B, Real.exp (-(p.val : ℝ)⁻¹ / 2) :=
      Finset.prod_le_prod₀ (fun p _ => (hlocal p).1) (fun p _ => (hlocal p).2)
    _ = Real.exp (∑ p ∈ B, -(p.val : ℝ)⁻¹ / 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(∑ p ∈ B, (p.val : ℝ)⁻¹) / 2) := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    _ < ε := by
      rw [← Real.exp_log hε]
      exact Real.exp_lt_exp.mpr (by linarith)

private theorem window_tendsto_of_singletons (f : Positive → ℂ)
    (hf : ∀ h : ℤ, Tendsto (windowSupportMass f {h}) atTop (𝓝 0))
    (H : Finset ℤ) : Tendsto (windowSupportMass f H) atTop (𝓝 0) := by
  have ht : Tendsto (fun N => ∑ h : H, windowSupportMass f {h.val} N) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum (Finset.univ : Finset H) fun h _ => hf h.val)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => measureReal_nonneg) ?_
  intro N
  unfold windowSupportMass
  convert measureReal_iUnion_fintype_le (μ := (uniformPrefix N : Measure ℕ))
    (fun h : H => {n | extend f ((n : ℤ) + h.val) ≠ 0}) using 1
  · congr 1
    ext n
    simp
  · simp

theorem vanishingWindowSupport : BadPrimesSpec.vanishingWindowSupport := by
  intro f hf hd
  apply window_tendsto_of_singletons f
  intro h
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le measureReal_nonneg, fun a ha => ?_⟩
  obtain ⟨B, hB, hsmall⟩ := small_product hd (half_pos ha)
  filter_upwards [shifted_support_bound f true hf (by simp) B hB h (half_pos ha)]
    with N hN
  linarith

private theorem full_limit_of_windows (f : Positive → ℂ)
    (hf : ∀ H : Finset ℤ, Tendsto (windowSupportMass f H) atTop (𝓝 0)) :
    ShiftSpec.IsFullShiftLimit (extend f) zeroLaw := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  by_cases hz : (0 : Path ℂ) ∈ F
  · change _ ≤ Measure.dirac (0 : Path ℂ) F
    rw [Measure.dirac_apply' _ hF.measurableSet, Set.indicator_of_mem hz, Pi.one_apply]
    exact limsup_le_of_le (h := Eventually.of_forall fun _ => prob_le_one)
  · have hmem : (0 : Path ℂ) ∈ Fᶜ := hz
    obtain ⟨H, U, hU, hsub⟩ := isOpen_pi_iff.mp hF.isOpen_compl _ hmem
    have hle (N : Positive) :
        (ShiftSpec.empiricalLaw (extend f) N : Measure (Path ℂ)) F ≤
        (uniformPrefix N : Measure ℕ) {n | ∃ h ∈ H, extend f ((n : ℤ) + h) ≠ 0} := by
      change (((uniformPrefix N).map (ShiftLimits.ProcessSpec.shiftedRow (extend f))) : Measure (Path ℂ)) F ≤ _
      rw [ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (measurable_of_countable _) hF.measurableSet]
      refine measure_mono fun n hn => ?_
      by_contra! hn'
      exact (hsub (show ShiftLimits.ProcessSpec.shiftedRow (extend f) n ∈ (↑H : Set ℤ).pi U
        from fun h hh => by
          have he : extend f ((n : ℤ) + h) = 0 := by
            by_contra hne
            exact hn' ⟨h, hh, hne⟩
          simpa [ShiftLimits.ProcessSpec.shiftedRow, he] using (hU h hh).2)) hn
    have ht := hf H
    change Tendsto (fun N : Positive => ((uniformPrefix N : Measure ℕ)
      {n | ∃ h ∈ H, extend f ((n : ℤ) + h) ≠ 0}).toReal) atTop (𝓝 0) at ht
    rw [ENNReal.tendsto_toReal_zero_iff (fun _ => measure_ne_top _ _)] at ht
    change _ ≤ Measure.dirac (0 : Path ℂ) F
    rw [Measure.dirac_apply' _ hF.measurableSet, Set.indicator_of_notMem hz]
    refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
    exact limsup_le_of_le (h := ((tendsto_order.mp ht).2 a ha).mono
      fun N hN => ((hle N).trans hN.le))

theorem fullZeroLimit : BadPrimesSpec.fullZeroLimit := by
  intro f hf hd
  exact full_limit_of_windows f (vanishingWindowSupport f hf hd)

theorem identicallyZeroLimit : BadPrimesSpec.identicallyZeroLimit := by
  have hw : ∀ H : Finset ℤ, Tendsto (windowSupportMass (fun _ => 0) H) atTop (𝓝 0) := by
    apply window_tendsto_of_singletons
    intro h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (initial_mass_tendsto (-h).toNat) (fun _ => measureReal_nonneg) fun N => ?_
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro n ⟨k, hk, hn⟩
    rw [Finset.mem_singleton] at hk
    subst k
    by_contra! hc
    have hh : 0 < (n : ℤ) + h := by
      simp only [mem_Iic, not_le] at hc
      omega
    exact hn (by simp [ShiftSpec.extend, hh])
  exact ⟨hw, full_limit_of_windows _ hw⟩

end
end ComplexShiftLimits.BadPrimes
