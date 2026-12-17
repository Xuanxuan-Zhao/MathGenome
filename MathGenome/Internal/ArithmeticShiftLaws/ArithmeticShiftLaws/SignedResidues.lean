import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SignedResidues
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountRows
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleReadings
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueQuotient
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Piecewise
import MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.PrimeListTail
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WindowConvergence
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators Topology ENNReal Classical

set_option backward.isDefEq.respectTransparency false

namespace ArithmeticShiftLaws

noncomputable section


abbrev primesThrough := SignedResiduesSpec.primesThrough
abbrev squarefreePartial := SignedResiduesSpec.squarefreePartial
abbrev totientPartial := SignedResiduesSpec.totientPartial
abbrev squarefreeDensityPartial := SignedResiduesSpec.squarefreeDensityPartial
abbrev squarefreeMask := SignedResiduesSpec.squarefreeMask
abbrev totientMask := SignedResiduesSpec.totientMask
abbrev squarefreeDensity := SignedResiduesSpec.squarefreeDensity
abbrev omittedSquare := SignedResiduesSpec.omittedSquare
abbrev primeSquareTail := SignedResiduesSpec.primeSquareTail
abbrev weightedPrimeHit := SignedResiduesSpec.weightedPrimeHit
abbrev primitiveMaskSample := SignedResiduesSpec.primitiveMaskSample
abbrev primitiveTailConstant := SignedResiduesSpec.primitiveTailConstant

open ResidueSpecs
open SignedResiduesSpec hiding primesThrough squarefreePartial totientPartial squarefreeDensityPartial
  squarefreeMask totientMask squarefreeDensity omittedSquare primeSquareTail weightedPrimeHit
  primitiveMaskSample primitiveTailConstant

@[simp] private theorem mem_primesThrough {p : Nat.Primes} {y : ℕ} :
    p ∈ primesThrough y ↔ p.val ≤ y := by
  change (show {n // Nat.Prime n} from p) ∈ (Finset.range (y + 1)).subtype Nat.Prime ↔ _
  rw [Finset.mem_subtype, Finset.mem_range, Nat.lt_succ_iff]

private theorem primesThrough_mono : Monotone primesThrough :=
  fun _ _ h _ hp => mem_primesThrough.mpr ((mem_primesThrough.mp hp).trans h)

private theorem nat_divides (m n : ℕ) [NeZero m] :
    dividesValue m (n : profiniteIntValue) ↔ m ∣ n := by
  change residueValue m (n : profiniteIntValue) = 0 ↔ _
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

private theorem primeInv_mem (p : Nat.Primes) : (p.val : ℝ)⁻¹ ∈ Icc (0 : ℝ) 1 := by
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  exact ⟨by positivity, inv_le_one_of_one_le₀ hp⟩

private theorem primeSquareInv_mem (p : Nat.Primes) :
    ((p.val : ℝ)^2)⁻¹ ∈ Icc (0 : ℝ) 1 := by
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.property.one_lt.le
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hp)⟩

private theorem partialProd_mem (f : Nat.Primes → ℝ) (hf : ∀ p, f p ∈ Icc (0 : ℝ) 1)
    (y : ℕ) : (∏ p ∈ primesThrough y, f p) ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun p _ => (hf p).1,
    Finset.prod_le_one₀ (fun p _ => (hf p).1) fun p _ => (hf p).2⟩

private theorem partialProd_antitone (f : Nat.Primes → ℝ)
    (hf : ∀ p, f p ∈ Icc (0 : ℝ) 1) :
    Antitone (fun y => ∏ p ∈ primesThrough y, f p) :=
  fun _ _ h => Finset.prod_le_prod_of_subset_of_le_one₀ (primesThrough_mono h)
    (fun p _ => (hf p).1) fun p _ _ => (hf p).2

private theorem tendsto_partialProd (f : Nat.Primes → ℝ)
    (hf : ∀ p, f p ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun y => ∏ p ∈ primesThrough y, f p) atTop
      (𝓝 (⨅ y, ∏ p ∈ primesThrough y, f p)) :=
  tendsto_atTop_ciInf (partialProd_antitone f hf)
    ⟨0, fun _ ⟨y, hy⟩ => hy ▸ (partialProd_mem f hf y).1⟩

private theorem squareFactor_mem (z : profiniteIntValue) (p : Nat.Primes) :
    (if dividesValue (p.val ^ 2) z then 0 else 1 : ℝ) ∈ Icc 0 1 := by
  split <;> simp

private theorem totientFactor_mem (z : profiniteIntValue) (p : Nat.Primes) :
    (if dividesValue p.val z then 1 - (p.val : ℝ)⁻¹ else 1) ∈ Icc 0 1 := by
  split
  · exact ⟨sub_nonneg.mpr (primeInv_mem p).2, sub_le_self _ (primeInv_mem p).1⟩
  · simp

theorem maskProductsConverge : maskProductsConvergeStatement := by
  refine ⟨fun z => ⟨tendsto_partialProd _ (squareFactor_mem z),
    tendsto_partialProd _ (totientFactor_mem z)⟩, tendsto_partialProd _ fun p => ?_⟩
  exact ⟨sub_nonneg.mpr (primeSquareInv_mem p).2, sub_le_self _ (primeSquareInv_mem p).1⟩

private theorem squarePartial_eq_one (y : ℕ) (z : profiniteIntValue) :
    squarefreePartial y z = 1 ↔ ∀ p ∈ primesThrough y, ¬ dividesValue (p.val ^ 2) z := by
  constructor
  · intro he p hp hd
    have hz : squarefreePartial y z = 0 := Finset.prod_eq_zero hp (ite_eq_left hd)
    linarith
  · intro h
    exact Finset.prod_eq_one fun p hp => ite_eq_right (h p hp)

private theorem squarePartial_eq_zero {y : ℕ} {z : profiniteIntValue} (p : Nat.Primes)
    (hp : p.val ≤ y) (hd : dividesValue (p.val ^ 2) z) :
    squarefreePartial y z = 0 :=
  Finset.prod_eq_zero (mem_primesThrough.mpr hp) (ite_eq_left hd)

private theorem squarePartial_mem (y : ℕ) (z : profiniteIntValue) :
    squarefreePartial y z ∈ Icc (0 : ℝ) 1 :=
  partialProd_mem _ (squareFactor_mem z) y

private theorem totientPartial_mem (y : ℕ) (z : profiniteIntValue) :
    totientPartial y z ∈ Icc (0 : ℝ) 1 :=
  partialProd_mem _ (totientFactor_mem z) y

private theorem squareMask_mem (z : profiniteIntValue) : squarefreeMask z ∈ Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (maskProductsConverge.1 z).1
    (Eventually.of_forall fun y => squarePartial_mem y z)

private theorem totientMask_mem (z : profiniteIntValue) : totientMask z ∈ Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (maskProductsConverge.1 z).2
    (Eventually.of_forall fun y => totientPartial_mem y z)

theorem squarefreeMask_eq : squarefreeMask_eqStatement := by
  intro z
  split_ifs with h
  · have he : ∀ y, squarefreePartial y z = 1 :=
      fun y => (squarePartial_eq_one y z).mpr fun p _ => h p
    exact tendsto_nhds_unique ((maskProductsConverge.1 z).1) (by simp [he])
  · push Not at h
    obtain ⟨p, hp⟩ := h
    refine tendsto_nhds_unique ((maskProductsConverge.1 z).1) ?_
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop p.val] with y hy
    exact (squarePartial_eq_zero p hy hp).symm

theorem moebius_eq_mask_mul : moebius_eq_mask_mulStatement := by
  intro n hn
  have hsf : (∀ p : Nat.Primes, ¬ dividesValue (p.val ^ 2) (n : profiniteIntValue)) ↔
      Squarefree n := by
    simp only [nat_divides, Nat.squarefree_iff_prime_squarefree, pow_two]
    exact ⟨fun h p hp => h ⟨p, hp⟩, fun h p => h p.val p.property⟩
  rw [squarefreeMask_eq, liouvillePhase_eq_liouville n hn]
  by_cases h : Squarefree n
  · simp [hsf.mpr h, ArithmeticFunction.moebius_apply_of_squarefree h,
      ArithmeticFunction.liouville_apply hn.ne']
  · simp [hsf.not.mpr h, ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

private theorem totientPartial_nat_eq (n y : ℕ) (hn : n ≠ 0) (hy : n ≤ y) :
    totientPartial y (n : profiniteIntValue) =
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
  unfold totientPartial SignedResiduesSpec.totientPartial
  simp_rw [nat_divides]
  rw [← Finset.prod_filter]
  apply Finset.prod_bij (fun p _ => p.val)
  · intro p hp
    exact Nat.mem_primeFactors.mpr ⟨p.property, (Finset.mem_filter.mp hp).2, hn⟩
  · exact fun p _ q _ h => Subtype.ext h
  · intro p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨⟨p, hprime⟩, Finset.mem_filter.mpr
      ⟨mem_primesThrough.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hy), hd⟩, rfl⟩
  · intros
    rfl

theorem totient_ratio_eq_mask : totient_ratio_eq_maskStatement := by
  intro n hn
  have hprod : totientMask (n : profiniteIntValue) =
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    refine tendsto_nhds_unique ((maskProductsConverge.1 _).2) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with y hy
    exact (totientPartial_nat_eq n y hn.ne' hy).symm
  change (n.totient : ℝ) / n = totientMask (n : profiniteIntValue)
  rw [hprod, div_eq_iff (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0), mul_comm]
  have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
    Rat.cast_inv] using h

private theorem divides_clopen (m : ℕ) [NeZero m] :
    IsClopen {z : profiniteIntValue | dividesValue m z} :=
  (isClopen_discrete ({0} : Set (ZMod m))).preimage (OrdinaryV89.ProfiniteInt.continuous_residue m)

private theorem divides_measurableSet (m : ℕ) [NeZero m] :
    MeasurableSet {z : profiniteIntValue | dividesValue m z} :=
  (divides_clopen m).2.measurableSet

private theorem continuous_partial (y : ℕ) :
    Continuous (squarefreePartial y) ∧ Continuous (totientPartial y) := by
  constructor
  · unfold squarefreePartial SignedResiduesSpec.squarefreePartial
    apply continuous_finsetProd
    intro p _
    let S : Set profiniteIntValue := {z | dividesValue (p.val ^ 2) z}
    exact continuous_const.piecewise (s := S) (by simp [show frontier S = ∅ from (divides_clopen (p.val ^ 2)).frontier_eq])
      continuous_const
  · unfold totientPartial SignedResiduesSpec.totientPartial
    apply continuous_finsetProd
    intro p _
    let S : Set profiniteIntValue := {z | dividesValue p.val z}
    exact continuous_const.piecewise (s := S) (by simp [show frontier S = ∅ from (divides_clopen p.val).frontier_eq])
      continuous_const

theorem maskMeasurability : maskMeasurabilityStatement := by
  exact ⟨continuous_partial, Measurable.iInf fun y => (continuous_partial y).1.measurable,
    Measurable.iInf fun y => (continuous_partial y).2.measurable⟩

private theorem summable_primeSquares : Summable (fun p : Nat.Primes => ((p.val : ℝ)^2)⁻¹) :=
  ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).comp_injective Subtype.val_injective

theorem primeSquareTail_tendsto : primeSquareTail_tendstoStatement := by
  change Tendsto primeSquareTail atTop (𝓝 0)
  have hc : Tendsto primesThrough atTop atTop := by
    refine tendsto_atTop.2 fun S => ?_
    filter_upwards [eventually_ge_atTop (S.sup Subtype.val)] with y hy
    exact fun p hp => mem_primesThrough.mpr ((Finset.le_sup (f := Subtype.val) hp).trans hy)
  have h := (show Tendsto (fun S : Finset Nat.Primes => ∑ p ∈ S, ((p.val : ℝ)^2)⁻¹)
    atTop (𝓝 (∑' p : Nat.Primes, ((p.val : ℝ)^2)⁻¹)) from summable_primeSquares.hasSum).comp hc
  have heq (y : ℕ) : primeSquareTail y =
      (∑' p : Nat.Primes, ((p.val : ℝ)^2)⁻¹) - ∑ p ∈ primesThrough y, ((p.val : ℝ)^2)⁻¹ := by
    unfold primeSquareTail SignedResiduesSpec.primeSquareTail
    rw [← summable_primeSquares.sum_add_tsum_subtype_compl (primesThrough y)]
    rw [add_sub_cancel_left]
    rw [show (∑' p : {p : Nat.Primes // p ∉ primesThrough y}, ((p.val.val : ℝ)^2)⁻¹) =
      ∑' p : Nat.Primes, ({p : Nat.Primes | p ∉ primesThrough y}).indicator
        (fun p => ((p.val : ℝ)^2)⁻¹) p from tsum_subtype ({p : Nat.Primes | p ∉ primesThrough y})
          (fun p : Nat.Primes => ((p.val : ℝ)^2)⁻¹)]
    apply tsum_congr
    intro p
    simp [Set.indicator, not_le]
  have hh := (tendsto_const_nhds (x := ∑' p : Nat.Primes, ((p.val : ℝ)^2)⁻¹)).sub h
  simpa only [Function.comp_def, ← heq, sub_self] using hh

private theorem haar_divides (m : ℕ) [NeZero m] :
    haarValue {z | dividesValue m z} = (m : ℝ≥0∞)⁻¹ := by
  simpa [ResidueSpecs.dividesValue] using ResidueQuotient.affineClassMass m 0

private theorem weightedPrimeHit_nonneg (p : Nat.Primes) (z : profiniteIntValue) :
    0 ≤ weightedPrimeHit p z := by
  unfold weightedPrimeHit SignedResiduesSpec.weightedPrimeHit
  split <;> positivity

private theorem weightedPrimeHit_measurable (p : Nat.Primes) :
    Measurable (weightedPrimeHit p) :=
  measurable_const.piecewise (divides_measurableSet p.val) measurable_const

private theorem weightedPrimeHit_lintegral (p : Nat.Primes) :
    (∫⁻ z, ENNReal.ofReal (weightedPrimeHit p z) ∂haarValue) =
      ENNReal.ofReal (((p.val : ℝ)^2)⁻¹) := by
  let S : Set profiniteIntValue := {z | dividesValue p.val z}
  have he : (fun z => ENNReal.ofReal (weightedPrimeHit p z)) =
      S.indicator (fun _ => (p.val : ℝ≥0∞)⁻¹) := by
    funext z
    by_cases hz : dividesValue p.val z
    · have hz' : z ∈ S := hz
      simp [weightedPrimeHit, SignedResiduesSpec.weightedPrimeHit, hz, hz',
        ENNReal.ofReal_inv_of_pos, show (0 : ℝ) < p.val by exact_mod_cast p.property.pos]
    · have hz' : z ∉ S := hz
      simp [weightedPrimeHit, SignedResiduesSpec.weightedPrimeHit, hz, hz']
  rw [he, lintegral_indicator (divides_measurableSet p.val), lintegral_const,
    Measure.restrict_apply_univ, haar_divides p.val]
  let q : ℕ := p.val
  change (q : ℝ≥0∞)⁻¹ * (q : ℝ≥0∞)⁻¹ = ENNReal.ofReal (((q : ℝ)^2)⁻¹)
  have hq : 0 < q := p.property.pos
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]
  simp [pow_two, ENNReal.mul_inv]

theorem weightedPrimeHits_summable : weightedPrimeHits_summableStatement := by
  have hfin : (∫⁻ z, ∑' p : Nat.Primes, ENNReal.ofReal (weightedPrimeHit p z) ∂haarValue) ≠ ∞ := by
    rw [lintegral_tsum fun p => (weightedPrimeHit_measurable p).ennreal_ofReal.aemeasurable]
    simp_rw [weightedPrimeHit_lintegral]
    exact summable_primeSquares.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun p => (weightedPrimeHit_measurable p).ennreal_ofReal) hfin]
    with z hz
  simpa [ENNReal.ofReal, ENNReal.toNNReal_coe, Real.toNNReal_of_nonneg,
    Real.coe_toNNReal _ (weightedPrimeHit_nonneg _ _), ← NNReal.summable_coe] using
    (ENNReal.summable_toNNReal_of_tsum_ne_top hz.ne)

private theorem squarePartial_probability (y : ℕ) :
    haarValue.real {z | squarefreePartial y z = 1} = squarefreeDensityPartial y := by
  let m : (primesThrough y) → ℕ := fun p => p.val.val ^ 2
  let (p : primesThrough y) : NeZero (m p) := ⟨pow_ne_zero _ p.val.property.ne_zero⟩
  have hm : Pairwise fun i j => (m i).Coprime (m j) := by
    intro i j hij
    exact Nat.coprime_pow_primes 2 2 i.val.property j.val.property
      (fun h => hij (Subtype.ext (Subtype.ext h)))
  let S (p : primesThrough y) : Set (ZMod (m p)) := {0}ᶜ
  have hind : OrdinaryV89.ApResidueLawsSpec.coprimeResiduesStatement :=
    ResidueLimits.coprimeResidueLaws
  have h := (hind m hm).1.measure_inter_preimage_eq_mul Finset.univ
    (sets := S) (fun _ _ => (measurableSet_singleton _).compl)
  have he : {z | squarefreePartial y z = 1} =
      ⋂ p ∈ (Finset.univ : Finset (primesThrough y)), residueValue (m p) ⁻¹' S p := by
    ext z
    simp [squarePartial_eq_one, S, m, ResidueSpecs.dividesValue]
  unfold Measure.real
  rw [he]
  change (haarValue (⋂ p ∈ (Finset.univ : Finset (primesThrough y)),
    residueValue (m p) ⁻¹' S p)).toReal = _
  rw [h, ENNReal.toReal_prod]
  change (∏ p : primesThrough y, (haarValue (residueValue (m p) ⁻¹' S p)).toReal) =
    squarefreeDensityPartial y
  unfold squarefreeDensityPartial SignedResiduesSpec.squarefreeDensityPartial
  rw [← Finset.prod_coe_sort (s := SignedResiduesSpec.primesThrough y)]
  apply Finset.prod_congr rfl
  intro p _
  change haarValue.real ({z | dividesValue (m p) z}ᶜ) = _
  rw [measureReal_compl (divides_measurableSet (m p)), show haarValue.real univ = 1 by simp [Measure.real]]
  congr 1
  unfold Measure.real
  rw [haar_divides, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp [m]

theorem squarefreeMask_probability : squarefreeMask_probabilityStatement := by
  change haarValue.real {z | squarefreeMask z = 1} = squarefreeDensity
  let S (y : ℕ) := {z | squarefreePartial y z = 1}
  have hS (y : ℕ) : MeasurableSet (S y) :=
    (continuous_partial y).1.measurable (measurableSet_singleton 1)
  have hanti : Antitone S := fun y b hy z hz =>
    (squarePartial_eq_one y z).mpr fun p hp =>
      (squarePartial_eq_one b z).mp hz p (primesThrough_mono hy hp)
  have he : (⋂ y, S y) = {z | squarefreeMask z = 1} := by
    ext z
    rw [mem_iInter]
    change (∀ y, squarefreePartial y z = 1) ↔ squarefreeMask z = 1
    rw [show squarefreeMask z = _ from squarefreeMask_eq z]
    split_ifs with h
    · simp [squarePartial_eq_one, h]
    · simp only [zero_ne_one, iff_false]
      exact fun ha => h fun p => (squarePartial_eq_one p.val z).mp (ha p.val) p
        (mem_primesThrough.mpr le_rfl)
  have h := tendsto_measure_iInter_atTop (μ := haarValue)
    (fun y => (hS y).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [he] at h
  have ht := (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp h
  change Tendsto (fun y => haarValue.real (S y)) atTop
    (𝓝 (haarValue.real {z | squarefreeMask z = 1})) at ht
  simp_rw [S, squarePartial_probability] at ht
  exact tendsto_nhds_unique ht maskProductsConverge.2


private theorem primeTail_summable (y : ℕ) :
    Summable (fun p : Nat.Primes => if y < p.val then ((p.val : ℝ)^2)⁻¹ else 0) :=
  summable_primeSquares.of_nonneg_of_le (fun _ => by split <;> positivity)
    (fun _ => by split; exact le_rfl; positivity)

private theorem prod_loss_le_sum (f : Nat.Primes → ℝ)
    (hf : ∀ p, f p ∈ Icc (0 : ℝ) 1) (T : Finset Nat.Primes) :
    1 - ∏ p ∈ T, f p ≤ ∑ p ∈ T, (1 - f p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    have h₁ : 0 ≤ 1 - ∏ q ∈ T, f q :=
      sub_nonneg.mpr (Finset.prod_le_one₀ (fun q _ => (hf q).1) (fun q _ => (hf q).2))
    have h₂ := mul_nonneg (sub_nonneg.mpr (hf p).2) h₁
    linarith

private theorem partialProd_loss_le_sum (f : Nat.Primes → ℝ)
    (hf : ∀ p, f p ∈ Icc (0 : ℝ) 1) {y b : ℕ} (hyb : y ≤ b) :
    |(∏ p ∈ primesThrough y, f p) - ∏ p ∈ primesThrough b, f p| ≤
      ∑ p ∈ primesThrough b \ primesThrough y, (1 - f p) := by
  have hsub := primesThrough_mono hyb
  rw [abs_of_nonneg (sub_nonneg.mpr (partialProd_antitone f hf hyb))]
  dsimp only
  have hprod := Finset.prod_sdiff (f := f) hsub
  rw [← hprod]
  rw [show (∏ p ∈ primesThrough y, f p) -
      (∏ p ∈ primesThrough b \ primesThrough y, f p) * (∏ p ∈ primesThrough y, f p) =
    (1 - ∏ p ∈ primesThrough b \ primesThrough y, f p) * ∏ p ∈ primesThrough y, f p by ring]
  have h₁ : 0 ≤ 1 - ∏ p ∈ primesThrough b \ primesThrough y, f p :=
    sub_nonneg.mpr (Finset.prod_le_one₀ (fun p _ => (hf p).1) (fun p _ => (hf p).2))
  calc
    _ ≤ 1 - ∏ p ∈ primesThrough b \ primesThrough y, f p :=
      mul_le_of_le_one_right h₁ (partialProd_mem f hf y).2
    _ ≤ _ := prod_loss_le_sum f hf _

private theorem bounded_integrable {β : Type*} [MeasurableSpace β] {μ : Measure β}
    [IsFiniteMeasure μ] {f : β → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

private theorem mask_loss_bound {β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsFiniteMeasure μ] (G : Set β) (hG : MeasurableSet G)
    (X : β → profiniteIntValue) (hX : Measurable X)
    (d : Nat.Primes → ℕ) [∀ p, NeZero (d p)]
    (w : Nat.Primes → ℝ) (hw : ∀ p, w p ∈ Icc (0 : ℝ) 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hMass : ∀ p, w p * μ.real (G ∩ X ⁻¹' {z | dividesValue (d p) z}) ≤
      C * ((p.val : ℝ)^2)⁻¹)
    (y : ℕ) :
    let f (z : profiniteIntValue) (p : Nat.Primes) := if dividesValue (d p) z then 1 - w p else 1
    let P (b : ℕ) (x : β) := G.indicator (fun x => ∏ p ∈ primesThrough b, f (X x) p) x
    let L (x : β) := G.indicator (fun x => ⨅ b, ∏ p ∈ primesThrough b, f (X x) p) x
    (∫ x, |P y x - L x| ∂μ) ≤ C * primeSquareTail y := by
  let f (z : profiniteIntValue) (p : Nat.Primes) := if dividesValue (d p) z then 1 - w p else 1
  let P (b : ℕ) (x : β) := G.indicator (fun x => ∏ p ∈ primesThrough b, f (X x) p) x
  let L (x : β) := G.indicator (fun x => ⨅ b, ∏ p ∈ primesThrough b, f (X x) p) x
  let H (p : Nat.Primes) := G ∩ X ⁻¹' {z | dividesValue (d p) z}
  change (∫ x, |P y x - L x| ∂μ) ≤ _
  have hH (p : Nat.Primes) : MeasurableSet (H p) :=
    hG.inter (hX (divides_measurableSet (d p)))
  have hf (z : profiniteIntValue) (p : Nat.Primes) : f z p ∈ Icc (0 : ℝ) 1 := by
    dsimp [f]
    split
    · exact ⟨sub_nonneg.mpr (hw p).2, sub_le_self _ (hw p).1⟩
    · simp
  have hPm (b : ℕ) : Measurable (P b) := by
    apply Measurable.indicator _ hG
    apply Finset.measurable_prod
    intro p _
    exact measurable_const.piecewise (hX (divides_measurableSet (d p))) measurable_const
  have hPb (b : ℕ) (x : β) : P b x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ G
    · simpa [P, hx] using partialProd_mem _ (hf (X x)) b
    · simp [P, hx]
  have hP (x : β) : Tendsto (fun b => P b x) atTop (𝓝 (L x)) := by
    by_cases hx : x ∈ G
    · simpa [P, L, hx] using tendsto_partialProd (f (X x)) (hf (X x))
    · simp [P, L, hx]
  have herror (b : ℕ) (x : β) : |P y x - P b x| ≤ 1 := by
    have h₁ := hPb y x
    have h₂ := hPb b x
    exact abs_le.mpr ⟨by linarith [h₁.1, h₂.2], by linarith [h₁.2, h₂.1]⟩
  have ht := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
    (F := fun b x => |P y x - P b x|) (f := fun x => |P y x - L x|)
    (fun b => (continuous_abs.measurable.comp ((hPm y).sub (hPm b))).aestronglyMeasurable) (integrable_const _)
    (fun b => Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using herror b x)
    (Eventually.of_forall fun x => (tendsto_const_nhds.sub (hP x)).abs)
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop y] with b hyb
  let T := primesThrough b \ primesThrough y
  have hint (p : Nat.Primes) : Integrable ((H p).indicator (fun _ => w p)) μ :=
    (integrable_const _).indicator (hH p)
  calc
    (∫ x, |P y x - P b x| ∂μ) ≤ ∫ x, ∑ p ∈ T, (H p).indicator (fun _ => w p) x ∂μ := by
      refine integral_mono (bounded_integrable ((continuous_abs.measurable.comp ((hPm y).sub (hPm b)))) 1
        (by simpa only [abs_abs] using herror b)) (integrable_finsetSum _ fun p _ => hint p) ?_
      intro x
      by_cases hx : x ∈ G
      · simp only [P, indicator_of_mem hx]
        refine (partialProd_loss_le_sum _ (hf (X x)) hyb).trans_eq ?_
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : dividesValue (d p) (X x) <;> simp [f, H, hx, hp]
      · simp [P, H, hx]
    _ = ∑ p ∈ T, w p * μ.real (H p) := by
      rw [integral_finsetSum _ (fun p _ => hint p)]
      apply Finset.sum_congr rfl
      intro p _
      rw [integral_indicator_const _ (hH p), smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ T, C * ((p.val : ℝ)^2)⁻¹ := Finset.sum_le_sum fun p _ => hMass p
    _ ≤ C * primeSquareTail y := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hC
      change _ ≤ ∑' p : Nat.Primes, if y < p.val then ((p.val : ℝ)^2)⁻¹ else 0
      calc
        _ = ∑ p ∈ T, if y < p.val then ((p.val : ℝ)^2)⁻¹ else 0 :=
          Finset.sum_congr rfl fun p hp => (ite_eq_left
            (lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hp).2 (mem_primesThrough.mpr h)))).symm
        _ ≤ _ := (primeTail_summable y).sum_le_tsum _ (fun p _ => by split <;> positivity)

private theorem omittedSquare_bound {β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsFiniteMeasure μ] (G : Set β) (X : β → profiniteIntValue) {C : ℝ} (hC : 0 ≤ C)
    (hMass : ∀ p : Nat.Primes, μ.real (G ∩ X ⁻¹' {z | dividesValue (p.val ^ 2) z}) ≤
      C * ((p.val : ℝ)^2)⁻¹) (y : ℕ) :
    μ.real {x | x ∈ G ∧ omittedSquare y (X x)} ≤ C * primeSquareTail y := by
  let H (p : Nat.Primes) := if y < p.val then G ∩ X ⁻¹' {z | dividesValue (p.val ^ 2) z} else ∅
  have he : {x | x ∈ G ∧ omittedSquare y (X x)} = ⋃ p, H p := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, omittedSquare, SignedResiduesSpec.omittedSquare]
    constructor
    · rintro ⟨hx, p, hp, hd⟩
      exact ⟨p, by simp [H, hx, hp, hd]⟩
    · rintro ⟨p, hp⟩
      by_cases hp' : y < p.val
      · have hh : x ∈ G ∩ X ⁻¹' {z | dividesValue (p.val ^ 2) z} := by
          simpa [H, hp'] using hp
        exact ⟨hh.1, p, hp', hh.2⟩
      · simp [H, hp'] at hp
  rw [he]
  have hsum := (primeTail_summable y).mul_left C
  have hnonneg (p : Nat.Primes) : 0 ≤ C * (if y < p.val then ((p.val : ℝ)^2)⁻¹ else 0) :=
    mul_nonneg hC (by split <;> positivity)
  have hb : μ (⋃ p, H p) ≤ ENNReal.ofReal (C * primeSquareTail y) := calc
    _ ≤ ∑' p, μ (H p) := measure_iUnion_le _
    _ ≤ ∑' p : Nat.Primes, ENNReal.ofReal (C * (if y < p.val then ((p.val : ℝ)^2)⁻¹ else 0)) := by
      apply ENNReal.tsum_le_tsum
      intro p
      by_cases hp : y < p.val
      · simpa only [H, hp, ite_true, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
          ENNReal.ofReal_le_ofReal (hMass p)
      · simp [H, hp]
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum, tsum_mul_left]; rfl
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans
    (ENNReal.toReal_ofReal (mul_nonneg hC (tsum_nonneg fun p => by split <;> positivity))).le


private theorem mask_tails {β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsFiniteMeasure μ] (G : Set β) (hG : MeasurableSet G)
    (X : β → profiniteIntValue) (hX : Measurable X)
    (C : ℝ) (hC : 0 ≤ C)
    (hMass : ∀ (m : ℕ) [NeZero m], μ.real (G ∩ X ⁻¹' {z | dividesValue m z}) ≤ C / m)
    (y : ℕ) :
    μ.real {x | x ∈ G ∧ omittedSquare y (X x)} ≤ C * primeSquareTail y ∧
    (∫ x, |G.indicator (squarefreePartial y ∘ X) x -
      G.indicator (squarefreeMask ∘ X) x| ∂μ) ≤ C * primeSquareTail y ∧
    (∫ x, |G.indicator (totientPartial y ∘ X) x -
      G.indicator (totientMask ∘ X) x| ∂μ) ≤ C * primeSquareTail y := by
  have hSq (p : Nat.Primes) : μ.real (G ∩ X ⁻¹' {z | dividesValue (p.val ^ 2) z}) ≤
      C * ((p.val : ℝ)^2)⁻¹ := by
    have h := hMass (p.val ^ 2)
    have he : ((p.val ^ 2 : ℕ) : ℝ) = (p.val : ℝ)^2 := Nat.cast_pow _ _
    simpa only [he, div_eq_mul_inv] using h
  have h1 := mask_loss_bound μ G hG X hX (fun p => p.val ^ 2) (fun _ => 1)
    (fun _ => by simp) C hC (by simpa only [one_mul] using hSq) y
  have h2 := mask_loss_bound μ G hG X hX (fun p => p.val) (fun p => (p.val : ℝ)⁻¹)
    primeInv_mem C hC (fun p => by
      calc
        _ ≤ (p.val : ℝ)⁻¹ * (C / p.val) := mul_le_mul_of_nonneg_left (hMass p.val) (by positivity)
        _ = _ := by simp only [div_eq_mul_inv, pow_two, mul_inv_rev]; ring) y
  exact ⟨omittedSquare_bound μ G X hC hSq y,
    by simpa only [Function.comp_def, squarefreePartial, squarefreeMask,
      SignedResiduesSpec.squarefreeMask, SignedResiduesSpec.squarefreePartial, sub_self] using h1, h2⟩

private theorem primitiveResidue_eq (s : ℚ) (z : profiniteIntValue) :
    primitiveResidue s z =
      ((primitiveSlope s : ℕ) : profiniteIntValue) * z + diagonalValue (primitiveIntercept s) := by
  change (primitiveSlope s : ℕ) • z + diagonalValue (primitiveIntercept s) = _
  rw [nsmul_eq_mul]

private theorem primitiveResidue_continuous (s : ℚ) : Continuous (primitiveResidue s) := by
  have he : primitiveResidue s = fun z =>
      ((primitiveSlope s : ℕ) : profiniteIntValue) * z + diagonalValue (primitiveIntercept s) :=
    funext (primitiveResidue_eq s)
  rw [he]
  exact (continuous_const.mul continuous_id).add continuous_const

private theorem primitiveResidue_divides_mass (s : ℚ) (m : ℕ) [NeZero m] :
    haarValue.real ((primitiveResidue s) ⁻¹' {z | dividesValue m z}) ≤ (primitiveSlope s : ℕ) / m := by
  let a : ℕ := primitiveSlope s
  let b := primitiveIntercept s
  let : NeZero a := ⟨(primitiveSlope s).ne_zero⟩
  have he : Measure.map (primitiveResidue s) haarValue =
      (a : ℝ≥0∞) • haarValue.restrict {z | residueValue a z = (b : ZMod a)} := by
    have h := ResidueQuotient.affinePushforward a b
    rw [show primitiveResidue s = (fun z => (a : profiniteIntValue) * z + diagonalValue b)
      from funext (primitiveResidue_eq s)]
    exact h
  unfold Measure.real
  rw [← Measure.map_apply (primitiveResidue_continuous s).measurable (divides_measurableSet m),
    he, Measure.smul_apply]
  change ((a : ℝ≥0∞) * (haarValue.restrict _) {z | dividesValue m z}).toReal ≤ _
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := ENNReal.toReal_mono (measure_ne_top haarValue {z | dividesValue m z})
    (Measure.restrict_le_self (μ := haarValue) (s := {z | residueValue a z = (b : ZMod a)})
      ({z | dividesValue m z} : Set profiniteIntValue))
  rw [haar_divides, ENNReal.toReal_inv, ENNReal.toReal_natCast] at h
  exact h

theorem primitiveResidueMaskTails : primitiveResidueMaskTailsStatement := by
  intro s y
  have h := mask_tails haarValue univ MeasurableSet.univ (primitiveResidue s)
    (primitiveResidue_continuous s).measurable ((primitiveSlope s : ℕ) : ℝ)
    (by positivity) (fun m _ => by simpa using primitiveResidue_divides_mass s m) y
  simpa only [mem_univ, true_and, indicator_univ, Function.comp_def] using h

open private uniformPrefix_real_apply from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Ranked.PrimeListTail

private theorem primitive_empirical_divides (s : ℚ) (m : ℕ) [NeZero m] (N : ℕ+) :
    (CoreSpec.uniformPrefix N N.pos : Measure ℕ).real
      {n | 0 < primitiveArgument s n ∧ dividesValue m
        ((primitiveArgument s n).toNat : profiniteIntValue)} ≤
      (primitiveTailConstant s : ℝ) / m := by
  let X (n : ℕ) := (primitiveArgument s n).toNat
  let C := primitiveTailConstant s
  let T : Finset ℕ := (Finset.Icc 1 N.val).filter (fun n : ℕ => 0 < primitiveArgument s n ∧ m ∣ X n)
  have hX (n : ℕ) (hn : n ∈ T) : 0 < primitiveArgument s n ∧ m ∣ X n ∧ n ≤ N.val := by
    rcases Finset.mem_filter.mp hn with ⟨hm, hp, hd⟩
    exact ⟨hp, hd, (Finset.mem_Icc.mp hm).2⟩
  have hcast (n : ℕ) (hn : n ∈ T) : (X n : ℤ) =
      (primitiveSlope s : ℕ) * (n : ℤ) + primitiveIntercept s :=
    Int.toNat_of_nonneg (hX n hn).1.le
  have ha : (0 : ℤ) < (primitiveSlope s : ℕ) := by exact_mod_cast (primitiveSlope s).pos
  have hb : primitiveIntercept s ≤ ((primitiveIntercept s).natAbs : ℤ) := Int.le_natAbs
  have hcard : T.card ≤ (C * N.val) / m := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    apply Finset.card_le_card_of_injOn X
    · intro n hn
      have hn' : (n : ℤ) ≤ N.val := by exact_mod_cast (hX n hn).2.2
      have hN : (1 : ℤ) ≤ N.val := by exact_mod_cast N.pos
      have hle : (X n : ℤ) ≤ ((C * N.val : ℕ) : ℤ) := by
        rw [hcast n hn]
        have h₁ := mul_le_mul_of_nonneg_left hn' ha.le
        have h₂ := mul_le_mul_of_nonneg_left hN (Int.natCast_nonneg (primitiveIntercept s).natAbs)
        change _ ≤ ((((primitiveSlope s : ℕ) + (primitiveIntercept s).natAbs) * N.val : ℕ) : ℤ)
        push_cast only [Nat.cast_mul, Nat.cast_add]
        linarith only [h₁, h₂, hb]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, by exact_mod_cast hle⟩, (hX n hn).2.1⟩
      exact Int.natCast_pos.mp ((hcast n hn).symm ▸ (hX n hn).1)
    · intro n hn k hk he
      have he' := congrArg (fun x : ℕ => (x : ℤ)) he
      rw [hcast n hn, hcast k hk, add_left_inj, mul_right_inj' ha.ne'] at he'
      exact_mod_cast he'
  change ((ShiftLimits.ProcessSpec.uniformPrefix N : Measure ℕ)
    {n | 0 < primitiveArgument s n ∧ dividesValue m (X n : profiniteIntValue)}).toReal ≤ _
  rw [uniformPrefix_real_apply]
  simp only [mem_ofPred_eq, nat_divides]
  change (T.card : ℝ) / N.val ≤ (C : ℝ) / m
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hN : (0 : ℝ) < N.val := by exact_mod_cast N.pos
  have h₁ : (T.card : ℝ) ≤ ((C * N.val / m : ℕ) : ℝ) := by exact_mod_cast hcard
  have h₂ : ((C * N.val / m : ℕ) : ℝ) ≤ ((C * N.val : ℕ) : ℝ) / m := Nat.cast_div_le
  push_cast at h₂
  calc
    _ ≤ ((C : ℝ) * N.val / m) / N.val := div_le_div_of_nonneg_right (h₁.trans h₂) hN.le
    _ = _ := by field_simp

private theorem primitive_empirical_endpoints (s : ℚ) (N : ℕ+) :
    (CoreSpec.uniformPrefix N N.pos : Measure ℕ).real {n | primitiveArgument s n ≤ 0} ≤
      (primitiveIntercept s).natAbs / (N : ℕ) := by
  change ((ShiftLimits.ProcessSpec.uniformPrefix N : Measure ℕ)
    {n | primitiveArgument s n ≤ 0}).toReal ≤ _
  rw [uniformPrefix_real_apply]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : ((Finset.Icc 1 N.val).filter (fun n : ℕ => primitiveArgument s n ≤ 0)) ⊆
      Finset.Icc 1 (primitiveIntercept s).natAbs := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn, hn'⟩
    have ha : (1 : ℤ) ≤ (primitiveSlope s : ℕ) := by exact_mod_cast (primitiveSlope s).pos
    have hm := mul_le_mul_of_nonneg_right ha (Int.natCast_nonneg n)
    have hb : -primitiveIntercept s ≤ ((primitiveIntercept s).natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -primitiveIntercept s))
    have hc : (n : ℤ) ≤ ((primitiveIntercept s).natAbs : ℤ) := by
      change ((primitiveSlope s : ℕ) : ℤ) * (n : ℤ) + primitiveIntercept s ≤ 0 at hn'
      linarith
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, by exact_mod_cast hc⟩
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Icc, add_tsub_cancel_right] at hcard
  exact_mod_cast hcard

private theorem primitiveMaskSample_eq (f : profiniteIntValue → ℝ) (s : ℚ) :
    primitiveMaskSample f s = ({n : ℕ | 0 < primitiveArgument s n} : Set ℕ).indicator
      (fun n => f ((primitiveArgument s n).toNat : profiniteIntValue)) := by
  funext n
  by_cases hn : 0 < primitiveArgument s n <;>
    simp [primitiveMaskSample, SignedResiduesSpec.primitiveMaskSample, CoreSpec.signedExtension, hn]

theorem primitiveEmpiricalMaskTails : primitiveEmpiricalMaskTailsStatement := by
  intro s y N
  let G : Set ℕ := {n | 0 < primitiveArgument s n}
  let X (n : ℕ) : profiniteIntValue := ((primitiveArgument s n).toNat : ℕ)
  have h := mask_tails (CoreSpec.uniformPrefix N N.pos : Measure ℕ) G
    (MeasurableSet.of_discrete) X (measurable_of_countable X) (primitiveTailConstant s : ℝ)
    (by positivity) (fun m _ => primitive_empirical_divides s m N) y
  refine ⟨h.1, ?_, ?_, primitive_empirical_endpoints s N⟩
  · simpa only [G, X, Function.comp_def, primitiveMaskSample_eq] using h.2.1
  · simpa only [G, X, Function.comp_def, primitiveMaskSample_eq] using h.2.2


private theorem primitiveResidue_nat (s : ℚ) (n : ℕ) (hn : 0 < primitiveArgument s n) :
    primitiveResidue s (n : profiniteIntValue) =
      ((primitiveArgument s n).toNat : profiniteIntValue) := by
  rw [primitiveResidue_eq]
  have he : ((primitiveArgument s n).toNat : ℤ) =
      ((primitiveSlope s : ℕ) : ℤ) * (n : ℤ) + primitiveIntercept s :=
    Int.toNat_of_nonneg hn.le
  have h := congrArg (fun z : ℤ => (z : profiniteIntValue)) he
  simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ResidueSpecs.diagonalValue] using h.symm

private theorem measureReal_abs_error {β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsFiniteMeasure μ] {f g : β → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, f x ∈ Icc (0 : ℝ) 1) (hg1 : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {x | ε < |f x - g x|} ≤ (∫ x, |f x - g x| ∂μ) / ε := by
  apply (le_div_iff₀ hε).mpr
  rw [mul_comm]
  have hm : μ.real {x | ε < |f x - g x|} ≤ μ.real {x | ε ≤ |f x - g x|} :=
    measureReal_mono (fun x (hx : ε < |f x - g x|) =>
      (show x ∈ {x | ε ≤ |f x - g x|} from le_of_lt hx)) (measure_ne_top _ _)
  refine le_trans (mul_le_mul_of_nonneg_left hm hε.le) ?_
  apply mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x => abs_nonneg (f x - g x))
  apply bounded_integrable (continuous_abs.measurable.comp (hf.sub hg)) 1
  intro x
  change |(|f x - g x|)| ≤ 1
  rw [abs_abs]
  exact abs_le.mpr ⟨by linarith [(hf1 x).1, (hg1 x).2], by linarith [(hf1 x).2, (hg1 x).1]⟩

private theorem primitiveSample_mem (f : profiniteIntValue → ℝ)
    (hf : ∀ z, f z ∈ Icc (0 : ℝ) 1) (s : ℚ) (n : ℕ) :
    primitiveMaskSample f s n ∈ Icc (0 : ℝ) 1 := by
  rw [primitiveMaskSample_eq]
  by_cases hn : n ∈ {n : ℕ | 0 < primitiveArgument s n}
  · rw [indicator_of_mem hn]
    exact hf _
  · simp [indicator_of_notMem hn]

private theorem empirical_pair_error (N : ℕ+) (s : ℚ) (y : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    (CoreSpec.uniformPrefix N N.pos : Measure ℕ).real {n |
      ε < dist (primitiveMaskSample squarefreeMask s n, primitiveMaskSample totientMask s n)
        (squarefreePartial y (primitiveResidue s (n : profiniteIntValue)),
         totientPartial y (primitiveResidue s (n : profiniteIntValue)))} ≤
      (primitiveIntercept s).natAbs / (N : ℕ) + 2 * ((primitiveTailConstant s : ℝ) * primeSquareTail y / ε) := by
  let μ := (CoreSpec.uniformPrefix N N.pos : Measure ℕ)
  let S : Set ℕ := {n | primitiveArgument s n ≤ 0}
  let D : Set ℕ := {n | ε < |primitiveMaskSample (squarefreePartial y) s n -
      primitiveMaskSample squarefreeMask s n|}
  let A : Set ℕ := {n | ε < |primitiveMaskSample (totientPartial y) s n -
      primitiveMaskSample totientMask s n|}
  have hd : μ.real D ≤ (primitiveTailConstant s : ℝ) * primeSquareTail y / ε :=
    (measureReal_abs_error μ (measurable_of_countable _) (measurable_of_countable _)
      (primitiveSample_mem _ (squarePartial_mem y) s) (primitiveSample_mem _ squareMask_mem s) hε).trans
        (div_le_div_of_nonneg_right (primitiveEmpiricalMaskTails s y N).2.1 hε.le)
  have ha : μ.real A ≤ (primitiveTailConstant s : ℝ) * primeSquareTail y / ε :=
    (measureReal_abs_error μ (measurable_of_countable _) (measurable_of_countable _)
      (primitiveSample_mem _ (totientPartial_mem y) s) (primitiveSample_mem _ totientMask_mem s) hε).trans
        (div_le_div_of_nonneg_right (primitiveEmpiricalMaskTails s y N).2.2.1 hε.le)
  have hs : μ.real S ≤ (primitiveIntercept s).natAbs / (N : ℕ) :=
    (primitiveEmpiricalMaskTails s y N).2.2.2
  calc
    _ ≤ μ.real (S ∪ (D ∪ A)) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro n hn
      by_cases hx : 0 < primitiveArgument s n
      · right
        have he : ∀ f, primitiveMaskSample f s n = f (primitiveResidue s (n : profiniteIntValue)) := by
          intro f
          rw [primitiveResidue_nat s n hx]
          simp [primitiveMaskSample, SignedResiduesSpec.primitiveMaskSample, CoreSpec.signedExtension, hx]
        change ε < _ at hn
        rw [Prod.dist_eq, lt_max_iff, Real.dist_eq, Real.dist_eq] at hn
        -- Rewrite the two continuous partial readings at this positive argument.
        rcases (show ε < |primitiveMaskSample squarefreeMask s n -
            squarefreePartial y (primitiveResidue s (n : profiniteIntValue))| ∨
            ε < |primitiveMaskSample totientMask s n -
            totientPartial y (primitiveResidue s (n : profiniteIntValue))| from hn) with hd' | ha'
        · left
          simpa only [D, mem_ofPred_eq, he (squarefreePartial y), abs_sub_comm] using hd'
        · right
          simpa only [A, mem_ofPred_eq, he (totientPartial y), abs_sub_comm] using ha'
      · exact Or.inl (le_of_not_gt hx)
    _ ≤ μ.real S + (μ.real D + μ.real A) :=
      (measureReal_union_le _ _).trans (add_le_add_right (measureReal_union_le _ _) _)
    _ ≤ _ := by linarith only [hs, hd, ha]

open private weak_of_truncations from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CentredLocal
open private probability_map_comp from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem adjoinSignedResidueMasks_finite {E ι : Type}
    [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (s : ι → ℚ)
    (N : ℕ → ℕ+) (row : ℕ → ℕ → E) (μ : ProbabilityMeasure (E × profiniteIntValue))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hrow : Tendsto (fun j => (CoreSpec.uniformPrefix (N j).val (N j).pos).map
      (fun n : ℕ => (row j n, (n : profiniteIntValue)))) atTop (𝓝 μ)) :
    Tendsto (fun j => (CoreSpec.uniformPrefix (N j).val (N j).pos).map
      (fun n : ℕ => ((row j n, (n : profiniteIntValue)), fun i : ι =>
        (primitiveMaskSample squarefreeMask (s i) n, primitiveMaskSample totientMask (s i) n))))
      atTop (𝓝 (μ.map (fun x => (x, fun i : ι =>
        (squarefreeMask (primitiveResidue (s i) x.2), totientMask (primitiveResidue (s i) x.2)))))) := by
  let ν := fun j => CoreSpec.uniformPrefix (N j).val (N j).pos
  let X := fun j (n : ℕ) => (row j n, (n : profiniteIntValue))
  let Y := fun (_ : ℕ) (n : ℕ) (i : ι) =>
    (primitiveMaskSample squarefreeMask (s i) n, primitiveMaskSample totientMask (s i) n)
  let Y₀ := fun (x : E × profiniteIntValue) (i : ι) =>
    (squarefreeMask (primitiveResidue (s i) x.2), totientMask (primitiveResidue (s i) x.2))
  let W₀ := fun y (x : E × profiniteIntValue) (i : ι) =>
    (squarefreePartial y (primitiveResidue (s i) x.2), totientPartial y (primitiveResidue (s i) x.2))
  have hW (y : ℕ) : Continuous (W₀ y) := continuous_pi fun i =>
    ((continuous_partial y).1.comp ((primitiveResidue_continuous (s i)).comp continuous_snd)).prodMk
      ((continuous_partial y).2.comp ((primitiveResidue_continuous (s i)).comp continuous_snd))
  have hY : Measurable Y₀ := measurable_pi_iff.mpr fun i =>
    (maskMeasurability.2.1.comp ((primitiveResidue_continuous (s i)).measurable.comp measurable_snd)).prodMk
      (maskMeasurability.2.2.comp ((primitiveResidue_continuous (s i)).measurable.comp measurable_snd))
  apply weak_of_truncations ν μ X Y Y₀ (fun y j n => W₀ y (X j n)) W₀ hY
    (fun y => (hW y).measurable)
  · intro y
    have hcont : Continuous (fun x : E × profiniteIntValue => (x, W₀ y x)) :=
      continuous_id.prodMk (hW y)
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hrow hcont
    simpa only [probability_map_comp _ (measurable_of_countable _) hcont.measurable,
      Function.comp_def, ν, X] using h
  · apply tendstoInMeasure_of_tendsto_ae (fun y => (hW y).measurable.aestronglyMeasurable)
    exact Eventually.of_forall fun x => tendsto_pi_nhds.mpr fun i =>
      ((maskProductsConverge.1 (primitiveResidue (s i) x.2)).1).prodMk_nhds
        ((maskProductsConverge.1 (primitiveResidue (s i) x.2)).2)
  · intro ε hε δ hδ
    let C : ℝ := ∑ i : ι, (primitiveTailConstant (s i) : ℝ)
    let B : ℝ := ∑ i : ι, ((primitiveIntercept (s i)).natAbs : ℝ)
    have hy : Tendsto (fun y => 2 * (C * primeSquareTail y / ε)) atTop (𝓝 0) := by
      simpa using ((primeSquareTail_tendsto.const_mul C).div_const ε).const_mul 2
    have hj : Tendsto (fun j => B / ((N j).val : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp hN : Tendsto (fun j => ((N j).val : ℝ)) atTop atTop)).const_mul B
    filter_upwards [hy.eventually_lt_const (half_pos hδ)] with y hy'
    filter_upwards [hj.eventually_lt_const (half_pos hδ)] with j hj'
    let S (i : ι) := {n : ℕ | ε < dist (Y j n i) (W₀ y (X j n) i)}
    calc
      _ ≤ (ν j : Measure ℕ).real (⋃ i, S i) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro n hn
        by_contra h
        have hall (i : ι) : dist (Y j n i) (W₀ y (X j n) i) ≤ ε := by
          apply le_of_not_gt
          exact fun hi => h (mem_iUnion.mpr ⟨i, hi⟩)
        exact (not_lt_of_ge ((dist_pi_le_iff hε.le).mpr hall)) hn
      _ ≤ ∑ i : ι, (ν j : Measure ℕ).real (S i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : ι, ((primitiveIntercept (s i)).natAbs / ((N j).val : ℝ) +
            2 * ((primitiveTailConstant (s i) : ℝ) * primeSquareTail y / ε)) :=
        Finset.sum_le_sum fun i _ => empirical_pair_error (N j) (s i) y hε
      _ = B / ((N j).val : ℝ) + 2 * (C * primeSquareTail y / ε) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div, Finset.sum_mul, B, C]
      _ < δ := by linarith

theorem adjoinSignedResidueMasks : adjoinSignedResidueMasksStatement := by
  intro E _ _ _ _ N row μ hN hrow
  let X := fun j (n : ℕ) => (row j n, (n : profiniteIntValue))
  let Y := fun (n : ℕ) (s : ℚ) =>
    (primitiveMaskSample squarefreeMask s n, primitiveMaskSample totientMask s n)
  let Y₀ := fun (x : E × profiniteIntValue) (s : ℚ) =>
    (squarefreeMask (primitiveResidue s x.2), totientMask (primitiveResidue s x.2))
  let ν := fun j => (CoreSpec.uniformPrefix (N j).val (N j).pos).map
    (fun n : ℕ => (X j n, Y n))
  let limitLaw := μ.map (fun x => (x, Y₀ x))
  change Tendsto ν atTop (𝓝 limitLaw)
  let encode (x : (E × profiniteIntValue) × (ℚ → ℝ × ℝ)) (s : ℚ) := (x.1, x.2 s)
  let decode (x : ℚ → (E × profiniteIntValue) × (ℝ × ℝ)) : (E × profiniteIntValue) × (ℚ → ℝ × ℝ) := ((x 0).1, fun s => (x s).2)
  have he : Continuous encode := continuous_pi fun s =>
    continuous_fst.prodMk ((continuous_apply s).comp continuous_snd)
  have hd : Continuous decode := ((continuous_apply (0 : ℚ)).fst).prodMk
    (continuous_pi fun s => (continuous_apply s).snd)
  have hY : Measurable Y₀ := measurable_pi_iff.mpr fun s =>
    (maskMeasurability.2.1.comp ((primitiveResidue_continuous s).measurable.comp measurable_snd)).prodMk
      (maskMeasurability.2.2.comp ((primitiveResidue_continuous s).measurable.comp measurable_snd))
  let : OpensMeasurableSpace (ℚ → (E × profiniteIntValue) × ℝ × ℝ) :=
    @BorelSpace.opensMeasurable _ _ _ Pi.borelSpace
  have hp : Tendsto (fun j => (ν j).map encode) atTop (𝓝 (limitLaw.map encode)) := by
    apply (ComplexShiftLimits.WindowConvergence.weakConverges_product_iff
      (E := fun _ : ℚ => (E × profiniteIntValue) × (ℝ × ℝ)) _ _).mpr
    intro H
    let : OpensMeasurableSpace (H → (E × profiniteIntValue) × ℝ × ℝ) :=
      @BorelSpace.opensMeasurable _ _ _ Pi.borelSpace
    let pack (x : (E × profiniteIntValue) × (H → ℝ × ℝ)) (s : H) := (x.1, x.2 s)
    have hpack : Continuous pack := continuous_pi fun s =>
      continuous_fst.prodMk ((continuous_apply s).comp continuous_snd)
    have h := adjoinSignedResidueMasks_finite (fun s : H => s.val) N row μ hN hrow
    have h' := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hpack
    let R := H.restrict (π := fun _ => (E × profiniteIntValue) × (ℝ × ℝ))
    have hR : Measurable R := (Finset.continuous_restrict H).measurable
    have hgraph : Measurable (fun x => (x, Y₀ x)) := measurable_id.prodMk hY
    have hgraphH : Measurable (fun x => (x, fun s : H => Y₀ x s.val)) :=
      measurable_id.prodMk ((Finset.continuous_restrict H).measurable.comp hY)
    have hlim : (limitLaw.map encode).map R =
        (μ.map (fun x => (x, fun s : H => Y₀ x s.val))).map pack := by
      dsimp only [limitLaw]
      rw [probability_map_comp _ hgraph he.measurable,
        probability_map_comp _ (he.measurable.comp hgraph) hR,
        probability_map_comp _ hgraphH hpack.measurable]
      rfl
    have hseq (j : ℕ) : ((ν j).map encode).map R =
        ((CoreSpec.uniformPrefix (N j).val (N j).pos).map
          (fun n : ℕ => (X j n, fun s : H => Y n s.val))).map pack := by
      dsimp only [ν]
      rw [probability_map_comp _ (measurable_of_countable _) he.measurable,
        probability_map_comp _ (measurable_of_countable _) hR,
        probability_map_comp _ (measurable_of_countable _) hpack.measurable]
      rfl
    change Tendsto (fun j => ((ν j).map encode).map R) atTop (𝓝 ((limitLaw.map encode).map R))
    simpa only [hseq, hlim] using h'
  have hmap (law : ProbabilityMeasure ((E × profiniteIntValue) × (ℚ → ℝ × ℝ))) : (law.map encode).map decode = law := by
    rw [probability_map_comp _ he.measurable hd.measurable, show decode ∘ encode = id from rfl]
    exact Subtype.ext Measure.map_id
  simpa only [hmap] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp hd

end
end ArithmeticShiftLaws
