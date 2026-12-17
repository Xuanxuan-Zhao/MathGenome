import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueSampling
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.MeasureTheory.Measure.Portmanteau
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ResidueBackground
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators

namespace ComplexShiftLimits.ResidueSampling

open ResidueSpec ResidueSamplingSpec
open ShiftSpec (Positive uniformPrefix)
open OrdinaryV89.ProfiniteInt (continuous_residue residue_compatible primeIndex)
open OrdinaryV89.ApResidueLawsSpec (Modulus)

noncomputable section

theorem valuationNatCast : valuationNatCastStatement := by
  intro p n
  change (n : OrdinaryV89.PrimeIntegers p).valuation = n.factorization p.val
  rw [Nat.factorization_def _ p.property]
  exact Int.ofNat_inj.mp (by rw [← PadicInt.valuation_coe, PadicInt.coe_natCast,
    Padic.valuation_natCast])

open private conductorPart_dvd from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ResidueBackground

private theorem localCharacter_coe (χ : ModelCharacter) (z : ProfiniteInt) :
    (ResidueSpec.localCharacter χ z : ℂ) =
      if IsUnit (ResidueSpec.residue χ.level.val (ResidueSpec.stripConductor χ z)) then
        χ.character (ResidueSpec.residue χ.level.val (ResidueSpec.stripConductor χ z)) else 1 := by
  unfold ResidueSpec.localCharacter
  dsimp only
  erw [apply_dite (fun x : Circle => (x : ℂ)), dite_eq_ite]
  rfl

theorem characterNatCast : characterNatCastStatement := by
  intro χ n hn
  let d := ShiftLimits.ResidueBackgroundSpec.conductorPart χ n
  have hd : d ∣ n := conductorPart_dvd χ hn
  have hdz : d ≠ 0 := fun hd0 => hn.ne' (Nat.zero_dvd.mp (hd0 ▸ hd))
  have heq : ResidueSpec.conductorPart χ (n : ProfiniteInt) = d := by
    dsimp only [ResidueSpec.conductorPart, d, ShiftLimits.ResidueBackgroundSpec.conductorPart]
    rw [Finset.prod_subtype _ (fun _ => Iff.rfl) (fun p : ℕ => p ^ n.factorization p)]
    exact Finset.prod_congr rfl fun p _ => by rw [valuationNatCast]; rfl
  have hstrip : ResidueSpec.stripConductor χ (n : ProfiniteInt) = (n / d : ℕ) := by
    funext p
    change ResidueSpec.divideLocal p (ResidueSpec.conductorPart χ (n : ProfiniteInt))
      (n : OrdinaryV89.PrimeIntegers p) = _
    rw [heq]
    have hmul : (↑(n / d) : OrdinaryV89.PrimeIntegers p) * (d : OrdinaryV89.PrimeIntegers p) =
        n := by rw [← Nat.cast_mul, Nat.div_mul_cancel hd]
    rw [← hmul]
    exact divideLocalOfMul p hdz _
  obtain ⟨hc, hχ⟩ := ShiftLimits.ResidueBackground.characterStrip χ n hn
  have hu : IsUnit ((n / d : ℕ) : ZMod χ.level.val) :=
    (ZMod.isUnit_iff_coprime _ _).2 hc
  apply Subtype.ext
  change ((ResidueSpec.localCharacter χ (n : ProfiniteInt) : Circle) : ℂ) = _
  rw [localCharacter_coe, hstrip, map_natCast, ite_eq_left hu]
  exact hχ.symm

private theorem valuation_stable {p : Nat.Primes} {b : ℕ} {z z' : ProfiniteInt}
    (hz : ¬ (b : WithTop ℤ) ≤ ResidueSpec.extendedValuation p z)
    (he : ResidueSpec.residue (p.val ^ b) z' = ResidueSpec.residue (p.val ^ b) z) :
    ResidueSpec.valuation p z' = ResidueSpec.valuation p z := by
  have hz' : ¬ (b : WithTop ℤ) ≤ ResidueSpec.extendedValuation p z' := by
    rw [leExtendedValuationIffResidueZero, he, ← leExtendedValuationIffResidueZero]
    exact hz
  have hz0 : z p ≠ 0 := fun h => hz (by rw [extendedValuationAtZero p z h]; exact le_top)
  have hz'0 : z' p ≠ 0 := fun h => hz' (by rw [extendedValuationAtZero p z' h]; exact le_top)
  have hbounds : ResidueSpec.valuation p z < b ∧ ResidueSpec.valuation p z' < b := by
    rw [extendedValuationOfNonzero p z hz0] at hz
    rw [extendedValuationOfNonzero p z' hz'0] at hz'
    exact ⟨by exact_mod_cast lt_of_not_ge hz, by exact_mod_cast lt_of_not_ge hz'⟩
  have thresh (j : ℕ) (hj : j ≤ b) :
      j ≤ ResidueSpec.valuation p z' ↔ j ≤ ResidueSpec.valuation p z := by
    have hr : ResidueSpec.residue (p.val ^ j) z' = ResidueSpec.residue (p.val ^ j) z := by
      rw [← residue_compatible _ _ (pow_dvd_pow p.val hj) z',
        ← residue_compatible _ _ (pow_dvd_pow p.val hj) z, he]
    have ht : (j : WithTop ℤ) ≤ ResidueSpec.extendedValuation p z' ↔
        (j : WithTop ℤ) ≤ ResidueSpec.extendedValuation p z := by
      rw [leExtendedValuationIffResidueZero, leExtendedValuationIffResidueZero, hr]
    rw [extendedValuationOfNonzero p z' hz'0, extendedValuationOfNonzero p z hz0] at ht
    exact_mod_cast ht
  exact le_antisymm ((thresh _ hbounds.2.le).mp le_rfl) ((thresh _ hbounds.1.le).mpr le_rfl)

theorem valuationReading : valuationReadingStatement := by
  intro p b
  refine ⟨fun r => ResidueSpec.valuation p (r.val : ProfiniteInt), fun z hz => ?_⟩
  apply valuation_stable hz
  rw [map_natCast, ZMod.natCast_zmod_val]

private theorem conductorPart_ne_zero (χ : ModelCharacter) (z : ProfiniteInt) :
    ResidueSpec.conductorPart χ z ≠ 0 := by
  unfold ResidueSpec.conductorPart
  exact Finset.prod_ne_zero_iff.mpr fun p _ =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero

private theorem conductorPart_dvd_pow (χ : ModelCharacter) (z : ProfiniteInt) (b : ℕ)
    (hz : ∀ p : χ.level.val.primeFactors,
      ¬ (b : WithTop ℤ) ≤ ResidueSpec.extendedValuation (primeIndex p) z) :
    ResidueSpec.conductorPart χ z ∣ χ.level.val ^ b := by
  rw [ResidueSpec.conductorPart]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp r hr hpr
    change IsRelPrime (p.val ^ ResidueSpec.valuation (primeIndex p) z)
      (r.val ^ ResidueSpec.valuation (primeIndex r) z)
    exact Nat.coprime_iff_isRelPrime.mp
      (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
        (Nat.prime_of_mem_primeFactors r.property)).mpr (fun h => hpr (Subtype.ext h))).pow _ _)
  · intro p hp
    let P := primeIndex p
    have h := hz p
    have hz0 : z P ≠ 0 := fun he => h (by rw [extendedValuationAtZero P z he]; exact le_top)
    rw [extendedValuationOfNonzero P z hz0] at h
    have hlt : ResidueSpec.valuation P z < b := by exact_mod_cast lt_of_not_ge h
    exact (pow_dvd_pow p.val hlt.le).trans (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors p.property) b)

private theorem stripConductor_factor (χ : ModelCharacter) (z : ProfiniteInt) :
    (ResidueSpec.conductorPart χ z : ProfiniteInt) * ResidueSpec.stripConductor χ z = z := by
  let d := ResidueSpec.conductorPart χ z
  letI : NeZero d := ⟨conductorPart_ne_zero χ z⟩
  have hzero : ResidueSpec.residue d z = 0 := by
    let a := (ResidueSpec.residue d z).val
    have hd : d ∣ a := by
      dsimp [d]
      rw [ResidueSpec.conductorPart]
      apply Finset.prod_dvd_of_isRelPrime
      · intro p hp r hr hpr
        change IsRelPrime (p.val ^ ResidueSpec.valuation (primeIndex p) z)
          (r.val ^ ResidueSpec.valuation (primeIndex r) z)
        exact Nat.coprime_iff_isRelPrime.mp
          (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
            (Nat.prime_of_mem_primeFactors r.property)).mpr (fun h => hpr (Subtype.ext h))).pow _ _)
      · intro p hp
        let P := primeIndex p
        let e := ResidueSpec.valuation P z
        have hpd : P.val ^ e ∣ d :=
          Finset.dvd_prod_of_mem (fun t : χ.level.val.primeFactors =>
            t.val ^ ResidueSpec.valuation (primeIndex t) z) (Finset.mem_univ p)
        have hpz : ResidueSpec.residue (P.val ^ e) z = 0 := by
          apply (leExtendedValuationIffResidueZero P z e).mp
          by_cases h : z P = 0
          · rw [extendedValuationAtZero P z h]; exact le_top
          · rw [extendedValuationOfNonzero P z h]; exact le_rfl
        have ha : (a : ZMod (P.val ^ e)) = 0 := by
          rw [← map_natCast (ZMod.castHom hpd (ZMod (P.val ^ e))), ZMod.natCast_zmod_val,
            residue_compatible _ _ hpd, hpz]
        exact (ZMod.natCast_eq_zero_iff _ _).mp ha
    rw [← ZMod.natCast_zmod_val (ResidueSpec.residue d z)]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  obtain ⟨y, hy⟩ : z ∈ range (fun y : ProfiniteInt => (d : ProfiniteInt) * y) := by
    rw [← ResidueCRT.residueKernel d]
    exact hzero
  have hstrip : ResidueSpec.stripConductor χ z = y := by
    funext p
    change ResidueSpec.divideLocal p d (z p) = y p
    rw [← hy]
    change ResidueSpec.divideLocal p d ((d : OrdinaryV89.PrimeIntegers p) * y p) = y p
    rw [mul_comm]
    exact divideLocalOfMul p (NeZero.ne d) _
  rw [hstrip]
  exact hy

theorem characterReading : characterReadingStatement := by
  intro χ b
  let q := χ.level.val
  let m := q * q ^ b
  letI : NeZero q := ⟨χ.level.ne_zero⟩
  letI : NeZero m := ⟨mul_ne_zero (NeZero.ne q) (pow_ne_zero _ (NeZero.ne q))⟩
  refine ⟨⟨m, Nat.pos_of_ne_zero (NeZero.ne m)⟩,
    fun r => ResidueSpec.localCharacter χ (r.val : ProfiniteInt), fun z hz => ?_⟩
  let z' : ProfiniteInt := (ResidueSpec.residue m z).val
  change ResidueSpec.localCharacter χ z' = ResidueSpec.localCharacter χ z
  have hm : ResidueSpec.residue m z' = ResidueSpec.residue m z := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have he : ResidueSpec.conductorPart χ z' = ResidueSpec.conductorPart χ z := by
    unfold ResidueSpec.conductorPart
    apply Finset.prod_congr rfl
    intro p _
    congr 1
    apply valuation_stable (hz p)
    have hp : (primeIndex p).val ^ b ∣ m :=
      (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors p.property) b).trans (dvd_mul_left _ _)
    rw [← residue_compatible _ _ hp z', ← residue_compatible _ _ hp z, hm]
  let d := ResidueSpec.conductorPart χ z
  letI : NeZero d := ⟨conductorPart_ne_zero χ z⟩
  have hdm : d * q ∣ m := by
    dsimp [m]
    rw [mul_comm d q]
    exact Nat.mul_dvd_mul_left _ (conductorPart_dvd_pow χ z b hz)
  have hr : ResidueSpec.residue (d * q) z' = ResidueSpec.residue (d * q) z := by
    rw [← residue_compatible _ _ hdm z', ← residue_compatible _ _ hdm z, hm]
  have hzmul := stripConductor_factor χ z
  have hz'mul := stripConductor_factor χ z'
  rw [he] at hz'mul
  have hread := (OrdinaryV89.ApDivision.residue_multiply_eq_iff d q
    (ResidueSpec.stripConductor χ z) (ResidueSpec.residue q (ResidueSpec.stripConductor χ z))).mpr rfl
  change ResidueSpec.residue (d * q) ((d : ProfiniteInt) * ResidueSpec.stripConductor χ z) = _ at hread
  rw [hzmul] at hread
  rw [← hr, ← hz'mul] at hread
  have hfin := (OrdinaryV89.ApDivision.residue_multiply_eq_iff d q
    (ResidueSpec.stripConductor χ z') (ResidueSpec.residue q (ResidueSpec.stripConductor χ z))).mp hread
  change ResidueSpec.residue χ.level.val (ResidueSpec.stripConductor χ z') =
    ResidueSpec.residue χ.level.val (ResidueSpec.stripConductor χ z) at hfin
  apply Subtype.ext
  rw [localCharacter_coe, localCharacter_coe, hfin]

private def fiber (q : ℕ) [NeZero q] (r : ZMod q) : Set ProfiniteInt :=
  {z | ResidueSpec.residue q z = r}

private theorem fiber_open (q : ℕ) [NeZero q] (r : ZMod q) :
    IsOpen (fiber q r) :=
  (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber q r).2

private theorem count_fiber (q : ℕ) [NeZero q] (r : ZMod q) (T : ℕ) :
    |(((Finset.Icc 1 T).filter (fun n : ℕ => (n : ZMod q) = r)).card : ℝ) -
      (T : ℝ) / q| ≤ 1 := by
  let v := (r - 1).val
  have hc : ((Finset.Icc 1 T).filter (fun n : ℕ => (n : ZMod q) = r)).card =
      Nat.count (fun n => n ≡ v [MOD q]) T := by
    rw [Nat.count_eq_card_filter_range]
    symm
    apply Finset.card_bij (fun n _ => n + 1)
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      rw [← ZMod.natCast_eq_natCast_iff] at hn
      have hv : (v : ZMod q) = r - 1 := ZMod.natCast_zmod_val _
      rw [hn.2, hv, sub_add_cancel]
    · intro n _ m _ h
      omega
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have h1 : n - 1 + 1 = n := by omega
      refine ⟨n - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, h1⟩
      rw [← ZMod.natCast_eq_natCast_iff, show (v : ZMod q) = r - 1 from ZMod.natCast_zmod_val _]
      have hcast : ((n - 1 : ℕ) : ZMod q) + 1 = r := by
        exact calc
          _ = ((n - 1 + 1 : ℕ) : ZMod q) := by rw [Nat.cast_add, Nat.cast_one]
          _ = r := by rw [h1, hn.2]
      exact eq_sub_of_add_eq hcast
  rw [hc, Nat.count_modEq_card T (Nat.pos_of_ne_zero (NeZero.ne q)) v, Nat.cast_add]
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 : (↑(T / q) : ℝ) ≤ (T : ℝ) / q := by
    rw [le_div_iff₀ hq, ← Nat.cast_mul]
    exact_mod_cast Nat.div_mul_le_self T q
  have h2 : (T : ℝ) / q < ((T / q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hq, ← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_mul]
    exact_mod_cast (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne q))).mp
      (Nat.lt_succ_self (T / q))
  rw [abs_le]
  split_ifs <;> simp only [Nat.cast_zero, Nat.cast_one] <;> constructor <;> linarith

private def clip (t : ℝ) : ℝ := max 0 (min t 1)

private theorem position_icdf (t : ℝ) :
    positionMeasure (Iic t) = ENNReal.ofReal (clip t) := by
  have h : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 (min t 1) := by
    ext x
    simp [and_left_comm]
  rw [positionMeasure, Measure.restrict_apply measurableSet_Iic, h, Real.volume_Icc, sub_zero]
  simp [clip, ENNReal.ofReal_max]

private theorem cdf_mass (N : Positive) (q : ℕ) [NeZero q] (r : ZMod q) (t : ℝ) :
    (residuePositionEmpirical N : Measure (ProfiniteInt × ℝ)) (fiber q r ×ˢ Iic t) =
      ((((Finset.Icc 1 ⌊(N.val : ℝ) * clip t⌋₊).filter
        (fun n : ℕ => (n : ZMod q) = r)).card : ℕ) : ℝ≥0∞) / N.val := by
  classical
  have hN : 0 < (N.val : ℝ) := by exact_mod_cast N.property
  have hc0 : 0 ≤ clip t := le_max_left _ _
  have hc1 : clip t ≤ 1 := max_le (by norm_num) (min_le_right _ _)
  let T := ⌊(N.val : ℝ) * clip t⌋₊
  have hT : T ≤ N.val := by
    have h := Nat.floor_le (mul_nonneg hN.le hc0)
    have hle : (T : ℝ) ≤ (N.val : ℝ) := h.trans (mul_le_of_le_one_right hN.le hc1)
    exact_mod_cast hle
  let s := (Finset.Icc 1 T).filter (fun n : ℕ => (n : ZMod q) = r)
  let g := fun n : ℕ => ((n : ProfiniteInt), (n : ℝ) / N.val)
  have hg : Measurable g := measurable_of_countable _
  have hset : (Finset.Icc 1 N.val ∩ (Finset.Icc 1 N.val).filter
      (fun n => g n ∈ fiber q r ×ˢ Iic t)) = s := by
    ext n
    simp only [s, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc, and_self_left]
    have hres : ResidueSpec.residue q (n : ProfiniteInt) = (n : ZMod q) := map_natCast _ n
    change ((1 ≤ n ∧ n ≤ N.val) ∧ (ResidueSpec.residue q (n : ProfiniteInt) = r ∧
      (n : ℝ) / N.val ≤ t)) ↔ (1 ≤ n ∧ n ≤ T) ∧ (n : ZMod q) = r
    rw [hres, Nat.le_floor_iff (mul_nonneg hN.le hc0)]
    constructor
    · rintro ⟨⟨hn, hnN⟩, hr, ht⟩
      refine ⟨⟨hn, (div_le_iff₀ hN).mp ?_ |>.trans_eq (mul_comm _ _)⟩, hr⟩
      have h1 : (n : ℝ) / N.val ≤ 1 := (div_le_one hN).mpr (by exact_mod_cast hnN)
      exact (le_min ht h1).trans (le_max_right _ _)
    · rintro ⟨⟨hn, hnT⟩, hr⟩
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hnt : (n : ℝ) / N.val ≤ clip t := (div_le_iff₀ hN).mpr (by rwa [mul_comm])
      have ht0 : 0 < clip t := (div_pos hn0 hN).trans_le hnt
      have hclip : clip t ≤ t := by
        have hh : 0 < min t 1 := by simpa only [clip, lt_max_iff, lt_irrefl, false_or] using ht0
        exact (max_eq_right hh.le).le.trans (min_le_left _ _)
      exact ⟨⟨hn, (Nat.le_floor_iff (mul_nonneg hN.le hc0)).mpr hnT |>.trans hT⟩,
        hr, hnt.trans hclip⟩
  change (((uniformPrefix N).map g) : Measure (ProfiniteInt × ℝ)) _ = _
  rw [ProbabilityMeasure.toMeasure_map (uniformPrefix N) (f := g),
    Measure.map_apply hg ((fiber_open q r).measurableSet.prod measurableSet_Iic)]
  change uniformOn (Icc 1 N.val) (g ⁻¹' (fiber q r ×ˢ Iic t)) = _
  rw [uniformOn, ProbabilityTheory.cond_apply (measurableSet_Icc : MeasurableSet (Icc 1 N.val))]
  have hcoe : (g ⁻¹' (fiber q r ×ˢ Iic t)) ∩ Icc 1 N.val = (s : Set ℕ) := by
    rw [← hset]
    ext n
    simp [and_comm]
  rw [inter_comm (Icc 1 N.val), hcoe, Measure.count_apply_finset, ← Finset.coe_Icc, Measure.count_apply_finset, Nat.card_Icc]
  simp [s, T, ENNReal.div_eq_inv_mul]

private theorem cdf_tendsto (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (q : ℕ) [NeZero q] (r : ZMod q) (t : ℝ) :
    Tendsto (fun j => (residuePositionEmpirical (N j) : Measure (ProfiniteInt × ℝ))
      (fiber q r ×ˢ Iic t)) atTop
      (𝓝 ((residuePositionLaw : Measure (ProfiniteInt × ℝ)) (fiber q r ×ˢ Iic t))) := by
  let T (j : ℕ) := ⌊((N j).val : ℝ) * clip t⌋₊
  let C (j : ℕ) := ((Finset.Icc 1 (T j)).filter (fun n : ℕ => (n : ZMod q) = r)).card
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hn (j : ℕ) : 0 < ((N j).val : ℝ) := by exact_mod_cast (N j).property
  have hc0 : 0 ≤ clip t := le_max_left _ _
  have hC : Tendsto (fun j => (C j : ℝ) / (N j).val) atTop (𝓝 (clip t / q)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h_inv : Tendsto (fun j => (((N j).val : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
    refine squeeze_zero (fun _ => dist_nonneg) ?_ (by simpa using h_inv.const_mul (1 + (q : ℝ)⁻¹))
    intro j
    have hf1 := Nat.floor_le (mul_nonneg (hn j).le hc0)
    have hf2 := Nat.lt_floor_add_one (((N j).val : ℝ) * clip t)
    have hfloor : |(T j : ℝ) - (N j).val * clip t| ≤ 1 :=
      abs_le.mpr ⟨by dsimp [T]; linarith, by dsimp [T]; linarith⟩
    have hcount := count_fiber q r (T j)
    have heq : (C j : ℝ) / (N j).val - clip t / q =
        (((C j : ℝ) - (T j : ℝ) / q) + ((T j : ℝ) - (N j).val * clip t) / q) / (N j).val := by
      field_simp [ne_of_gt (hn j), hq.ne']
      ring
    rw [Real.dist_eq, heq, abs_div, abs_of_pos (hn j), div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (hn j).le)
    refine (abs_add_le _ _).trans (add_le_add hcount ?_)
    rw [abs_div, abs_of_pos hq]
    simpa only [one_div] using div_le_div_of_nonneg_right hfloor hq.le
  simp only [cdf_mass]
  change Tendsto (fun j => (C j : ℝ≥0∞) / (N j).val) atTop
    (𝓝 ((ResidueSpec.residueHaar.prod positionMeasure) (fiber q r ×ˢ Iic t)))
  letI : IsProbabilityMeasure positionMeasure := ⟨by simp [positionMeasure]⟩
  rw [Measure.prod_prod, show ResidueSpec.residueHaar (fiber q r) = (q : ℝ≥0∞)⁻¹ from
    OrdinaryV89.ProfiniteInt.haar_residue_mass q r, position_icdf]
  convert ENNReal.tendsto_ofReal hC using 1
  · ext j
    rw [ENNReal.ofReal_div_of_pos (hn j), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  · rw [ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]

open private fiber_subset_of_mem_nhds from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws

theorem residuePosition : residuePositionStatement := by
  intro N hN
  let S : Set (Set (ProfiniteInt × ℝ)) :=
    {s | ∃ (q : Modulus) (r : ZMod q.val) (a b : ℝ), s = fiber q.val r ×ˢ Ioc a b}
  have hpi : IsPiSystem S := by
    rintro _ ⟨q, r, a, b, rfl⟩ _ ⟨q', r', a', b', rfl⟩ ⟨⟨z,t⟩, hz, hz'⟩
    let m : Modulus := ⟨q.val.lcm q'.val, Nat.lcm_ne_zero q.property q'.property⟩
    letI : NeZero m.val := ⟨m.property⟩
    refine ⟨m, ResidueSpec.residue m.val z, max a a', min b b', ?_⟩
    have left (x : ProfiniteInt) (hx : ResidueSpec.residue m.val x = ResidueSpec.residue m.val z) :
        ResidueSpec.residue q.val x = r := by
      rw [← residue_compatible _ _ (show q.val ∣ m.val from Nat.dvd_lcm_left _ _) x,
        hx, residue_compatible]
      exact hz.1
    have right (x : ProfiniteInt) (hx : ResidueSpec.residue m.val x = ResidueSpec.residue m.val z) :
        ResidueSpec.residue q'.val x = r' := by
      rw [← residue_compatible _ _ (show q'.val ∣ m.val from Nat.dvd_lcm_right _ _) x,
        hx, residue_compatible]
      exact hz'.1
    have back (x : ProfiniteInt) (hx : ResidueSpec.residue q.val x = r)
        (hy : ResidueSpec.residue q'.val x = r') :
        ResidueSpec.residue m.val x = ResidueSpec.residue m.val z := by
      let i := (ResidueSpec.residue m.val x).val
      let j := (ResidueSpec.residue m.val z).val
      have hmod (k : ℕ) [NeZero k] (hk : k ∣ m.val)
          (hk' : ResidueSpec.residue k x = ResidueSpec.residue k z) :
          i ≡ j [MOD k] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        change ((ResidueSpec.residue m.val x).val : ZMod k) =
          ((ResidueSpec.residue m.val z).val : ZMod k)
        rw [← map_natCast (ZMod.castHom hk (ZMod k)), ZMod.natCast_zmod_val,
          residue_compatible, ← map_natCast (ZMod.castHom hk (ZMod k)),
          ZMod.natCast_zmod_val, residue_compatible, hk']
      have hh := Nat.mod_lcm (hmod q.val (Nat.dvd_lcm_left _ _) (hx.trans hz.1.symm))
        (hmod q'.val (Nat.dvd_lcm_right _ _) (hy.trans hz'.1.symm))
      change i ≡ j [MOD m.val] at hh
      simpa only [i, j, ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff i j m.val).2 hh
    ext ⟨x,u⟩
    simp only [mem_inter_iff, mem_prod, mem_Ioc, max_lt_iff, le_min_iff, fiber, mem_ofPred_eq]
    exact ⟨fun h => ⟨back x h.1.1 h.2.1, ⟨h.1.2.1,h.2.2.1⟩,h.1.2.2,h.2.2.2⟩,
      fun h => ⟨⟨left x h.1,h.2.1.1,h.2.2.1⟩,right x h.1,h.2.1.2,h.2.2.2⟩⟩
  apply hpi.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨q, r, a, b, rfl⟩
    exact (fiber_open q.val r).measurableSet.prod measurableSet_Ioc
  · rintro U hU ⟨z,t⟩ hz
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hz)
    obtain ⟨q,hq⟩ := fiber_subset_of_mem_nhds hV
    obtain ⟨l,u,⟨hl,hu⟩,hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hW
    obtain ⟨b,htb,hbu⟩ := exists_between hu
    refine ⟨fiber q.val (ResidueSpec.residue q.val z) ×ˢ Ioc l b, ⟨q,_,l,b,rfl⟩, ?_, ?_⟩
    · rw [nhds_prod_eq]
      exact Filter.prod_mem_prod
        ((fiber_open _ _).mem_nhds rfl) (Ioc_mem_nhds hl htb)
    · exact (prod_mono hq (fun x hx => hlu ⟨hx.1, hx.2.trans_lt hbu⟩)).trans hVW
  · rintro _ ⟨q, r, a, b, rfl⟩
    by_cases hab : a ≤ b
    · apply ENNReal.tendsto_coe.mp
      simp only [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      have he : fiber q.val r ×ˢ Ioc a b =
          (fiber q.val r ×ˢ Iic b) \ (fiber q.val r ×ˢ Iic a) := by
        ext ⟨x,u⟩
        simp only [mem_prod, mem_Ioc, Set.mem_sdiff, mem_Iic]
        simp only [lt_iff_not_ge]
        tauto
      have hm (ν : ProbabilityMeasure (ProfiniteInt × ℝ)) :
          (ν : Measure _) (fiber q.val r ×ˢ Ioc a b) =
            (ν : Measure _) (fiber q.val r ×ˢ Iic b) - (ν : Measure _) (fiber q.val r ×ˢ Iic a) := by
        rw [he, measure_sdiff (prod_mono Subset.rfl (Iic_subset_Iic.mpr hab))
          ((fiber_open _ _).measurableSet.prod measurableSet_Iic).nullMeasurableSet (by simp)]
      simp only [hm]
      exact (ENNReal.tendsto_sub (Or.inl (by simp))).comp
        ((cdf_tendsto N hN q.val r b).prodMk_nhds (cdf_tendsto N hN q.val r a))
    · rw [Ioc_eq_empty (fun h => hab h.le), prod_empty]
      simp


private theorem prefix_initial_mass (N : Positive) (B : ℕ) :
    (uniformPrefix N : Measure ℕ) (Iic B) =
      ((min B N.val : ℕ) : ℝ≥0∞) / N.val := by
  have hset : Iic B ∩ Icc 1 N.val = (Finset.Icc 1 (min B N.val) : Finset ℕ) := by
    ext n
    simp [and_left_comm]
  change uniformOn (Icc 1 N.val) (Iic B) = _
  rw [uniformOn, ProbabilityTheory.cond_apply (measurableSet_Icc : MeasurableSet (Icc 1 N.val)),
    inter_comm (Icc 1 N.val), hset, Measure.count_apply_finset, ← Finset.coe_Icc, Measure.count_apply_finset]
  simp [Nat.card_Icc, ENNReal.div_eq_inv_mul]

private theorem prefix_initial_tendsto (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (B : ℕ) :
    Tendsto (fun j => (uniformPrefix (N j) : Measure ℕ) (Iic B)) atTop (𝓝 0) := by
  have h : Tendsto (fun j => (B : ℝ) / ((N j).val : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp hN : Tendsto (fun j => ((N j).val : ℝ)) atTop atTop))
        |>.const_mul (B : ℝ)
  have h' : Tendsto (fun j => (B : ℝ≥0∞) / (N j).val) atTop (𝓝 0) := by
    convert ENNReal.tendsto_ofReal h using 1
    · ext j
      have hn : 0 < ((N j).val : ℝ) := by exact_mod_cast (N j).property
      rw [ENNReal.ofReal_div_of_pos hn, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    · rw [ENNReal.ofReal_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun _ => bot_le) ?_
  intro j
  change (uniformPrefix (N j) : Measure ℕ) (Iic B) ≤ (B : ℝ≥0∞) / (N j).val
  rw [prefix_initial_mass]
  gcongr
  exact min_le_left _ _

private theorem probability_map_comp {D E F : Type} [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace F]
    (η : ProbabilityMeasure D) {f : D → E} {g : E → F}
    (hf : Measurable f) (hg : Measurable g) :
    (η.map f).map g = η.map (g ∘ f) := by
  apply Subtype.ext
  change (((η.map f).map g) : Measure F) = (η.map (g ∘ f) : Measure F)
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

private theorem residue_marginal {A : Type} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → Positive) (a : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × ProfiniteInt))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (ha : Tendsto (fun j => (uniformPrefix (N j)).map
      (fun n : ℕ => (a j n, (n : ProfiniteInt)))) atTop (𝓝 μ)) :
    (μ : Measure (A × ProfiniteInt)).map Prod.snd = ResidueSpec.residueHaar := by
  let ν : ProbabilityMeasure ProfiniteInt := ⟨ResidueSpec.residueHaar, inferInstance⟩
  have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ ha continuous_snd
  have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (residuePosition N hN) continuous_fst
  have he : residuePositionLaw.map Prod.fst = ν := by
    apply Subtype.ext
    change (residuePositionLaw.map Prod.fst : Measure ProfiniteInt) = ResidueSpec.residueHaar
    rw [ProbabilityMeasure.toMeasure_map]
    change (ResidueSpec.residueHaar.prod positionMeasure).map Prod.fst = ResidueSpec.residueHaar
    letI : IsProbabilityMeasure positionMeasure := ⟨by simp [positionMeasure]⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [he] at h2
  simp_rw [probability_map_comp _ (measurable_of_countable _) measurable_snd, Function.comp_def] at h1
  simp_rw [residuePositionEmpirical, probability_map_comp _ (measurable_of_countable _) measurable_fst,
    Function.comp_def] at h2
  have h3 := tendsto_nhds_unique h1 h2
  exact (ProbabilityMeasure.toMeasure_map _).symm.trans
    (congrArg Subtype.val h3)

private theorem valuation_continuousAt (p : Nat.Primes) (z : ProfiniteInt)
    (hz : ResidueSpec.extendedValuation p z ≠ ⊤) :
    ContinuousAt (ResidueSpec.valuation p) z := by
  have hz0 : z p ≠ 0 := fun he => hz (extendedValuationAtZero p z he)
  let b := ResidueSpec.valuation p z + 1
  have hb : ¬ (b : WithTop ℤ) ≤ ResidueSpec.extendedValuation p z := by
    rw [extendedValuationOfNonzero p z hz0]
    exact not_le_of_gt (by exact_mod_cast Nat.lt_succ_self (ResidueSpec.valuation p z))
  apply (continuousAt_const : ContinuousAt (fun _ : ProfiniteInt => ResidueSpec.valuation p z) z).congr
  filter_upwards [(fiber_open (p.val ^ b) (ResidueSpec.residue (p.val ^ b) z)).mem_nhds
    (show z ∈ fiber _ _ from rfl)] with x hx
  exact (valuation_stable hb hx).symm

private theorem character_continuousAt (χ : ModelCharacter) (z : ProfiniteInt)
    (hz : ∀ p : χ.level.val.primeFactors,
      ResidueSpec.extendedValuation (primeIndex p) z ≠ ⊤) :
    ContinuousAt (ResidueSpec.localCharacter χ) z := by
  let b := (Finset.univ.sup (fun p : χ.level.val.primeFactors =>
    ResidueSpec.valuation (primeIndex p) z)) + 1
  have hb (p : χ.level.val.primeFactors) :
      ¬ (b : WithTop ℤ) ≤ ResidueSpec.extendedValuation (primeIndex p) z := by
    have hz0 : z (primeIndex p) ≠ 0 := fun he =>
      hz p (extendedValuationAtZero (primeIndex p) z he)
    rw [extendedValuationOfNonzero (primeIndex p) z hz0]
    have hle : ResidueSpec.valuation (primeIndex p) z < b :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun p => ResidueSpec.valuation (primeIndex p) z) (Finset.mem_univ p))
    exact not_le_of_gt (by exact_mod_cast hle)
  obtain ⟨q, F, hF⟩ := characterReading χ b
  have hc : Continuous (F ∘ ResidueSpec.residue q.val) :=
    continuous_of_discreteTopology.comp (continuous_residue q.val)
  refine hc.continuousAt.congr ?_
  have hgood (p : χ.level.val.primeFactors) :
      ∀ᶠ x in 𝓝 z, ¬ (b : WithTop ℤ) ≤ ResidueSpec.extendedValuation (primeIndex p) x := by
    let m := (primeIndex p).val ^ b
    have ho : IsOpen (fiber m 0)ᶜ :=
      (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber m 0).1.isOpen_compl
    have hmem : z ∈ (fiber m 0)ᶜ :=
      fun he => hb p ((leExtendedValuationIffResidueZero _ _ _).mpr he)
    filter_upwards [ho.mem_nhds hmem] with x hx hle
    exact hx ((leExtendedValuationIffResidueZero _ _ _).mp hle)
  filter_upwards [Filter.eventually_all.mpr hgood] with x hx
  exact hF x hx

private theorem weak_map_with_boundary {P Q : Type} [TopologicalSpace P] [PolishSpace P]
    [MeasurableSpace P] [BorelSpace P] [TopologicalSpace Q] [PolishSpace Q]
    [MeasurableSpace Q] [BorelSpace Q]
    (ν : ℕ → ProbabilityMeasure ℕ) (μ : ProbabilityMeasure P)
    (X : ℕ → ℕ → P) (Y : ℕ → ℕ → Q) (F : P → Q)
    (hF : Measurable F) {G : Set P}
    (hcont : ∀ x ∈ G, ContinuousAt F x) (hfull : ∀ᵐ x ∂(μ : Measure P), x ∈ G)
    (hX : Tendsto (fun j => (ν j).map (X j)) atTop (𝓝 μ))
    (B : ℕ) (hB : Tendsto (fun j => (ν j : Measure ℕ) (Iic B)) atTop (𝓝 0))
    (hY : ∀ j n, B < n → Y j n = F (X j n)) :
    Tendsto (fun j => (ν j).map (Y j)) atTop (𝓝 (μ.map F)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  let V := interior (F ⁻¹' U)
  have hV : V =ᵐ[(μ : Measure P)] (F ⁻¹' U) := by
    filter_upwards [hfull] with x hx
    exact propext ⟨fun hx => interior_subset hx, fun hxU =>
      mem_interior_iff_mem_nhds.mpr ((hcont x hx) (hU.mem_nhds hxU))⟩
  rw [ProbabilityMeasure.toMeasure_map _, Measure.map_apply hF hU.measurableSet,
    ← hV.measure_eq]
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hX isOpen_interior).trans ?_
  have hh (j : ℕ) : ((ν j).map (X j) : Measure P) V ≤
      ((ν j).map (Y j) : Measure Q) U + (ν j : Measure ℕ) (Iic B) := by
    have hx : Measurable (X j) := measurable_of_countable _
    have hy : Measurable (Y j) := measurable_of_countable _
    rw [ProbabilityMeasure.toMeasure_map _, Measure.map_apply hx isOpen_interior.measurableSet,
      ProbabilityMeasure.toMeasure_map _, Measure.map_apply hy hU.measurableSet]
    refine (measure_mono (t := (Y j ⁻¹' U) ∪ Iic B) ?_).trans (measure_union_le _ _)
    intro n hn
    by_cases h : n ≤ B
    · exact Or.inr h
    · have hn' : X j n ∈ V := hn
      have hu : X j n ∈ F ⁻¹' U := interior_subset hn'
      exact Or.inl (by simpa only [mem_preimage, hY j n (lt_of_not_ge h)] using hu)
  rw [← ENNReal.liminf_add_of_right_tendsto_zero hB
    (fun j => ((ν j).map (Y j) : Measure Q) U)]
  exact liminf_le_liminf (Eventually.of_forall hh)

theorem adjoinObservations : adjoinObservationsStatement := by
  intro A _ _ _ _ N a μ r s p h χ k hN ha
  let F (x : A × ProfiniteInt) :=
    (x, ((fun i : Fin r => ResidueSpec.valuation (p i) (ResidueSpec.translate (h i) x.2)),
      (fun i : Fin s => ResidueSpec.localCharacter (χ i) (ResidueSpec.translate (k i) x.2))))
  let G : Set (A × ProfiniteInt) :=
    {x | ∀ (p : Nat.Primes) (h : ℤ), (ResidueSpec.translate h x.2) p ≠ 0}
  have htrans (h : ℤ) : Continuous (ResidueSpec.translate h) := continuous_id.add continuous_const
  have hfull : ∀ᵐ x ∂(μ : Measure (A × ProfiniteInt)), x ∈ G := by
    have g : MeasurableSet {z : ProfiniteInt | ∀ (p : Nat.Primes) (h : ℤ),
        (ResidueSpec.translate h z) p ≠ 0} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun h =>
        ((isClosed_singleton.preimage ((continuous_apply p).comp (htrans h))).isOpen_compl).measurableSet
    apply (ae_map_iff measurable_snd.aemeasurable g).mp
    rw [residue_marginal N a μ hN ha]
    filter_upwards [ResidueBasics.valuationsFinite] with z hz
    exact fun p h he => hz p h (extendedValuationAtZero p _ he)
  have hcont (x : A × ProfiniteInt) (hx : x ∈ G) : ContinuousAt F x := by
    apply continuousAt_id.prodMk
    apply ContinuousAt.prodMk
    · apply continuousAt_pi.mpr
      intro i
      have he := extendedValuationOfNonzero (p i) _ (hx (p i) (h i))
      exact ((valuation_continuousAt _ _ (he.trans_ne WithTop.coe_ne_top)).comp
        (htrans (h i)).continuousAt).comp continuous_snd.continuousAt
    · apply continuousAt_pi.mpr
      intro i
      refine ((character_continuousAt (χ i) _ (fun p => ?_)).comp
        (htrans (k i)).continuousAt).comp continuous_snd.continuousAt
      exact (extendedValuationOfNonzero _ _ (hx (primeIndex p) (k i))).trans_ne WithTop.coe_ne_top
  have hF : Measurable F := by
    apply measurable_id.prodMk
    apply Measurable.prodMk
    · exact Measurable.of_eval fun i => (measurableValuation (p i)).comp
        (((htrans (h i)).comp continuous_snd).measurable)
    · exact Measurable.of_eval fun i => (measurableLocalCharacter (χ i)).comp
        (((htrans (k i)).comp continuous_snd).measurable)
  let B := max (Finset.univ.sup fun i => (-h i).toNat) (Finset.univ.sup fun i => (-k i).toNat)
  refine weak_map_with_boundary _ μ _ _ F hF hcont hfull ha B
    (prefix_initial_tendsto N hN B) ?_
  intro j n hn
  have ht (u : ℤ) (hu : (-u).toNat ≤ B) : 0 < (n : ℤ) + u := by omega
  have hc (u : ℤ) (hu : 0 < (n : ℤ) + u) :
      ResidueSpec.translate u (n : ProfiniteInt) = (((n : ℤ) + u).toNat : ProfiniteInt) := by
    have he : ((((n : ℤ) + u).toNat : ℕ) : ℤ) = (n : ℤ) + u := Int.toNat_of_nonneg hu.le
    calc
      _ = (((n : ℤ) + u : ℤ) : ProfiniteInt) := by
        simp [ResidueSpec.translate, ResidueSpec.diagonal, Int.cast_add]
      _ = _ := by
        simpa only [Int.cast_natCast] using (congrArg (fun t : ℤ => (t : ProfiniteInt)) he.symm)
  congr 1
  apply Prod.ext
  · funext i
    have hi := ht (h i) ((Finset.le_sup (f := fun i => (-h i).toNat)
      (Finset.mem_univ i)).trans (le_max_left _ _))
    change ShiftSpec.extend (fun m : Positive => m.val.factorization (p i).val) ((n : ℤ) + h i) =
      ResidueSpec.valuation (p i) (ResidueSpec.translate (h i) (n : ProfiniteInt))
    rw [hc _ hi, ShiftSpec.extend, dite_eq_left hi]
    exact (valuationNatCast (p i) ((n : ℤ) + h i).toNat).symm
  · funext i
    have hi := ht (k i) ((Finset.le_sup (f := fun i => (-k i).toNat)
      (Finset.mem_univ i)).trans (le_max_right _ _))
    change ShiftSpec.extend (fun m : Positive => ResidueSpec.characterStar (χ i) m.val) ((n : ℤ) + k i) =
      ResidueSpec.localCharacter (χ i) (ResidueSpec.translate (k i) (n : ProfiniteInt))
    rw [hc _ hi, ShiftSpec.extend, dite_eq_left hi]
    exact (characterNatCast (χ i) (n := ((n : ℤ) + k i).toNat) (by omega)).symm

theorem residuePositionObservations : residuePositionObservationsStatement := by
  intro N r s p h χ k hN
  have hswap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (residuePosition N hN) continuous_swap
  simp_rw [residuePositionEmpirical, probability_map_comp _
    (measurable_of_countable _) measurable_swap, Function.comp_def] at hswap
  have hjoint := adjoinObservations N (fun j n => (n : ℝ) / (N j : ℕ))
    (residuePositionLaw.map Prod.swap) p h χ k hN hswap
  let g :
      ((ℝ × ProfiniteInt) × ((Fin r → ℕ) × (Fin s → Circle))) →
        ((ProfiniteInt × ℝ) × ((Fin r → ℕ) × (Fin s → Circle))) :=
    fun x => (x.1.swap, x.2)
  have hg : Continuous g := (continuous_swap.comp continuous_fst).prodMk continuous_snd
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hjoint hg
  simp_rw [probability_map_comp _ (measurable_of_countable _) hg.measurable,
    Function.comp_def] at ht
  convert ht using 1
  · rfl
  · congr 1
    have hmeas : Measurable (fun x : ℝ × ProfiniteInt =>
        (x, ((fun i : Fin r => ResidueSpec.valuation (p i) (ResidueSpec.translate (h i) x.2)),
             (fun i : Fin s => ResidueSpec.localCharacter (χ i)
               (ResidueSpec.translate (k i) x.2))))) := by
      have ht (u : ℤ) : Continuous (ResidueSpec.translate u) := continuous_id.add continuous_const
      exact measurable_id.prodMk ((Measurable.of_eval fun i => (measurableValuation (p i)).comp
        (((ht (h i)).comp continuous_snd).measurable)).prodMk
          (Measurable.of_eval fun i => (measurableLocalCharacter (χ i)).comp
            (((ht (k i)).comp continuous_snd).measurable)))
    rw [probability_map_comp _ hmeas hg.measurable,
      probability_map_comp _ measurable_swap (hg.measurable.comp hmeas)]
    rfl

end
end ComplexShiftLimits.ResidueSampling
