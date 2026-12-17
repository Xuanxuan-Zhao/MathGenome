import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueLimits
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterPhase
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace ArithmeticShiftLaws.ResidueLimits

open ResidueLimitsSpec ResidueSpecs
open OrdinaryV89.ProfiniteInt (primeIndex residue_compatible continuous_residue
  isClopen_residue_fiber)
open ComplexShiftLimits (leExtendedValuationIffResidueZero extendedValuationAtZero
  extendedValuationOfNonzero measurableValuation)

noncomputable section

theorem digitSampling : digitSamplingStatement :=
  ComplexShiftLimits.ResidueHaar.digitSampling

theorem digitLaws : digitLawsStatement :=
  ComplexShiftLimits.ResidueHaar.digitLaws

theorem primeCoordinateLaws : primeCoordinateLawsStatement :=
  ComplexShiftLimits.ResidueHaar.coordinateLaws

theorem coprimeCRT : coprimeCRTStatement :=
  ComplexShiftLimits.ResidueCRT.coprimeCRT

theorem coprimeResidueLaws : coprimeResidueLawsStatement :=
  ComplexShiftLimits.ResidueHaar.coprimeResidues

theorem uniformResidues : uniformResiduesStatement :=
  ComplexShiftLimits.ResidueHaar.haarCharacterization

theorem valuationTails : valuationTailsStatement := fun p h k =>
  ⟨ComplexShiftLimits.ResidueBasics.extendedValuationTail p h k,
    ComplexShiftLimits.ResidueBasics.valuationTail p h k⟩

theorem finiteValuations : finiteValuationsStatement :=
  ComplexShiftLimits.ResidueBasics.valuationsFinite

theorem translationInvariant : translationInvariantStatement := by
  intro t
  simpa only [add_comm] using ComplexShiftLimits.ResidueHaar.translationInvariant t

theorem translationErgodic : translationErgodicStatement :=
  ComplexShiftLimits.ResidueHaar.translationOneErgodic

theorem residuePosition : residuePositionStatement :=
  ComplexShiftLimits.ResidueSampling.residuePosition

abbrev residueCharacter := @ResidueLimitsSpec.residueCharacter

open private valuation_stable valuation_continuousAt prefix_initial_tendsto
  residue_marginal weak_map_with_boundary from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem modulusPart_ne_zero (q : ℕ) (z : profiniteIntValue) :
    modulusPart q z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero

private theorem modulusPart_factorization (q n p : ℕ) :
    (modulusPart q (n : profiniteIntValue)).factorization p =
      if p ∈ q.primeFactors then n.factorization p else 0 := by
  classical
  have h : modulusPart q (n : profiniteIntValue) =
      ∏ r ∈ q.primeFactors, r ^ n.factorization r := by
    unfold modulusPart
    rw [Finset.prod_subtype _ (fun _ => Iff.rfl)
      (fun r : ℕ => r ^ n.factorization r)]
    exact Finset.prod_congr rfl fun r _ => by
      congr 1
      exact ComplexShiftLimits.ResidueSampling.valuationNatCast (primeIndex r) n
  rw [h, Nat.factorization_prod_apply
    (fun r hr => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero)]
  calc
    _ = ∑ r ∈ q.primeFactors, if r = p then n.factorization p else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hr).factorization]
      by_cases he : r = p
      · simp [he]
      · simp [he, Ne.symm he]
    _ = _ := by simp

private theorem strip_nat_properties (q : ℕ) [NeZero q] {n : ℕ} (hn : 0 < n) :
    let d := modulusPart q (n : profiniteIntValue)
    d ∣ n ∧ 0 < n / d ∧ (n / d).Coprime q := by
  dsimp only
  let d := modulusPart q (n : profiniteIntValue)
  have hd0 := modulusPart_ne_zero q (n : profiniteIntValue)
  have hd : d ∣ n := by
    rw [← Nat.factorization_le_iff_dvd hd0 hn.ne']
    intro p
    rw [modulusPart_factorization]
    split <;> simp
  have hpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)
  refine ⟨hd, hpos, ?_⟩
  by_contra h
  obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpq, NeZero.ne q⟩
  have hf : (n / d).factorization p = 0 := by
    rw [Nat.factorization_div hd, Finsupp.coe_tsub, Pi.sub_apply,
      modulusPart_factorization, ite_eq_left hmem, Nat.sub_self]
  have hp' := (hp.pow_dvd_iff_le_factorization hpos.ne' (k := 1)).mp (by simpa using hpn)
  omega

private theorem strippedResidue_nat (q : ℕ) [NeZero q] (n : ℕ) :
    strippedResidue q (n : profiniteIntValue) =
      ((n / modulusPart q (n : profiniteIntValue) : ℕ) : ZMod q) := by
  unfold strippedResidue
  simp only [map_natCast, ZMod.val_natCast, Nat.mod_mul_right_div_self,
    ZMod.natCast_mod]

private theorem characterStar_coprime {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : 0 < n) (hcop : n.Coprime q) :
    (characterStar χ n : ℂ) = χ (n : ZMod q) := by
  revert hn hcop
  refine Nat.recOnMul (motive := fun k => 0 < k → k.Coprime q →
    (characterStar χ k : ℂ) = χ (k : ZMod q)) (by simp) (by simp) ?_ ?_ n
  · intro p hp _ hcop
    rw [characterStar_apply_prime χ p hp, ite_eq_right (hp.coprime_iff_not_dvd.mp hcop)]
  · intro m k hm hk hpos hcop
    have hmpos := Nat.pos_of_mul_pos_right hpos
    have hkpos := Nat.pos_of_mul_pos_left hpos
    obtain ⟨hmc, hkc⟩ := Nat.coprime_mul_iff_left.mp hcop
    rw [(characterStar χ).map_mul hmpos hkpos, Circle.coe_mul, Nat.cast_mul, map_mul,
      hm hmpos hmc, hk hkpos hkc]

private theorem characterStar_modulusPart {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (z : profiniteIntValue) : characterStar χ (modulusPart q z) = 1 := by
  classical
  let f := characterStar χ
  have hp (p : q.primeFactors) : f p.val = 1 := by
    apply Subtype.ext
    change (characterStar χ p.val : ℂ) = (1 : ℂ)
    rw [characterStar_apply_prime χ _ (Nat.prime_of_mem_primeFactors p.property),
      ite_eq_left (Nat.dvd_of_mem_primeFactors p.property)]
  have hpow (p : q.primeFactors) (k : ℕ) : f (p.val ^ k) = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hpos := (Nat.prime_of_mem_primeFactors p.property).pos
        rw [pow_succ, f.map_mul (pow_pos hpos _) hpos, ih, hp, one_mul]
  unfold modulusPart
  generalize (Finset.univ : Finset q.primeFactors) = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
      rw [Finset.prod_insert hpS, f.map_mul, hpow, ih, one_mul]
      · exact pow_pos (Nat.prime_of_mem_primeFactors p.property).pos _
      · exact Finset.prod_pos fun i _ => pow_pos (Nat.prime_of_mem_primeFactors i.property).pos _

theorem characterOnPositive : characterOnPositiveStatement := by
  intro q _ χ n hn
  let d := modulusPart q (n : profiniteIntValue)
  obtain ⟨hd, hpos, hcop⟩ := strip_nat_properties q hn
  have hu : IsUnit (strippedResidue q (n : profiniteIntValue)) := by
    rw [strippedResidue_nat]
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  apply Subtype.ext
  unfold ResidueLimitsSpec.residueCharacter
  dsimp only
  erw [dite_eq_left hu]
  change χ (strippedResidue q (n : profiniteIntValue)) = _
  rw [strippedResidue_nat]
  have he : characterStar χ n = characterStar χ (n / d) := calc
    _ = characterStar χ (d * (n / d)) := by rw [Nat.mul_div_cancel' hd]
    _ = _ := by
      rw [(characterStar χ).map_mul (Nat.pos_of_ne_zero (modulusPart_ne_zero q _)) hpos,
        characterStar_modulusPart, one_mul]
  rw [he, characterStar_coprime χ _ hpos hcop]


private def stripFromResidue (q : ℕ) [NeZero q] (d : ℕ+) (z : profiniteIntValue) :
    ZMod q :=
  letI : NeZero (d.val * q) := ⟨mul_ne_zero d.ne_zero (NeZero.ne q)⟩
  (((residueValue (d.val * q) z).val / d.val : ℕ) : ZMod q)

private def positiveModulusPart (q : ℕ) (z : profiniteIntValue) : ℕ+ :=
  ⟨modulusPart q z, Nat.pos_of_ne_zero (modulusPart_ne_zero q z)⟩

private theorem strippedResidue_congr (q : ℕ) [NeZero q] {z z' : profiniteIntValue}
    (he : modulusPart q z' = modulusPart q z)
    (hr : letI : NeZero (modulusPart q z * q) :=
      ⟨mul_ne_zero (modulusPart_ne_zero q z) (NeZero.ne q)⟩
      residueValue (modulusPart q z * q) z' = residueValue (modulusPart q z * q) z) :
    strippedResidue q z' = strippedResidue q z := by
  change stripFromResidue q (positiveModulusPart q z') z' =
    stripFromResidue q (positiveModulusPart q z) z
  have hd : positiveModulusPart q z' = positiveModulusPart q z := Subtype.ext he
  rw [hd]
  exact congrArg (fun a : ZMod (modulusPart q z * q) =>
    ((a.val / modulusPart q z : ℕ) : ZMod q)) hr

private theorem valuation_lt_bound (p : Nat.Primes) (z : profiniteIntValue) (b : ℕ)
    (hb : ¬ (b : WithTop ℤ) ≤ extendedValuationValue p z) :
    valuationValue p z < b := by
  have hz : z p ≠ 0 := fun h => hb (by
    change (b : WithTop ℤ) ≤ ComplexShiftLimits.ResidueSpec.extendedValuation p z
    rw [extendedValuationAtZero p z h]
    exact le_top)
  change ¬ (b : WithTop ℤ) ≤ ComplexShiftLimits.ResidueSpec.extendedValuation p z at hb
  rw [extendedValuationOfNonzero p z hz] at hb
  exact_mod_cast lt_of_not_ge hb

private theorem modulusPart_dvd_pow (q : ℕ) (z : profiniteIntValue) (b : ℕ)
    (hb : ∀ p : q.primeFactors,
      ¬ (b : WithTop ℤ) ≤ extendedValuationValue (primeIndex p) z) :
    modulusPart q z ∣ q ^ b := by
  classical
  unfold modulusPart
  apply Finset.prod_dvd_of_isRelPrime
  · intro p _ r _ hpr
    exact Nat.coprime_iff_isRelPrime.mp
      (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
        (Nat.prime_of_mem_primeFactors r.property)).mpr
        (fun h => hpr (Subtype.ext h))).pow _ _)
  · intro p _
    exact (pow_dvd_pow p.val (valuation_lt_bound _ _ _ (hb p)).le).trans
      (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors p.property) b)

private def evaluateCharacter {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a : ZMod q) : Circle :=
    if hu : IsUnit a then
      ⟨χ a, mem_sphere_zero_iff_norm.mpr (by
        rw [← hu.unit_spec]
        exact χ.unit_norm_eq_one hu.unit)⟩
    else 1

theorem characterReading : characterReadingStatement := by
  intro q _ χ b
  let m := q ^ b * q
  let : NeZero m := ⟨mul_ne_zero (pow_ne_zero _ (NeZero.ne q)) (NeZero.ne q)⟩
  refine ⟨⟨m, Nat.pos_of_ne_zero (NeZero.ne m)⟩,
    fun a => residueCharacter χ (a.val : profiniteIntValue), fun z hb => ?_⟩
  let z' : profiniteIntValue := (residueValue m z).val
  have hm : residueValue m z' = residueValue m z := by
    change residueValue m ((residueValue m z).val : profiniteIntValue) = _
    rw [map_natCast, ZMod.natCast_zmod_val]
  have he : modulusPart q z' = modulusPart q z := by
    unfold modulusPart
    apply Finset.prod_congr rfl
    intro p _
    congr 1
    apply valuation_stable (hb p)
    have hp : (primeIndex p).val ^ b ∣ m :=
      (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors p.property) b).trans (dvd_mul_right _ _)
    rw [← residue_compatible _ _ hp z', ← residue_compatible _ _ hp z, hm]
  have hr := strippedResidue_congr q he (by
    let : NeZero (modulusPart q z * q) :=
      ⟨mul_ne_zero (modulusPart_ne_zero q z) (NeZero.ne q)⟩
    have hd : modulusPart q z * q ∣ m :=
      Nat.mul_dvd_mul_right (modulusPart_dvd_pow q z b hb) q
    rw [← residue_compatible _ _ hd z', ← residue_compatible _ _ hd z, hm])
  exact congrArg (evaluateCharacter χ) hr

theorem strippedResidueUnit : strippedResidueUnitStatement := by
  intro q _ z hz
  let d := modulusPart q z
  let m := d * q
  let : NeZero m := ⟨mul_ne_zero (modulusPart_ne_zero q z) (NeZero.ne q)⟩
  let n := (residueValue m z).val + m
  have hn : 0 < n := Nat.add_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne m))
  let z' : profiniteIntValue := n
  have hm : residueValue m z' = residueValue m z := by
    change residueValue m (n : profiniteIntValue) = _
    rw [map_natCast]
    simp [n]
  have he : modulusPart q z' = d := by
    unfold d modulusPart
    apply Finset.prod_congr rfl
    intro p _
    congr 1
    let P := primeIndex p
    let e := valuationValue P z
    have h0 : z P ≠ 0 := fun h => hz p (extendedValuationAtZero P z h)
    have hb : ¬ (↑(e + 1) : WithTop ℤ) ≤ extendedValuationValue P z := by
      change ¬ (↑(e + 1) : WithTop ℤ) ≤ ComplexShiftLimits.ResidueSpec.extendedValuation P z
      rw [extendedValuationOfNonzero P z h0]
      exact not_le_of_gt (by exact_mod_cast Nat.lt_succ_self e)
    apply valuation_stable hb
    have hd : P.val ^ e ∣ d := Finset.dvd_prod_of_mem
      (fun i : q.primeFactors => i.val ^ valuationValue (primeIndex i) z) (Finset.mem_univ p)
    have hp : P.val ^ (e + 1) ∣ m := by
      rw [pow_succ]
      exact Nat.mul_dvd_mul hd (Nat.dvd_of_mem_primeFactors p.property)
    rw [← residue_compatible _ _ hp z', ← residue_compatible _ _ hp z, hm]
  rw [← strippedResidue_congr q he hm]
  change IsUnit (strippedResidue q (n : profiniteIntValue))
  rw [strippedResidue_nat]
  exact (ZMod.isUnit_iff_coprime _ _).2 (strip_nat_properties q hn).2.2


/-- The finite quotient in the character reading agrees with exact profinite division. -/
theorem strippedResidue_division (q : ℕ) [NeZero q] (z : profiniteIntValue) :
    let d := modulusPart q z
    ∃ y : profiniteIntValue, (d : profiniteIntValue) * y = z ∧
      residueValue q y = strippedResidue q z := by
  classical
  let d := modulusPart q z
  let : NeZero d := ⟨modulusPart_ne_zero q z⟩
  let a := (residueValue d z).val
  have hdiv : d ∣ a := by
    unfold d modulusPart
    apply Finset.prod_dvd_of_isRelPrime
    · intro p _ r _ hpr
      exact Nat.coprime_iff_isRelPrime.mp
        (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
          (Nat.prime_of_mem_primeFactors r.property)).mpr
          (fun h => hpr (Subtype.ext h))).pow _ _)
    · intro p _
      let P := primeIndex p
      let e := valuationValue P z
      have hd : P.val ^ e ∣ d := Finset.dvd_prod_of_mem
        (fun i : q.primeFactors => i.val ^ valuationValue (primeIndex i) z) (Finset.mem_univ p)
      have hpz : ComplexShiftLimits.ResidueSpec.residue (P.val ^ e) z = 0 := by
        apply (leExtendedValuationIffResidueZero P z e).mp
        by_cases hp : z P = 0
        · rw [extendedValuationAtZero P z hp]
          exact le_top
        · rw [extendedValuationOfNonzero P z hp]
          exact le_rfl
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      calc
        (a : ZMod (P.val ^ e)) = ZMod.castHom hd (ZMod (P.val ^ e)) (a : ZMod d) :=
          (map_natCast (ZMod.castHom hd (ZMod (P.val ^ e))) a).symm
        _ = 0 := by
          change ZMod.castHom hd (ZMod (P.val ^ e))
            (((residueValue d z).val : ℕ) : ZMod d) = 0
          rw [ZMod.natCast_zmod_val, residue_compatible _ _ hd, hpz]
  have hz : residueValue d z = 0 :=
    (ZMod.natCast_zmod_val (residueValue d z)).symm.trans
      ((ZMod.natCast_eq_zero_iff _ _).mpr hdiv)
  obtain ⟨y, hy⟩ : z ∈ range (fun y : profiniteIntValue => (d : profiniteIntValue) * y) := by
    rw [← ComplexShiftLimits.ResidueCRT.residueKernel d]
    exact hz
  refine ⟨y, hy, ?_⟩
  let : NeZero (d * q) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne q)⟩
  let r := residueValue q y
  have hr := (OrdinaryV89.ApDivision.residue_multiply_eq_iff d q y r).mpr rfl
  change residueValue (d * q) ((d : profiniteIntValue) * y) =
    ((d * r.val : ℕ) : ZMod (d * q)) at hr
  change (d : profiniteIntValue) * y = z at hy
  rw [hy] at hr
  have hlt : d * r.val < d * q :=
    Nat.mul_lt_mul_of_pos_left (ZMod.val_lt r) (Nat.pos_of_ne_zero (NeZero.ne d))
  change r = (((residueValue (d * q) z).val / d : ℕ) : ZMod q)
  rw [hr, ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne d)),
    ZMod.natCast_zmod_val]

private theorem measurable_strippedResidue (q : ℕ) [NeZero q] :
    Measurable (strippedResidue q) := by
  have hm : Measurable (modulusPart q) := by
    let f (v : q.primeFactors → ℕ) : ℕ := ∏ p : q.primeFactors, p.val ^ v p
    exact (measurable_of_countable f).comp
      (Measurable.of_eval fun p => measurableValuation (primeIndex p))
  intro S hS
  have he : (strippedResidue q) ⁻¹' S =
      ⋃ d : ℕ+, (modulusPart q ⁻¹' {d.val}) ∩ (stripFromResidue q d ⁻¹' S) := by
    ext z
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    constructor
    · exact fun hz => ⟨positiveModulusPart q z, rfl, hz⟩
    · rintro ⟨d, hd, hz⟩
      have h : positiveModulusPart q z = d := Subtype.ext hd
      change stripFromResidue q (positiveModulusPart q z) z ∈ S
      rwa [h]
  rw [he]
  apply MeasurableSet.iUnion
  intro d
  let : NeZero (d.val * q) := ⟨mul_ne_zero d.ne_zero (NeZero.ne q)⟩
  exact (hm (measurableSet_singleton d.val)).inter
    (((measurable_of_finite fun a : ZMod (d.val * q) =>
      ((a.val / d.val : ℕ) : ZMod q)).comp (continuous_residue _).measurable) hS)

private theorem measurable_residueCharacter {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) : Measurable (residueCharacter χ) :=
  (measurable_of_finite (evaluateCharacter χ)).comp (measurable_strippedResidue q)

private theorem residueCharacter_continuousAt {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (z : profiniteIntValue)
    (hz : ∀ p : q.primeFactors, extendedValuationValue (primeIndex p) z ≠ ⊤) :
    ContinuousAt (residueCharacter χ) z := by
  classical
  let b := (Finset.univ.sup (fun p : q.primeFactors => valuationValue (primeIndex p) z)) + 1
  have hb (p : q.primeFactors) :
      ¬ (b : WithTop ℤ) ≤ ComplexShiftLimits.ResidueSpec.extendedValuation (primeIndex p) z := by
    have hz0 : z (primeIndex p) ≠ 0 := fun he =>
      hz p (extendedValuationAtZero (primeIndex p) z he)
    rw [extendedValuationOfNonzero (primeIndex p) z hz0]
    have hle : valuationValue (primeIndex p) z < b :=
      Nat.lt_succ_of_le (Finset.le_sup (f := fun p => valuationValue (primeIndex p) z)
        (Finset.mem_univ p))
    exact not_le_of_gt (by exact_mod_cast hle)
  obtain ⟨m, F, hF⟩ := characterReading χ b
  have hc : Continuous (F ∘ residueValue m.val) :=
    continuous_of_discreteTopology.comp (continuous_residue m.val)
  refine hc.continuousAt.congr ?_
  have hgood (p : q.primeFactors) :
      ∀ᶠ x in 𝓝 z, ¬ (b : WithTop ℤ) ≤
        ComplexShiftLimits.ResidueSpec.extendedValuation (primeIndex p) x := by
    let M := (primeIndex p).val ^ b
    let S := {x : profiniteIntValue | residueValue M x = 0}
    have ho : IsOpen Sᶜ := (isClopen_residue_fiber M 0).1.isOpen_compl
    have hzS : z ∈ Sᶜ := fun he => hb p ((leExtendedValuationIffResidueZero _ _ _).mpr he)
    filter_upwards [ho.mem_nhds hzS] with x hx hle
    exact hx ((leExtendedValuationIffResidueZero _ _ _).mp hle)
  filter_upwards [Filter.eventually_all.mpr hgood] with x hx
  exact hF x hx

private theorem translate_continuous (h : ℤ) : Continuous (translateValue h) :=
  continuous_id.add continuous_const

private theorem translate_nat (h : ℤ) (n : ℕ) (hn : 0 < (n : ℤ) + h) :
    translateValue h (n : profiniteIntValue) = (((n : ℤ) + h).toNat : profiniteIntValue) := by
  have he := Int.toNat_of_nonneg hn.le
  change (n : OrdinaryV89.ProfiniteInt) + (h : OrdinaryV89.ProfiniteInt) = _
  rw [← Int.cast_natCast, ← Int.cast_add]
  exact (congrArg (fun t : ℤ => (t : OrdinaryV89.ProfiniteInt)) he.symm).trans
    (Int.cast_natCast _)

theorem adjoinObservations : adjoinObservationsStatement := by
  intro A _ _ _ _ N a μ r s p h q χ k vdefault cdefault hN ha
  let F (x : A × profiniteIntValue) :=
    (x, ((fun i : Fin r => valuationValue (p i) (translateValue (h i) x.2)),
      (fun i : Fin s => residueCharacter (χ i) (translateValue (k i) x.2))))
  let G : Set (A × profiniteIntValue) :=
    {x | ∀ (p : Nat.Primes) (h : ℤ), (translateValue h x.2) p ≠ 0}
  have hfull : ∀ᵐ x ∂(μ : Measure (A × profiniteIntValue)), x ∈ G := by
    have g : MeasurableSet {z : profiniteIntValue | ∀ (p : Nat.Primes) (h : ℤ),
        (translateValue h z) p ≠ 0} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun h =>
        ((isClosed_singleton.preimage ((continuous_apply p).comp
          (translate_continuous h))).isOpen_compl).measurableSet
    apply (ae_map_iff measurable_snd.aemeasurable g).mp
    rw [residue_marginal N a μ hN ha]
    filter_upwards [finiteValuations] with z hz
    exact fun p h he => hz p h (extendedValuationAtZero p _ he)
  have hcont (x : A × profiniteIntValue) (hx : x ∈ G) : ContinuousAt F x := by
    apply continuousAt_id.prodMk
    apply ContinuousAt.prodMk
    · apply continuousAt_pi.mpr
      intro i
      have he := extendedValuationOfNonzero (p i) _ (hx (p i) (h i))
      exact ((valuation_continuousAt _ _ (he.trans_ne WithTop.coe_ne_top)).comp
        (translate_continuous (h i)).continuousAt).comp continuous_snd.continuousAt
    · apply continuousAt_pi.mpr
      intro i
      refine ((residueCharacter_continuousAt (χ i) _ (fun p => ?_)).comp
        (translate_continuous (k i)).continuousAt).comp continuous_snd.continuousAt
      exact (extendedValuationOfNonzero _ _ (hx (primeIndex p) (k i))).trans_ne WithTop.coe_ne_top
  have hF : Measurable F := by
    apply measurable_id.prodMk
    apply Measurable.prodMk
    · exact Measurable.of_eval fun i => (measurableValuation (p i)).comp
        (((translate_continuous (h i)).comp continuous_snd).measurable)
    · exact Measurable.of_eval fun i => (measurable_residueCharacter (χ i)).comp
        (((translate_continuous (k i)).comp continuous_snd).measurable)
  let B := max (Finset.univ.sup fun i => (-h i).toNat) (Finset.univ.sup fun i => (-k i).toNat)
  refine weak_map_with_boundary _ μ _ _ F hF hcont hfull ha B
    (prefix_initial_tendsto N hN B) ?_
  intro j n hn
  have ht (u : ℤ) (hu : (-u).toNat ≤ B) : 0 < (n : ℤ) + u := by omega
  congr 1
  apply Prod.ext
  · funext i
    have hi := ht (h i) ((Finset.le_sup (f := fun i => (-h i).toNat)
      (Finset.mem_univ i)).trans (le_max_left _ _))
    change CoreSpec.signedExtension vdefault (fun m => m.factorization (p i).val)
      ((n : ℤ) + h i) = valuationValue (p i) (translateValue (h i) (n : profiniteIntValue))
    rw [translate_nat _ _ hi, CoreSpec.signedExtension, ite_eq_left hi]
    exact (ComplexShiftLimits.ResidueSampling.valuationNatCast _ _).symm
  · funext i
    have hi := ht (k i) ((Finset.le_sup (f := fun i => (-k i).toNat)
      (Finset.mem_univ i)).trans (le_max_right _ _))
    change CoreSpec.signedExtension cdefault (fun m => CharacterPhaseSpec.characterStar (χ i) m)
      ((n : ℤ) + k i) = residueCharacter (χ i) (translateValue (k i) (n : profiniteIntValue))
    rw [translate_nat _ _ hi, CoreSpec.signedExtension, ite_eq_left hi]
    exact (characterOnPositive (χ i) (by omega)).symm

end
end ArithmeticShiftLaws.ResidueLimits
