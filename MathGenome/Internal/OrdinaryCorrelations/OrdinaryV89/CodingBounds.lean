import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBounds
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivision
import Mathlib.Probability.Independence.Integration

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingBounds

noncomputable section

open CodingWeight (DivisorLaw Cutoff quotient measurable_quotient quotient_mul mul_quotient
  divides_iff measurable_weight)
open CodingWeightSpec (weight)
open CodingBoundsSpec (productMass productCutoff)

local notation "haarMeasure" => ProfiniteInt.haar

private theorem integrable_bounded (f : ProfiniteInt → ℝ) (hf : Measurable f)
    (C : ℝ) (h₀ : ∀ z, 0 ≤ f z) (hC : ∀ z, f z ≤ C) : Integrable f haarMeasure :=
  (integrable_const C).mono' hf.aestronglyMeasurable <|
    ae_of_all _ fun z => by simpa only [Real.norm_eq_abs, abs_of_nonneg (h₀ z)] using hC z

private theorem integrable_cutoff {P : Finset Nat.Primes} (w : Cutoff P) :
    Integrable w.toFun haarMeasure :=
  integrable_bounded _ w.measurable 1 (fun z => (w.bounds z).1) (fun z => (w.bounds z).2)

theorem nonnegative : CodingBoundsSpec.nonnegativeStatement := by
  classical
  intro P π w z
  unfold CodingWeightSpec.weight
  exact Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (π.nonneg a)) (w.bounds _).1
    · exact le_rfl

private theorem integral_divisor {P : Finset Nat.Primes} (w : Cutoff P) (a : ℕ+) :
    (∫ z in ApDivisionSpec.zeroClass (a : ℕ), w.toFun (quotient a z) ∂haarMeasure) *
      ((a : ℕ) : ℝ) = ∫ z, w.toFun z ∂haarMeasure := by
  have hm : Measurable (ApDivisionSpec.multiply (a : ℕ)) :=
    (ApDivision.image (a : ℕ)).1.measurable
  have hmap := integral_map (μ := haarMeasure) hm.aemeasurable
    ((w.measurable.comp (measurable_quotient a)).aestronglyMeasurable
      (μ := Measure.map (ApDivisionSpec.multiply (a : ℕ)) haarMeasure))
  rw [ApDivision.pushforward (a : ℕ), integral_smul_measure, ENNReal.toReal_natCast,
    smul_eq_mul, mul_comm] at hmap
  simpa only [ApDivisionSpec.multiply, Function.comp_apply, quotient_mul] using hmap

theorem integral_weight : CodingBoundsSpec.integralStatement := by
  classical
  intro P π w
  constructor
  · let f (a : ℕ+) : ProfiniteInt → ℝ :=
      (ApDivisionSpec.zeroClass (a : ℕ)).indicator
        (fun z => ((a : ℕ) : ℝ) * π.mass a * w.toFun (quotient a z))
    have hs (a : ℕ+) : MeasurableSet (ApDivisionSpec.zeroClass (a : ℕ)) :=
      (ApDivision.image (a : ℕ)).2.2.2.1.measurableSet
    have hf (a : ℕ+) : Integrable (f a) haarMeasure := by
      refine (integrable_bounded (fun z => w.toFun (quotient a z))
        (w.measurable.comp (measurable_quotient a)) 1 (fun z => (w.bounds _).1)
        (fun z => (w.bounds _).2) |>.const_mul _).indicator (hs a)
    change (∫ z, ∑ a ∈ π.mass.support, f a z ∂haarMeasure) = _
    rw [integral_finsetSum _ fun a _ => hf a]
    calc
      (∑ a ∈ π.mass.support, ∫ z, f a z ∂haarMeasure) =
          ∑ a ∈ π.mass.support, π.mass a * (∫ z, w.toFun z ∂haarMeasure) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        change (∫ z, (ApDivisionSpec.zeroClass (a : ℕ)).indicator _ z ∂haarMeasure) = _
        rw [integral_indicator (hs a), integral_const_mul, mul_comm ((a : ℕ) : ℝ),
          mul_assoc, mul_comm ((a : ℕ) : ℝ), integral_divisor]
      _ = _ := by rw [← Finset.sum_mul, π.total, one_mul]
  · calc
      (∫ z, w.toFun z ∂haarMeasure) ≤ ∫ _ : ProfiniteInt, (1 : ℝ) ∂haarMeasure :=
        integral_mono (integrable_cutoff w) (integrable_const _) fun z => (w.bounds z).2
      _ = 1 := by simp

theorem second_moment : CodingBoundsSpec.secondMomentStatement := by
  intro P π w M hM
  have h₀ := nonnegative π w
  have hM₀ : 0 ≤ M := (h₀ 0).trans (hM 0)
  have hU := integrable_bounded _ (measurable_weight π w) M h₀ hM
  have hsq : Integrable (fun z => weight π w z ^ 2) haarMeasure :=
    integrable_bounded _ ((measurable_weight π w).pow_const 2) (M ^ 2)
      (fun z => sq_nonneg _) (fun z => pow_le_pow_left₀ (h₀ z) (hM z) 2)
  calc
    (∫ z, weight π w z ^ 2 ∂haarMeasure) ≤ ∫ z, M * weight π w z ∂haarMeasure :=
      integral_mono hsq (hU.const_mul M) fun z => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hM z) (h₀ z)
    _ = M * (∫ z, w.toFun z ∂haarMeasure) := by
      rw [integral_const_mul, (integral_weight π w).1]
    _ ≤ M := by simpa using mul_le_mul_of_nonneg_left (integral_weight π w).2 hM₀

private theorem cutoff_mul {P : Finset Nat.Primes} (w : Cutoff P) (s : ℕ+)
    (hs : ∀ p ∈ P, ¬p.val ∣ (s : ℕ)) (z : ProfiniteInt) :
    w.toFun (((s : ℕ) : ProfiniteInt) * z) = w.toFun z := by
  apply w.dependsOn
  intro p hp
  let v := LocalUniformity.Compatible.valuation p.val
  change v (((s : ℕ) : PrimeIntegers p) * z p) = v (z p)
  have hvm (x y : PrimeIntegers p) : v (x * y) = v x + v y :=
    Padic.addValuation.map_mul x.val y.val
  rw [hvm]
  suffices v ((s : ℕ) : PrimeIntegers p) = 0 by rw [this, zero_add]
  change Padic.addValuation (((s : ℕ) : PrimeIntegers p) : ℚ_[p.val]) = 0
  rw [PadicInt.coe_natCast, Padic.addValuation.apply (Nat.cast_ne_zero.mpr s.ne_zero),
    Padic.valuation_natCast, padicValNat.eq_zero_of_not_dvd (hs p hp)]
  rfl

private theorem divides_mul_iff (a s : ℕ+) (h : (s : ℕ).Coprime (a : ℕ)) (z : ProfiniteInt) :
    ProfiniteInt.Divides (a : ℕ) (((s : ℕ) : ProfiniteInt) * z) ↔
      ProfiniteInt.Divides (a : ℕ) z := by
  unfold ProfiniteInt.Divides
  rw [map_mul, map_natCast]
  exact (ZMod.unitOfCoprime (s : ℕ) h).isUnit.mul_right_eq_zero

private theorem quotient_commute_mul (a s : ℕ+) {z : ProfiniteInt}
    (hz : ProfiniteInt.Divides (a : ℕ) z) :
    quotient a (((s : ℕ) : ProfiniteInt) * z) = ((s : ℕ) : ProfiniteInt) * quotient a z := by
  conv_lhs => rw [← mul_quotient a z hz]
  rw [mul_left_comm, quotient_mul]

theorem dilation : CodingBoundsSpec.dilationStatement := by
  classical
  intro P π w hπ s hs
  have h (z : ProfiniteInt) : weight π w (((s : ℕ) : ProfiniteInt) * z) = weight π w z := by
    unfold CodingWeightSpec.weight
    refine Finset.sum_congr rfl fun a ha => ?_
    have hc : (s : ℕ).Coprime (a : ℕ) := by
      by_contra hn
      obtain ⟨p, hp, hps, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      exact hs ⟨p, hp⟩ (hπ a ha ⟨p, hp⟩ hpa) hps
    rw [if_congr (divides_mul_iff a s hc z) rfl rfl]
    split_ifs with hz
    · change _ * w.toFun (quotient a (((s : ℕ) : ProfiniteInt) * z)) =
        _ * w.toFun (quotient a z)
      rw [quotient_commute_mul a s hz, cutoff_mul w s hs]
    · rfl
  exact ⟨h, fun z hz => by simpa only [mul_quotient s z hz] using (h (quotient s z)).symm⟩

private theorem divides_product_iff (a b : ℕ+) (h : (b : ℕ).Coprime (a : ℕ))
    (z : ProfiniteInt) : ProfiniteInt.Divides ((a * b : ℕ+) : ℕ) z ↔
      ProfiniteInt.Divides (a : ℕ) z ∧ ProfiniteInt.Divides (b : ℕ) z := by
  simp only [divides_iff]
  have hab (x : ProfiniteInt) :
      (((a * b : ℕ+) : ℕ) : ProfiniteInt) * x =
        ((a : ℕ) : ProfiniteInt) * (((b : ℕ) : ProfiniteInt) * x) := by
    rw [PNat.mul_coe, Nat.cast_mul, mul_assoc]
  constructor
  · rintro ⟨x, rfl⟩
    rw [hab]
    exact ⟨⟨_, rfl⟩, ⟨_, mul_left_comm _ _ _⟩⟩
  · rintro ⟨ha, ⟨y, rfl⟩⟩
    have hay := (divides_mul_iff a b h y).mp ((divides_iff a _).mpr ha)
    obtain ⟨x, hx⟩ := (divides_iff a y).mp hay
    exact ⟨x, by rw [hab, mul_left_comm, hx]⟩

private def divisorFactor {P : Finset Nat.Primes} (w : Cutoff P) (z : ProfiniteInt)
    (a : ℕ+) : ℝ := by
  classical
  exact if ProfiniteInt.Divides (a : ℕ) z then ((a : ℕ) : ℝ) * w.toFun (quotient a z) else 0

private theorem weight_eq_sum {P : Finset Nat.Primes} (π : DivisorLaw)
    (w : Cutoff P) (z : ProfiniteInt) :
    weight π w z = ∑ a ∈ π.mass.support, π.mass a * divisorFactor w z a := by
  classical
  unfold CodingWeightSpec.weight
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold divisorFactor
  split_ifs <;> ring

private theorem divisorFactor_product {P Q : Finset Nat.Primes} (w₁ : Cutoff P) (w₂ : Cutoff Q)
    (a b : ℕ+) (ha : ∀ p ∈ Q, ¬p.val ∣ (a : ℕ)) (hb : ∀ p ∈ P, ¬p.val ∣ (b : ℕ))
    (hc : (b : ℕ).Coprime (a : ℕ)) (z : ProfiniteInt) :
    divisorFactor (productCutoff w₁ w₂) z (a * b) =
      divisorFactor w₁ z a * divisorFactor w₂ z b := by
  classical
  by_cases hz : ProfiniteInt.Divides ((a * b : ℕ+) : ℕ) z
  · obtain ⟨x, rfl⟩ := (divides_iff (a * b) z).mp hz
    obtain ⟨hza, hzb⟩ := (divides_product_iff a b hc _).mp hz
    simp only [divisorFactor, ite_eq_left hz, ite_eq_left hza, ite_eq_left hzb, quotient_mul]
    have hab (x : ProfiniteInt) :
        (((a * b : ℕ+) : ℕ) : ProfiniteInt) * x =
          ((a : ℕ) : ProfiniteInt) * (((b : ℕ) : ProfiniteInt) * x) := by
      rw [PNat.mul_coe, Nat.cast_mul, mul_assoc]
    rw [hab, quotient_mul, mul_left_comm _ ((b : ℕ) : ProfiniteInt), quotient_mul,
      cutoff_mul w₁ b hb, cutoff_mul w₂ a ha]
    change (((a * b : ℕ+) : ℕ) : ℝ) * (w₁.toFun x * w₂.toFun x) = _
    rw [PNat.mul_coe, Nat.cast_mul]
    ring
  · have hn := (divides_product_iff a b hc z).not.mp hz
    by_cases ha' : ProfiniteInt.Divides (a : ℕ) z
    · have hb' : ¬ProfiniteInt.Divides (b : ℕ) z := fun h => hn ⟨ha', h⟩
      simp only [divisorFactor, ite_eq_right hz, ite_eq_left ha', ite_eq_right hb', mul_zero]
    · simp only [divisorFactor, ite_eq_right hz, ite_eq_right ha', zero_mul]

/-- Extend a tuple of selected coordinates by zeros at all other primes. -/
private def extendCoords (P : Finset Nat.Primes) (x : (p : P) → PrimeIntegers p.val) :
    ProfiniteInt := fun p => if h : p ∈ P then x ⟨p, h⟩ else 0

private theorem measurable_extendCoords (P : Finset Nat.Primes) : Measurable (extendCoords P) := by
  apply Measurable.of_eval
  intro p
  change Measurable (fun x : (i : P) → PrimeIntegers i.val =>
    if h : p ∈ P then x ⟨p, h⟩ else (0 : PrimeIntegers p))
  by_cases hp : p ∈ P
  · simp only [dite_eq_left hp]
    exact measurable_pi_apply (⟨p, hp⟩ : P)
  · simp only [dite_eq_right hp]
    exact measurable_const

private theorem integral_productCutoff {P Q : Finset Nat.Primes} (w₁ : Cutoff P) (w₂ : Cutoff Q)
    (hdis : Disjoint P Q) :
    (∫ z, (productCutoff w₁ w₂).toFun z ∂haarMeasure) =
      (∫ z, w₁.toFun z ∂haarMeasure) * (∫ z, w₂.toFun z ∂haarMeasure) := by
  have hrestrict {S : Finset Nat.Primes} (w : Cutoff S) :
      ((w.toFun ∘ extendCoords S) ∘ (fun z : ProfiniteInt => fun p : S => z p.val)) = w.toFun := by
    funext z
    apply w.dependsOn
    intro p hp
    change LocalUniformity.Compatible.valuation p.val (extendCoords S (fun i => z i.val) p) =
      LocalUniformity.Compatible.valuation p.val (z p)
    rw [extendCoords, dite_eq_left hp]
  have hi := ProbabilityTheory.iIndepFun.indepFun_finset P Q hdis
    ApResidueLaws.coordinateLaws.1 (fun p => measurable_pi_apply p)
  have h := hi.comp (w₁.measurable.comp (measurable_extendCoords P))
    (w₂.measurable.comp (measurable_extendCoords Q))
  rw [hrestrict w₁, hrestrict w₂] at h
  exact h.integral_fun_mul_eq_mul_integral w₁.measurable.aestronglyMeasurable
    w₂.measurable.aestronglyMeasurable

private theorem productMass_eq_sum {π₁ π₂ : DivisorLaw} (c : ℕ+) :
    productMass π₁ π₂ c =
      ∑ ab ∈ (π₁.mass.support ×ˢ π₂.mass.support).filter (fun ab => ab.1 * ab.2 = c),
        π₁.mass ab.1 * π₂.mass ab.2 := by
  classical
  rw [Finset.sum_filter]
  rfl

theorem product : CodingBoundsSpec.productStatement := by
  classical
  intro P Q π₁ π₂ w₁ w₂ h₁ h₂ hdis
  let pairs := π₁.mass.support ×ˢ π₂.mass.support
  let mulPair : ℕ+ × ℕ+ → ℕ+ := fun ab => ab.1 * ab.2
  let divisors := pairs.image mulPair
  have hmaps (ab : ℕ+ × ℕ+) (hab : ab ∈ pairs) : mulPair ab ∈ divisors :=
    Finset.mem_image_of_mem mulPair hab
  have hsupp (c : ℕ+) (hc : productMass π₁ π₂ c ≠ 0) : c ∈ divisors := by
    by_contra hn
    apply hc
    rw [productMass_eq_sum]
    apply Finset.sum_eq_zero
    intro ab hab
    obtain ⟨hab, he⟩ := Finset.mem_filter.mp hab
    exact (hn (he ▸ hmaps ab hab)).elim
  let mass := Finsupp.onFinset divisors (productMass π₁ π₂) hsupp
  have hsum (f : ℕ+ → ℝ) :
      (∑ c ∈ mass.support, mass c * f c) =
        ∑ ab ∈ pairs, (π₁.mass ab.1 * π₂.mass ab.2) * f (mulPair ab) := by
    calc
      _ = ∑ c ∈ divisors, mass c * f c := by
        refine Finset.sum_subset Finsupp.support_onFinset_subset fun c _ hc => ?_
        rw [Finsupp.notMem_support_iff.mp hc, zero_mul]
      _ = ∑ c ∈ divisors, ∑ ab ∈ pairs.filter (fun ab => mulPair ab = c),
          (π₁.mass ab.1 * π₂.mass ab.2) * f (mulPair ab) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        change productMass π₁ π₂ c * f c = _
        rw [productMass_eq_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun ab hab => by
          rw [show mulPair ab = c from (Finset.mem_filter.mp hab).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to hmaps _
  have htotal : ∑ c ∈ mass.support, mass c = 1 := by
    calc
      _ = ∑ ab ∈ pairs, π₁.mass ab.1 * π₂.mass ab.2 := by
        simpa only [mul_one] using hsum (fun _ => 1)
      _ = 1 := by
        dsimp only [pairs]
        rw [Finset.sum_product]
        simp only [← Finset.mul_sum, π₂.total, mul_one, π₁.total]
  let π : DivisorLaw := ⟨mass, fun c => by
      change 0 ≤ productMass π₁ π₂ c
      rw [productMass_eq_sum]
      exact Finset.sum_nonneg fun ab _ => mul_nonneg (π₁.nonneg _) (π₂.nonneg _), htotal⟩
  refine ⟨π, fun c => rfl, ?_, ?_, ?_⟩
  · intro c hc p hp
    have hcd : c ∈ divisors := hsupp c (Finsupp.mem_support_iff.mp hc)
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hcd
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    change p.val ∣ ((ab.1 * ab.2 : ℕ+) : ℕ) at hp
    rw [PNat.mul_coe, p.property.dvd_mul] at hp
    exact hp.elim (fun h => Finset.mem_union_left Q (h₁ ab.1 ha p h))
      (fun h => Finset.mem_union_right P (h₂ ab.2 hb p h))
  · intro z
    rw [weight_eq_sum, weight_eq_sum, weight_eq_sum]
    change (∑ c ∈ mass.support, mass c * divisorFactor (productCutoff w₁ w₂) z c) = _
    rw [hsum]
    dsimp only [pairs]
    rw [Finset.sum_product, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have haa p (hp : p ∈ Q) (hpa : p.val ∣ (a : ℕ)) :=
      Finset.disjoint_left.mp hdis (h₁ a ha p hpa) hp
    have hbb p (hp : p ∈ P) (hpb : p.val ∣ (b : ℕ)) :=
      Finset.disjoint_left.mp hdis hp (h₂ b hb p hpb)
    have hc : (b : ℕ).Coprime (a : ℕ) := by
      by_contra hn
      obtain ⟨p, hp, hpb, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      exact hbb ⟨p, hp⟩ (h₁ a ha ⟨p, hp⟩ hpa) hpb
    dsimp only [mulPair]
    rw [divisorFactor_product w₁ w₂ _ _ haa hbb hc]
    ring
  · rw [(integral_weight π _).1, (integral_weight π₁ _).1, (integral_weight π₂ _).1]
    exact integral_productCutoff w₁ w₂ hdis

end

end OrdinaryV89.CodingBounds
