import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRowLaws
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingRowLaws

open CodingRowsSpec CodingRowLawsSpec ProfiniteInt

noncomputable section

private theorem integral_row_indicator (s : ℕ) [NeZero s] (i : ℕ) :
    (∫ z : ProfiniteInt, ({z | Divides s (z + (i : ProfiniteInt))} : Set ProfiniteInt).indicator
      (fun _ => (1 : ℝ)) z ∂haar) = (s : ℝ)⁻¹ := by
  have he : {z : ProfiniteInt | Divides s (z + (i : ProfiniteInt))} =
      {z : ProfiniteInt | residue s z = -(i : ZMod s)} := by
    ext z
    simp [Divides, add_eq_zero_iff_eq_neg]
  rw [he, integral_indicator_const (1 : ℝ) (isClopen_residue_fiber s _).2.measurableSet]
  change haar.real {z | residue s z = -(i : ZMod s)} * 1 = _
  rw [mul_one, measureReal_def, haar_residue_mass, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private theorem rowAverage_one_eq (L s : ℕ) [NeZero L] [NeZero s] (z : ProfiniteInt) :
    rowAverage ℝ L s z (fun _ => 1) =
      (s : ℝ) / L * ∑ i : Fin L,
        ({x : ProfiniteInt | Divides s (x + (i.val : ProfiniteInt))}).indicator
          (fun _ => (1 : ℝ)) z := by
  classical
  simp [rowAverage, rowIndices, Set.indicator]

theorem rowMean : rowMeanStatement := by
  classical
  intro Ω _ μ z hz L s _ _
  have hm (i : Fin L) :
      MeasurableSet {x : ProfiniteInt | Divides s (x + (i.val : ProfiniteInt))} := by
    change MeasurableSet ((fun x : ProfiniteInt => residue s (x + (i.val : ProfiniteInt))) ⁻¹' {0})
    exact ((continuous_residue s).comp (continuous_id.add continuous_const)).measurable
      (measurableSet_singleton _)
  have hint (i : Fin L) : Integrable (fun x : ProfiniteInt =>
      ({x : ProfiniteInt | Divides s (x + (i.val : ProfiniteInt))}).indicator
        (fun _ => (1 : ℝ)) x) haar := (integrable_const _).indicator (hm i)
  have hri : Integrable (fun x => rowAverage ℝ L s x (fun _ => 1)) haar := by
    simp_rw [rowAverage_one_eq]
    exact (integrable_finsetSum _ fun i _ => hint i).const_mul _
  have hmap : (∫ ω, rowAverage ℝ L s (z ω) (fun _ => 1) ∂μ) =
      ∫ x, rowAverage ℝ L s x (fun _ => 1) ∂haar := by
    rw [← hz.map_eq]
    exact (integral_map hz.measurable.aemeasurable
      (hz.map_eq.symm ▸ hri.aestronglyMeasurable)).symm
  rw [hmap]
  · simp_rw [rowAverage_one_eq]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hint i)]
    simp_rw [integral_row_indicator]
    simp
    have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
    have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    field_simp

theorem rowBound : rowBoundStatement := by
  classical
  intro L s _ _ z
  let R := rowIndices L s z
  have hcard : R.card ≤ L / s + 1 := by
    let f (i : R) : Fin (L / s + 1) :=
      ⟨i.val.val / s, Nat.lt_succ_of_le (Nat.div_le_div_right i.val.isLt.le)⟩
    have hrem (i : R) : i.val.val % s = (phase s z).val := by
      have hi := i.property
      change i.val ∈ CodingRows.rowIndices L s z at hi
      rw [CodingRows.rowIndicesAtPhase] at hi
      simpa [phaseIndices] using hi
    have hf : Function.Injective f := by
      intro i j hij
      have hdiv : i.val.val / s = j.val.val / s := congrArg Fin.val hij
      apply Subtype.ext
      apply Fin.ext
      calc
        i.val.val = i.val.val % s + s * (i.val.val / s) := (Nat.mod_add_div _ _).symm
        _ = j.val.val % s + s * (j.val.val / s) := by rw [hdiv, hrem i, hrem j]
        _ = j.val.val := Nat.mod_add_div _ _
    simpa using Fintype.card_le_of_injective f hf
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hmain : (s : ℝ) * (R.card : ℝ) ≤ L + s := by
    have hh : (s : ℝ) * (↑(L / s) : ℝ) ≤ L := by
      exact_mod_cast (Nat.mul_div_le L s)
    have hc : (R.card : ℝ) ≤ (↑(L / s) : ℝ) + 1 := by exact_mod_cast hcard
    calc
      _ ≤ (s : ℝ) * ((↑(L / s) : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg s)
      _ ≤ _ := by linarith
  change (s : ℝ) / L * (∑ _ ∈ R, (1 : ℝ)) ≤ _
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_mul_eq_mul_div]
  calc
    _ ≤ ((L : ℝ) + s) / L := div_le_div_of_nonneg_right hmain hL.le
    _ = _ := by rw [add_div, div_self hL.ne']

private theorem divides_mul_iff (s t : ℕ) [NeZero s] [NeZero t] (h : s.Coprime t)
    (z : ProfiniteInt) :
    Divides (s * t) z ↔ Divides s z ∧ Divides t z := by
  let e := ZMod.chineseRemainder h
  have hfst : (RingHom.fst (ZMod s) (ZMod t)).comp e.toRingHom =
      ZMod.castHom (dvd_mul_right s t) (ZMod s) := RingHom.ext_zmod _ _
  have hsnd : (RingHom.snd (ZMod s) (ZMod t)).comp e.toRingHom =
      ZMod.castHom (dvd_mul_left t s) (ZMod t) := RingHom.ext_zmod _ _
  have he : e (residue (s * t) z) = (residue s z, residue t z) := by
    apply Prod.ext
    · exact (DFunLike.congr_fun hfst _).trans (residue_compatible _ _ _ _)
    · exact (DFunLike.congr_fun hsnd _).trans (residue_compatible _ _ _ _)
  rw [Divides, Divides, Divides, ← e.injective.eq_iff, he, map_zero]
  exact Prod.mk_eq_zero

theorem rowIntersection : rowIntersectionStatement := by
  classical
  intro K _ L s t _ _ _ h z f
  have hrows : rowIndices L (s * t) z =
      (rowIndices L s z).filter fun i => Divides t (z + (i.val : ProfiniteInt)) := by
    ext i
    simp [rowIndices, divides_mul_iff s t h]
  unfold rowAverage
  rw [hrows, Finset.sum_filter]
  have hsum : (∑ i ∈ rowIndices L s z, divisibilityWeight K t z i.val * f i) =
      (t : K) * ∑ i ∈ rowIndices L s z,
        if Divides t (z + (i.val : ProfiniteInt)) then f i else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Divides t (z + (i.val : ProfiniteInt)) <;> simp [divisibilityWeight, hi]
  rw [hsum, Nat.cast_mul]
  ring

private def localPrimeWeight (p : Nat.Primes) (x : PrimeIntegers p) : ℝ := by
  classical
  exact if LocalUniformity.Compatible.residue p.val 1 x = 0 then p.val else 0

private def primeTerm (p : Nat.Primes) (z : ProfiniteInt) : ℝ :=
  localPrimeWeight p (z p)

private theorem divides_of_dvd {s t : ℕ} [NeZero s] [NeZero t] (h : s ∣ t)
    {z : ProfiniteInt} (hz : Divides t z) : Divides s z := by
  change residue t z = 0 at hz
  change residue s z = 0
  rw [← residue_compatible s t h z, hz, map_zero]

open scoped Classical in
private theorem primeTerm_eq (p : Nat.Primes) (z : ProfiniteInt) :
    primeTerm p z = if Divides p.val z then (p.val : ℝ) else 0 := by
  classical
  have h (a : ℕ) [NeZero a] (r : ZMod a) (hr : residue a z = r) :
      Divides a z ↔ r = 0 := by simp [Divides, hr]
  have h₁ := h (p.val ^ 1) _ (residue_at_prime_power p 1 z)
  have h₂ : Divides (p.val ^ 1) z ↔ Divides p.val z :=
    ⟨divides_of_dvd (by rw [pow_one]), divides_of_dvd (by rw [pow_one])⟩
  have he := h₂.symm.trans h₁
  by_cases hd : Divides p.val z
  · simp [primeTerm, localPrimeWeight, hd, he.mp hd]
  · simp [primeTerm, localPrimeWeight, hd, mt he.mpr hd]

private theorem measurable_localPrimeWeight (p : Nat.Primes) :
    Measurable (localPrimeWeight p) := by
  classical
  exact measurable_const.ite
    ((LocalUniformity.Compatible.Results.residue_continuous p.val 1).measurable
      (measurableSet_singleton _)) measurable_const

private theorem primeTerm_indicator (p : Nat.Primes) :
    primeTerm p = {z : ProfiniteInt | Divides p.val z}.indicator (fun _ => (p.val : ℝ)) := by
  classical
  funext z
  rw [primeTerm_eq]
  by_cases h : Divides p.val z <;> simp [Set.indicator, h]

private theorem measurableSet_primeDivides (p : Nat.Primes) :
    MeasurableSet {z : ProfiniteInt | Divides p.val z} :=
  (isClopen_residue_fiber p.val 0).2.measurableSet

private theorem integral_primeTerm (p : Nat.Primes) :
    (∫ z, primeTerm p z ∂haar) = 1 := by
  rw [primeTerm_indicator, integral_indicator_const _ (measurableSet_primeDivides p)]
  change haar.real {z | residue p.val z = 0} * (p.val : ℝ) = 1
  rw [measureReal_def, haar_residue_mass, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr p.property.ne_zero)

private theorem integrable_primeTerm (p : Nat.Primes) : Integrable (primeTerm p) haar := by
  rw [primeTerm_indicator]
  exact (integrable_const _).indicator (measurableSet_primeDivides p)

private theorem primeTerm_product (p q : Nat.Primes) :
    (fun z => primeTerm p z * primeTerm q z) =
      ({z : ProfiniteInt | Divides p.val z} ∩ {z : ProfiniteInt | Divides q.val z}).indicator
        (fun _ => (p.val : ℝ) * (q.val : ℝ)) := by
  classical
  funext z
  rw [primeTerm_eq, primeTerm_eq]
  by_cases hp : Divides p.val z <;> by_cases hq : Divides q.val z <;>
    simp [Set.indicator, hp, hq]

private theorem integral_primeTerm_product (p q : Nat.Primes) :
    (∫ z, primeTerm p z * primeTerm q z ∂haar) =
      if p = q then (p.val : ℝ) else 1 := by
  classical
  by_cases hpq : p = q
  · subst q
    rw [ite_eq_left rfl]
    calc
      _ = ∫ z, (p.val : ℝ) * primeTerm p z ∂haar := by
        congr 1
        funext z
        rw [primeTerm_eq]
        split_ifs <;> simp
      _ = _ := by rw [integral_const_mul, integral_primeTerm, mul_one]
  · rw [ite_eq_right hpq]
    have hind := (ApResidueLaws.coordinateLaws.1.indepFun hpq).comp
      (measurable_localPrimeWeight p) (measurable_localPrimeWeight q)
    change IndepFun (primeTerm p) (primeTerm q) haar at hind
    rw [hind.integral_fun_mul_eq_mul_integral
      (integrable_primeTerm p).aestronglyMeasurable (integrable_primeTerm q).aestronglyMeasurable,
      integral_primeTerm, integral_primeTerm, mul_one]

private theorem primeWeight_eq (F : Finset Nat.Primes) (hF : F.Nonempty) (z : ProfiniteInt) :
    primeWeight ℝ F hF z = (1 / (F.card : ℝ)) * ∑ p ∈ F, primeTerm p z := by
  simp [primeWeight, primeTerm_eq]

theorem primeWeightMean : primeWeightMeanStatement := by
  classical
  intro F hF
  rw [show (fun z => primeWeight ℝ F hF z) =
    fun z => (1 / (F.card : ℝ)) * ∑ p ∈ F, primeTerm p z from funext (primeWeight_eq F hF)]
  rw [integral_const_mul, integral_finsetSum _ fun p _ => integrable_primeTerm p]
  simp_rw [integral_primeTerm]
  simp [Nat.cast_ne_zero.mpr hF.card_ne_zero]

theorem primeWeightSecondMoment : primeWeightSecondMomentStatement := by
  classical
  intro F hF
  let c : ℝ := F.card
  let m : ℝ := (F.sup (fun p => p.val) : ℕ)
  have hc : 0 < c := Nat.cast_pos.mpr hF.card_pos
  have hpair (p q : Nat.Primes) (hp : p ∈ F) :
      (∫ z, primeTerm p z * primeTerm q z ∂haar) ≤ 1 + if p = q then m else 0 := by
    rw [integral_primeTerm_product]
    split_ifs
    · have hpm : (p.val : ℝ) ≤ m := by
        dsimp [m]
        exact_mod_cast (Finset.le_sup (f := fun p : Nat.Primes => p.val) hp)
      linarith
    · simp
  have hprod (p q : Nat.Primes) : Integrable (fun z => primeTerm p z * primeTerm q z) haar := by
    rw [primeTerm_product]
    exact (integrable_const _).indicator
      ((measurableSet_primeDivides p).inter (measurableSet_primeDivides q))
  have hexpand (z : ProfiniteInt) :
      primeWeight ℝ F hF z ^ 2 =
        (1 / c) ^ 2 * ∑ p ∈ F, ∑ q ∈ F, primeTerm p z * primeTerm q z := by
    rw [primeWeight_eq, mul_pow]
    congr 1
    rw [pow_two, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  change (∫ z, primeWeight ℝ F hF z ^ 2 ∂haar) ≤ 1 + m / c
  simp_rw [hexpand]
  rw [integral_const_mul, integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ => hprod p q)]
  simp_rw [integral_finsetSum _ (fun q _ => hprod _ q)]
  calc
    _ ≤ (1 / c) ^ 2 * ∑ p ∈ F, ∑ q ∈ F, (1 + if p = q then m else 0) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q _ => hpair p q hp)
        (sq_nonneg _)
    _ = (1 / c) ^ 2 * (c * (c + m)) := by
      congr 1
      calc
        _ = ∑ p ∈ F, (c + m) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.sum_add_distrib]
          simp [c, hp]
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, c]
    _ = _ := by field_simp

theorem primeBlocksIndependent : primeBlocksIndependentStatement := by
  intro ι S Y _ f hS hf
  let X (i : ι) := (p : S i) → PrimeIntegers p.val
  let restrict (z : ProfiniteInt) (i : ι) : X i := fun p => z p.val
  let select (j : Σ i, S i) : Nat.Primes := j.2.val
  have hsel : Function.Injective select := by
    rintro ⟨i, p⟩ ⟨j, q⟩ he
    change p.val = q.val at he
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hS hne) p.property (he.symm ▸ q.property)
    subst j
    have hpq : p = q := Subtype.ext he
    subst q
    rfl
  let μ (i : ι) (p : S i) := LocalUniformity.Compatible.haar p.val.val
  have hmap : haar.map restrict = Measure.infinitePi (fun i => Measure.infinitePi (μ i)) := by
    have hcomp : restrict = (MeasurableEquiv.piCurry (fun i (p : S i) => PrimeIntegers p.val)) ∘
        (fun z (j : Σ i, S i) => z (select j)) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
    change ((Measure.infinitePi _).map (fun z j => z (select j))).map _ = _
    rw [Measure.map_infinitePi_infinitePi_of_inj hsel]
    exact Measure.infinitePi_map_piCurry μ
  have hm (i : ι) : Measurable (fun z => restrict z i) :=
    measurable_pi_iff.mpr fun p => measurable_pi_apply p.val
  have hproj (i : ι) : haar.map (fun z => restrict z i) = Measure.infinitePi (μ i) := by
    rw [show (fun z => restrict z i) = (fun x : (i : ι) → X i => x i) ∘ restrict from rfl,
      ← Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hm), hmap]
    exact Measure.infinitePi_map_eval _ _
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map hm).mpr (by simpa only [hproj] using hmap)).comp f hf

private def blockWeight (F : Finset Nat.Primes)
    (x : (p : (F : Set Nat.Primes)) → PrimeIntegers p.val) : ℝ :=
  (1 / (F.card : ℝ)) * ∑ p ∈ F.attach, localPrimeWeight p.val (x ⟨p.val, p.property⟩)

private theorem measurable_blockWeight (F : Finset Nat.Primes) : Measurable (blockWeight F) := by
  unfold blockWeight
  refine measurable_const.mul (Finset.measurable_sum _ fun p _ => ?_)
  let q : (F : Set Nat.Primes) := ⟨p.val, p.property⟩
  exact (measurable_localPrimeWeight q.val).comp (measurable_pi_apply q)

private theorem blockWeight_eq (F : Finset Nat.Primes) (hF : F.Nonempty) (z : ProfiniteInt) :
    blockWeight F (fun p => z p.val) = primeWeight ℝ F hF z := by
  rw [primeWeight_eq, blockWeight]
  change _ * (∑ p ∈ F.attach, primeTerm p.val z) = _
  exact congrArg ((1 / (F.card : ℝ)) * ·) (Finset.sum_attach F (fun p => primeTerm p z))

theorem primeWeightsIndependent : primeWeightsIndependentStatement := by
  intro ι F hF h
  have hi := primeBlocksIndependent (fun i => (F i : Set Nat.Primes))
    (fun i => blockWeight (F i)) (fun i j hij => Finset.disjoint_coe.mpr (h hij))
    (fun i => measurable_blockWeight (F i))
  simpa only [blockWeight_eq _ (hF _)] using hi

private theorem measurable_valuation (p : Nat.Primes) :
    Measurable (LocalUniformity.Compatible.valuation p.val) := by
  apply measurable_to_countable'
  intro a
  induction a using WithTop.recTopCoe with
  | top =>
    have hset : (LocalUniformity.Compatible.valuation p.val) ⁻¹' {⊤} =
        ({0} : Set (PrimeIntegers p)) := by
      ext x
      by_cases hx : x = 0
      · simp [hx, LocalUniformity.Compatible.valuation]
      · simp [hx, LocalUniformity.Compatible.valuation, Padic.addValuation.apply (PadicInt.coe_ne_zero.mpr hx)]
    rw [hset]
    exact measurableSet_singleton _
  | coe a =>
    have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
    have hset : (LocalUniformity.Compatible.valuation p.val) ⁻¹' {(a : WithTop ℤ)} =
        ({0} : Set (PrimeIntegers p))ᶜ ∩
          (fun x : PrimeIntegers p => ‖x‖) ⁻¹' {(p.val : ℝ) ^ (-a)} := by
      ext x
      by_cases hx : x = 0
      · simp [hx, LocalUniformity.Compatible.valuation]
      · have hx' := PadicInt.coe_ne_zero.mpr hx
        simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_compl_iff,
          hx, not_false_eq_true, true_and, LocalUniformity.Compatible.valuation,
          Padic.addValuation.apply hx', WithTop.coe_eq_coe, ← PadicInt.norm_coe,
          Padic.norm_eq_zpow_neg_valuation hx']
        exact (zpow_right_inj₀ (zero_lt_one.trans hp) hp.ne').trans neg_inj |>.symm
    rw [hset]
    exact (measurableSet_singleton _).compl.inter
      (continuous_norm.measurable (measurableSet_singleton _))

theorem primeWeightIndependentOfValuations : primeWeightIndependentOfValuationsStatement := by
  intro F hF S h
  have hi := iIndepFun.indepFun_set (F : Set Nat.Primes) S h
    ApResidueLaws.coordinateLaws.1 (fun p => measurable_pi_apply p)
  have hv : Measurable (fun (x : (p : S) → PrimeIntegers p.val) (p : S) =>
      LocalUniformity.Compatible.valuation p.val.val (x p)) :=
    measurable_pi_iff.mpr fun p => (measurable_valuation p.val).comp (measurable_pi_apply p)
  have he : (blockWeight F ∘ fun (z : ProfiniteInt) (p : (F : Set Nat.Primes)) => z p.val) =
      primeWeight ℝ F hF := funext (blockWeight_eq F hF)
  have hh := hi.comp (measurable_blockWeight F) hv
  rw [he] at hh
  exact hh

end
end OrdinaryV89.CodingRowLaws
