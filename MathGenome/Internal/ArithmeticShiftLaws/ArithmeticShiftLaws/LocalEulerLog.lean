import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ConvolutionRules
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UnitLog
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.LocalEulerLog

open scoped BigOperators
open ArithmeticFunction PowerSeries Finset

namespace ArithmeticShiftLaws.LocalEulerLog

noncomputable section

variable {A : Type*} [CommRing A] [Algebra ℂ A]

abbrev primeSeries := @Specs.primeSeries
abbrev normalizedFactor := @Specs.normalizedFactor

omit [Algebra ℂ A] in
private theorem constant_primeSeries (V : ℕ → A) (p : ℕ) :
    constantCoeff (primeSeries V p) = V 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [primeSeries, Specs.primeSeries]

theorem normalizedFactor_spec : Specs.normalizedFactorStatement := by
  intro A _ _ χ V hV p _
  let M := primeSeries (fun n => algebraMap ℂ A (χ (V n))) p
  let F := primeSeries V p
  let Q := normalizedFactor χ V p
  change Q * M = F ∧ constantCoeff Q = 1 ∧ _
  have hF : constantCoeff F = 1 := (constant_primeSeries V p).trans hV.1
  have hM : constantCoeff M = 1 := by
    rw [constant_primeSeries, hV.1, map_one, map_one]
  have hQM : Q * M = F := by
    change (F * M.invOfUnit 1) * M = F
    rw [mul_assoc, invOfUnit_mul _ _ (by simpa using hM), mul_one]
  have hQ : constantCoeff Q = 1 := by
    change constantCoeff (F * M.invOfUnit 1) = 1
    simp [hF]
  refine ⟨hQM, hQ, fun k => ?_⟩
  let φ := PowerSeries.mapAlgHom χ
  have hMF : φ M = φ F := by
    ext j
    simp [φ, M, F, PowerSeries.mapAlgHom_apply, Specs.primeSeries]
  have hunit : IsUnit (φ M) :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr (hM ▸ isUnit_one)).map φ
  have hφQ : φ Q = 1 := by
    apply hunit.mul_left_cancel
    rw [mul_one, mul_comm (φ M), ← map_mul, hQM, hMF]
  have hzero : φ (Q - 1) = 0 := by rw [map_sub, hφQ, map_one, sub_self]
  have hc := congrArg (coeff k) hzero
  rw [show φ (Q - 1) = (Q - 1).map χ.toRingHom from rfl, coeff_map, _root_.map_zero] at hc
  exact hc

/-- The ideal of Dirichlet series with all coefficients in a given ideal. -/
private def coefficientIdeal (I : Ideal A) : Ideal (ArithmeticFunction A) where
  carrier := {f | ∀ n, f n ∈ I}
  zero_mem' := fun _ => I.zero_mem
  add_mem' hf hg := fun n => I.add_mem (hf n) (hg n)
  smul_mem' f g hg := fun n => by
    change (f * g) n ∈ I
    rw [ArithmeticFunction.mul_apply]
    exact I.sum_mem fun x _ => I.mul_mem_left _ (hg x.2)

omit [Algebra ℂ A] in
private theorem coefficientIdeal_pow_le (I : Ideal A) (b : ℕ) :
    coefficientIdeal I ^ b ≤ coefficientIdeal (I ^ b) := by
  induction b with
  | zero =>
    simp only [pow_zero, Ideal.one_eq_top]
    intro f _ n
    trivial
  | succ b ih =>
    rw [pow_succ, pow_succ]
    apply Ideal.mul_le.mpr
    intro f hf g hg n
    rw [ArithmeticFunction.mul_apply]
    exact (I ^ b * I).sum_mem fun x _ =>
      Ideal.mul_mem_mul (ih hf x.1) (hg x.2)

omit [Algebra ℂ A] in
private theorem coefficientIdeal_pow_eq_bot (I : Ideal A) {b : ℕ} (h : I ^ b = ⊥) :
    coefficientIdeal I ^ b = ⊥ := by
  refine le_bot_iff.mp (fun f hf => ?_)
  have hmem := coefficientIdeal_pow_le I b hf
  rw [h] at hmem
  exact Ideal.mem_bot.mpr (ArithmeticFunction.ext fun n => Ideal.mem_bot.mp (hmem n))

omit [Algebra ℂ A] in
private theorem localFactor_eq_zero {p n : ℕ} (hp : p.Prime)
    (F : PowerSeries A) (h : ∀ k : ℕ, p ^ k ≠ n) :
    ofPowerSeries p F n = 0 := by
  rw [ofPowerSeries_apply hp.one_lt, Function.extend_apply']
  · rfl
  · rintro ⟨k, hk⟩
    exact h k hk

omit [Algebra ℂ A] in
private theorem localFactor_other {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (F : PowerSeries A) {k : ℕ} (hk : k ≠ 0) :
    ofPowerSeries p F (q ^ k) = 0 := by
  apply localFactor_eq_zero hp
  intro j h
  by_cases hj : j = 0
  · rw [hj, pow_zero] at h
    exact (one_lt_pow' hq.one_lt hk).ne' h.symm
  · apply hpq
    apply Nat.prime_eq_prime_of_dvd_pow hp hq
    rw [← h]
    exact dvd_pow_self _ hj

private theorem map_log {B : Type*} [CommRing B] [Algebra ℂ B]
    (φ : A →ₐ[ℂ] B) (b : ℕ) (x : A) :
    φ (UnitLog.logOneAdd b x) = UnitLog.logOneAdd b (φ x) := by
  simp [UnitLog.logOneAdd, map_sum, map_smul]

private theorem logFactor_constant (b : ℕ) (Q : PowerSeries A)
    (hQ : constantCoeff Q = 1) :
    constantCoeff (UnitLog.logOneAdd b (Q - 1)) = 0 := by
  unfold UnitLog.logOneAdd
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hj0 : j ≠ 0 := Nat.ne_of_gt (Finset.mem_Ico.mp hj).1
  rw [Algebra.smul_def, map_mul, map_pow, map_sub, hQ, map_one, sub_self,
    zero_pow hj0, mul_zero]

private def AgreesOnDivisors (n : ℕ) (f g : ArithmeticFunction A) : Prop :=
  ∀ d : ℕ, d ∣ n → f d = g d

omit [Algebra ℂ A] in
private theorem AgreesOnDivisors.mul {n : ℕ} {f f' g g' : ArithmeticFunction A}
    (hf : AgreesOnDivisors n f f') (hg : AgreesOnDivisors n g g') :
    AgreesOnDivisors n (f * g) (f' * g') := by
  intro d hd
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  exact Finset.sum_congr rfl fun x hx => by
    rw [hf _ ((Nat.dvd_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).trans hd),
      hg _ ((Nat.dvd_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).trans hd)]

omit [Algebra ℂ A] in
private theorem AgreesOnDivisors.prod {n : ℕ} {f g : ℕ → ArithmeticFunction A}
    (s : Finset ℕ) (h : ∀ p ∈ s, AgreesOnDivisors n (f p) (g p)) :
    AgreesOnDivisors n (∏ p ∈ s, f p) (∏ p ∈ s, g p) := by
  induction s using Finset.induction_on with
  | empty => intro d _; simp
  | insert p s hp ih =>
    rw [prod_insert hp, prod_insert hp]
    exact (h p (mem_insert_self ..)).mul (ih fun q hq => h q (mem_insert_of_mem hq))

private def evalAddHom (n : ℕ) : ArithmeticFunction A →+ A where
  toFun f := f n
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Algebra ℂ A] in
private theorem sum_apply_at (s : Finset ℕ) (f : ℕ → ArithmeticFunction A) (n : ℕ) :
    (∑ j ∈ s, f j) n = ∑ j ∈ s, f j n :=
  map_sum (evalAddHom n) f s

private theorem AgreesOnDivisors.exp {n : ℕ} {f g : ArithmeticFunction A}
    (h : AgreesOnDivisors n f g) (b : ℕ) :
    AgreesOnDivisors n (UnitLog.exp b f) (UnitLog.exp b g) := by
  have hp (k : ℕ) : AgreesOnDivisors n (f ^ k) (g ^ k) := by
    induction k with
    | zero => intro d _; simp
    | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h
  intro d hd
  simp only [UnitLog.exp, sum_apply_at, ArithmeticFunction.smul_map]
  exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (hp j d hd)

omit [Algebra ℂ A] in
private theorem localProduct_primePower (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime)
    (F : ℕ → PowerSeries A) (hF : ∀ q ∈ s, constantCoeff (F q) = 1)
    {p : ℕ} (hp : p ∈ s) (k : ℕ) :
    (∏ q ∈ s, ofPowerSeries q (F q)) (p ^ k) = coeff k (F p) := by
  have hp' := hs p hp
  rw [← Finset.mul_prod_erase s (fun q => ofPowerSeries q (F q)) hp]
  have h : AgreesOnDivisors (p ^ k) (∏ q ∈ s.erase p, ofPowerSeries q (F q))
      (∏ _q ∈ s.erase p, (1 : ArithmeticFunction A)) := by
    apply AgreesOnDivisors.prod
    intro q hq d hd
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp').mp hd
    by_cases hj : j = 0
    · simp [hj, hF q (mem_of_mem_erase hq)]
    · rw [localFactor_other (hs q (mem_of_mem_erase hq)) hp'
        (ne_of_mem_erase hq) _ hj,
        ArithmeticFunction.one_apply_ne (one_lt_pow' hp'.one_lt hj).ne']
  simp only [Finset.prod_const_one] at h
  have h' := (show AgreesOnDivisors (p ^ k) (ofPowerSeries p (F p))
      (ofPowerSeries p (F p)) from fun _ _ => rfl).mul h
  rw [h' _ dvd_rfl, mul_one, ofPowerSeries_apply_pow hp'.one_lt]

omit [Algebra ℂ A] in
private theorem localProduct_agrees {n : ℕ} (hn : n ≠ 0) (f : ℕ → A)
    (hf : IsMultiplicative f) :
    AgreesOnDivisors n (∏ p ∈ n.primeFactors, ofPowerSeries p (primeSeries f p))
      (toArithmeticFunction f) := by
  let P := ∏ p ∈ n.primeFactors, ofPowerSeries p (primeSeries f p)
  have hP : P.IsMultiplicative := by
    apply isMultiplicative_finsetProd
    intro p hp
    exact isMultiplicative_ofPowerSeries_of_isPrimePow p
      (Nat.prime_of_mem_primeFactors hp).isPrimePow (primeSeries f p)
      ((constant_primeSeries f p).trans hf.1)
  have hf' := (toArithmeticFunction_isMultiplicative f).mpr hf
  intro d hd
  have hd0 : d ≠ 0 := fun e => hn (by simpa [e] using hd)
  change P d = _
  rw [hP.multiplicative_factorization P hd0,
    hf'.multiplicative_factorization (toArithmeticFunction f) hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  change P (p ^ d.factorization p) = toArithmeticFunction f (p ^ d.factorization p)
  rw [toArithmeticFunction_apply _ (pow_pos hp'.pos _)]
  change (∏ q ∈ n.primeFactors, ofPowerSeries q (primeSeries f q))
    (p ^ d.factorization p) = _
  rw [localProduct_primePower _ (fun _ => Nat.prime_of_mem_primeFactors) _
    (fun q _ => (constant_primeSeries f q).trans hf.1) (Nat.primeFactors_mono hd hn hp)]
  exact coeff_mk _ _

private def primeLabels (F : ℕ → PowerSeries A) (n : ℕ) : A :=
  if IsPrimePow n then coeff (n.factorization n.minFac) (F n.minFac) else 0

omit [Algebra ℂ A] in
private theorem primeLabels_pow (F : ℕ → PowerSeries A) {p k : ℕ}
    (hp : p.Prime) (hk : k ≠ 0) :
    primeLabels F (p ^ k) = coeff k (F p) := by
  unfold primeLabels
  rw [ite_eq_left ((isPrimePow_pow_iff hk).mpr hp.isPrimePow), hp.pow_minFac hk,
    hp.factorization_pow, Finsupp.single_eq_same]

omit [Algebra ℂ A] in
private theorem localSum_agrees {n : ℕ} (hn : n ≠ 0) (F : ℕ → PowerSeries A)
    (hF : ∀ p : ℕ, p.Prime → constantCoeff (F p) = 0) :
    AgreesOnDivisors n (∑ p ∈ n.primeFactors, ofPowerSeries p (F p))
      (toArithmeticFunction (primeLabels F)) := by
  intro d hd
  have hd' : 0 < d := Nat.pos_of_ne_zero (fun e => hn (by simpa [e] using hd))
  rw [sum_apply_at, toArithmeticFunction_apply _ hd']
  by_cases h : IsPrimePow d
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp h
    have hp' := hp.mem_primeFactors ((dvd_pow_self _ hk.ne').trans hd) hn
    rw [primeLabels_pow F hp hk.ne', ← ofPowerSeries_apply_pow hp.one_lt,
      Finset.sum_eq_single p]
    · intro q hq hqp
      exact localFactor_other (Nat.prime_of_mem_primeFactors hq) hp hqp _ hk.ne'
    · exact fun hh => (hh hp').elim
  · rw [primeLabels, ite_eq_right h]
    apply Finset.sum_eq_zero
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    by_cases hd1 : d = 1
    · simp [hd1, hF p hp']
    · apply localFactor_eq_zero hp'
      intro k e
      have hk : k ≠ 0 := fun hk => hd1 (by simpa [hk] using e.symm)
      exact h (e ▸ (isPrimePow_pow_iff hk).mpr hp'.isPrimePow)

private theorem exp_sum (J : Ideal (ArithmeticFunction A)) (b : ℕ)
    (hb : 0 < b) (hJ : J ^ b = ⊥) (s : Finset ℕ) (F : ℕ → ArithmeticFunction A)
    (hF : ∀ p ∈ s, F p ∈ J) :
    UnitLog.exp b (∑ p ∈ s, F p) = ∏ p ∈ s, UnitLog.exp b (F p) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty, prod_empty]
    unfold UnitLog.exp
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      rw [zero_pow hj, smul_zero]
    · exact fun h => (h (Finset.mem_range.mpr hb)).elim
  | insert p s hp ih =>
    rw [sum_insert hp, prod_insert hp, UnitLog.expAdd J b hb hJ _
      (hF p (mem_insert_self ..)) _ (J.sum_mem fun q hq => hF q (mem_insert_of_mem hq)),
      ih fun q hq => hF q (mem_insert_of_mem hq)]

theorem expansion : Specs.expansionStatement := by
  intro A _ _ χ V hV b hb hnil
  let I := RingHom.ker χ.toRingHom
  let J := coefficientIdeal I
  have hJ : J ^ b = ⊥ := coefficientIdeal_pow_eq_bot I hnil
  let m : ℕ → A := fun n => algebraMap ℂ A (χ (V n))
  have hm : IsMultiplicative m := by
    refine ⟨by simp [m, hV.1], fun u v hu hv huv => ?_⟩
    simp [m, hV.2 u v hu hv huv]
  let Q := normalizedFactor χ V
  let L := fun p => UnitLog.logOneAdd b (Q p - 1)
  let H := primeLabels L
  have hQ (p : ℕ) (hp : p.Prime) :
      Q p * primeSeries m p = primeSeries V p ∧ constantCoeff (Q p) = 1 ∧
      ∀ k : ℕ, coeff k (Q p - 1) ∈ I := normalizedFactor_spec χ V hV p hp
  have hL₀ (p : ℕ) (hp : p.Prime) : constantCoeff (L p) = 0 :=
    logFactor_constant b _ (hQ p hp).2.1
  have hN (p : ℕ) (hp : p.Prime) : ofPowerSeries p (Q p - 1) ∈ J := by
    intro d
    by_cases hd : ∃ k : ℕ, p ^ k = d
    · obtain ⟨k, rfl⟩ := hd
      rw [ofPowerSeries_apply_pow hp.one_lt]
      exact (hQ p hp).2.2 k
    · rw [localFactor_eq_zero hp _ (fun k hk => hd ⟨k, hk⟩)]
      exact I.zero_mem
  let : IsScalarTower ℂ A (ArithmeticFunction A) :=
    ⟨fun a z f => ArithmeticFunction.ext fun n => smul_assoc a z (f n)⟩
  have hmap (p : ℕ) :
      ofPowerSeries p (L p) = UnitLog.logOneAdd b (ofPowerSeries p (Q p - 1)) := by
    exact map_log ((ofPowerSeries (R := A) p).restrictScalars ℂ) b (Q p - 1)
  have hL (p : ℕ) (hp : p.Prime) : ofPowerSeries p (L p) ∈ J := by
    rw [hmap p]
    exact UnitLog.logOneAdd_mem J b (hN p hp)
  have hE (p : ℕ) (hp : p.Prime) :
      UnitLog.exp b (ofPowerSeries p (L p)) = ofPowerSeries p (Q p) := by
    rw [hmap p,
      (UnitLog.inverseLaws J b hb hJ _ (hN p hp)).2.2.2, map_sub, map_one]
    abel
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro d _ hd
    exact ite_eq_right hd
  · intro d
    by_cases hd : IsPrimePow d
    · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff d).mp hd
      change primeLabels L (p ^ k) ∈ I
      rw [primeLabels_pow L hp hk.ne', ← ofPowerSeries_apply_pow hp.one_lt]
      exact hL p hp _
    · change (if IsPrimePow d then _ else _) ∈ I
      rw [ite_eq_right hd]
      exact I.zero_mem
  · intro p hp k
    change primeLabels L (p ^ k) = coeff k (L p)
    rcases eq_or_ne k 0 with rfl | hk
    · simp [pow_zero, primeLabels, not_isPrimePow_one, coeff_zero_eq_constantCoeff, hL₀ p hp]
    · exact primeLabels_pow L hp hk
  · intro n hn
    let s := n.primeFactors
    have hs (p : ℕ) (hp : p ∈ s) := Nat.prime_of_mem_primeFactors hp
    have hVn := localProduct_agrees hn.ne' V hV
    have hmn := localProduct_agrees hn.ne' m hm
    have hHn := (localSum_agrees hn.ne' L hL₀).exp b
    have hproducts :
        (∏ p ∈ s, ofPowerSeries p (primeSeries V p)) =
        (∏ p ∈ s, ofPowerSeries p (primeSeries m p)) *
          UnitLog.exp b (∑ p ∈ s, ofPowerSeries p (L p)) := by
      rw [exp_sum J b hb hJ _ _ (fun p hp => hL p (hs p hp)), ← prod_mul_distrib]
      apply prod_congr rfl
      intro p hp
      rw [hE p (hs p hp), ← map_mul, mul_comm (primeSeries m p), (hQ p (hs p hp)).1]
    let E := UnitLog.exp b (toArithmeticFunction H)
    have hval : V n = (toArithmeticFunction m * E) n := by
      rw [← toArithmeticFunction_apply V hn, ← hVn n dvd_rfl]
      change (∏ p ∈ s, ofPowerSeries p (primeSeries V p)) n = _
      rw [hproducts]
      exact (hmn.mul hHn) n dvd_rfl
    have he : toArithmeticFunction (E : ℕ → A) = E := by
      ext d
      rcases d with _ | d
      · simp
      · exact toArithmeticFunction_apply _ (Nat.succ_pos d)
    rw [hval, ← he, ← toArithmeticFunction_mul, toArithmeticFunction_apply _ hn]

end

end ArithmeticShiftLaws.LocalEulerLog
