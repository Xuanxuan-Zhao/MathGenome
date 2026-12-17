import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.HighestDifference
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.InvariantData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundFourier
import Mathlib.Algebra.Polynomial.Roots

open Filter Function MeasureTheory Set
open scoped BigOperators Polynomial Topology

namespace ArithmeticShiftLaws

noncomputable section

private def advanceSite {I : Type*} (p : I × ℤ) : I × ℤ := (p.1, p.2 + 1)

private def differenceExponents {I : Type*} (a : MonomialExponents I) :
    MonomialExponents I :=
  a.mapDomain advanceSite - a

private theorem pathMonomial_add {I : Type*} (a b : MonomialExponents I)
    (x : BackgroundSpec.Point I) :
    pathMonomial (a + b) x = pathMonomial a x * pathMonomial b x :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

private theorem pathMonomial_difference {I : Type*} (a : MonomialExponents I) :
    pathMonomial (differenceExponents a) =
      multiplicativeDifference BackgroundSpec.backgroundShift (pathMonomial a) := by
  funext x
  have hshift : pathMonomial (a.mapDomain advanceSite) x =
      pathMonomial a (BackgroundSpec.backgroundShift x) :=
    Finsupp.prod_mapDomain_index (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)
  have hadd := pathMonomial_add (differenceExponents a) a x
  rw [show differenceExponents a + a = a.mapDomain advanceSite by
    simp [differenceExponents], hshift] at hadd
  change _ = _ * (pathMonomial a x)⁻¹
  rw [hadd, mul_assoc, mul_inv_cancel, mul_one]

private theorem pathMonomial_iterate {I : Type*} (a : MonomialExponents I) (d : ℕ) :
    pathMonomial (differenceExponents^[d] a) =
      iteratedDifference BackgroundSpec.backgroundShift d (pathMonomial a) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [InvariantDataSpec.iteratedDifference, iterate_succ_apply'] at ih ⊢
    rw [pathMonomial_difference, ih]

private theorem difference_coefficient_zero {I : Type*} (a : MonomialExponents I)
    (N : ℕ+) (t : I → ℝ) (D : ℕ) :
    BackgroundFourierSpec.coefficients N t (differenceExponents a) D 0 = 0 := by
  let weight : I × ℤ → ℤ → ℝ := fun p m => (m : ℝ) * t p.1
  have hz (p : I × ℤ) : weight p 0 = 0 := by simp [weight]
  have hadd (p : I × ℤ) (m n : ℤ) :
      weight p (m + n) = weight p m + weight p n := by simp [weight, add_mul]
  have hsum : (differenceExponents a).sum weight = 0 := by
    unfold differenceExponents
    have hsub (p : I × ℤ) (m n : ℤ) :
        weight p (m - n) = weight p m - weight p n := by simp [weight, sub_mul]
    rw [Finsupp.sum_sub_index hsub, Finsupp.sum_mapDomain_index hz hadd]
    exact sub_self _
  simpa [BackgroundFourierSpec.coefficients, TaylorPathsSpec.frequencyCoefficient,
    Finsupp.sum, weight] using hsum

private theorem difference_succ {Ω : Type*} (S : Ω → Ω) (V : Ω → Circle) (d : ℕ) :
    iteratedDifference S (d + 1) V = multiplicativeDifference S (iteratedDifference S d V) :=
  iterate_succ_apply' _ _ _

private theorem difference_eq_one_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : Ω → Ω) (V : Ω → Circle) :
    (multiplicativeDifference S V =ᵐ[P] 1) ↔ V ∘ S =ᵐ[P] V := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h] with x hx
    have hx' : V (S x) / V x = 1 := by simpa [InvariantDataSpec.multiplicativeDifference,
      div_eq_mul_inv] using hx
    exact div_eq_one.mp hx'
  · filter_upwards [h] with x hx
    change V (S x) * (V x)⁻¹ = 1
    change V (S x) = V x at hx
    simp [hx]

private theorem iteratedDifference_at_site {I : Type*} (a : MonomialExponents I)
    (x : BackgroundSpec.Point I) (d : ℕ) :
    ∀ h : ℤ,
      iteratedDifference BackgroundSpec.backgroundShift d (pathMonomial a)
          (BackgroundSpec.expandBackground x h |>.1, x.2.1,
            fun j => x.2.2 (h + j)) =
        (TaylorPathsSpec.multiplicativeDifference^[d])
          (fun z => ∏ p ∈ a.support, x.2.2 (z + p.2) p.1 ^ a p) h := by
  let point : ℤ → BackgroundSpec.Point I := fun h =>
    (ResidueSpecs.translateValue h x.1, x.2.1, fun j => x.2.2 (h + j))
  have hshift (h : ℤ) : BackgroundSpec.backgroundShift (point h) = point (h + 1) := by
    change (ResidueSpecs.translateValue 1 (ResidueSpecs.translateValue h x.1),
      x.2.1, fun j : ℤ => x.2.2 (h + (j + 1))) = point (h + 1)
    refine Prod.ext ?_ (Prod.ext rfl (funext fun j => ?_))
    · simp [point, ResidueSpecs.translateValue, ResidueSpecs.diagonalValue, add_assoc]
    · exact congrArg (fun z : ℤ => x.2.2 z)
        (show h + (j + 1) = (h + 1) + j by omega)
  change ∀ h : ℤ, iteratedDifference BackgroundSpec.backgroundShift d (pathMonomial a)
      (point h) = (TaylorPathsSpec.multiplicativeDifference^[d])
        (fun z => ∏ p ∈ a.support, x.2.2 (z + p.2) p.1 ^ a p) h
  induction d with
  | zero => intro h; rfl
  | succ d ih =>
    intro h
    rw [difference_succ, iterate_succ_apply']
    simp only [InvariantDataSpec.multiplicativeDifference, TaylorPathsSpec.multiplicativeDifference,
      hshift, ih, div_eq_mul_inv]

private theorem eventually_one_difference {I : Type*} [Countable I]
    (μ : BackgroundSpec.Law I) (a : MonomialExponents I)
    (hμ : BackgroundSpec.IsAllowedBackground μ) :
    ∃ d : ℕ, iteratedDifference BackgroundSpec.backgroundShift (d + 1) (pathMonomial a)
      =ᵐ[(μ : Measure (BackgroundSpec.Point I))] 1 := by
  obtain ⟨D, hD⟩ := TaylorPaths.allowedMonomialDifference μ hμ
  let d := a.support.sup fun p => D p.1
  refine ⟨d, ?_⟩
  filter_upwards [hD] with x hx
  have hh := hx a.support a d (fun p hp => Finset.le_sup (f := fun p => D p.1) hp) 0
  have he := iteratedDifference_at_site a x (d + 1) 0
  simpa [BackgroundSpec.expandBackground, ResidueSpecs.translateValue,
    ResidueSpecs.diagonalValue, hh] using he

private theorem countable_exp_fiber (z : Circle) :
    (Circle.exp ⁻¹' {z}).Countable := by
  refine (countable_range (fun n : ℤ => Complex.arg (z : ℂ) + n * (2 * Real.pi))).mono ?_
  intro u hu
  have he : Circle.exp u = Circle.exp (Complex.arg (z : ℂ)) :=
    (show Circle.exp u = z from hu).trans (Circle.exp_arg z).symm
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp he
  exact ⟨n, hn.symm⟩

private theorem uniformCircle_nullSingleton :
    NullSingletonClass BackgroundFourierSpec.uniformCircle := by
  constructor
  intro z
  rw [BackgroundFourierSpec.uniformCircle, Measure.map_apply Circle.exp.continuous.measurable
    (measurableSet_singleton z)]
  change (_ • volume.restrict (Ico (0 : ℝ) (2 * Real.pi))) _ = 0
  rw [Measure.smul_apply, (countable_exp_fiber z).measure_zero, smul_zero]

private def inversePowerPolynomial (D : ℕ) (b : Fin (D + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin D, Polynomial.monomial (j.val + 1)
    ((-1 : ℝ) ^ j.val * b j.succ / ((j.val + 1 : ℕ) : ℝ))

private theorem inversePowerPolynomial_coeff_zero (D : ℕ) (b : Fin (D + 1) → ℝ) :
    (inversePowerPolynomial D b).coeff 0 = 0 := by
  simp [inversePowerPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]

private theorem inversePowerPolynomial_eval (D : ℕ) (b : Fin (D + 1) → ℝ)
    (hb : b 0 = 0) (u : ℝ) :
    (inversePowerPolynomial D b).eval u⁻¹ =
      ComplexShiftLimits.Specs.combinationPhaseValue D b u := by
  simp only [inversePowerPolynomial, ComplexShiftLimits.Specs.combinationPhaseValue,
    hb, zero_mul, zero_add, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
    inv_pow]
  apply Finset.sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem countable_poly_exp_fiber (p : ℝ[X]) (hp : p.natDegree ≠ 0) (z : Circle) :
    ((fun u : ℝ => Circle.exp (p.eval u⁻¹)) ⁻¹' {z}).Countable := by
  have hf (v : ℝ) : (p.eval ⁻¹' {v}).Countable :=
    ((Filter.tendstoCofinite_iff_finite_preimage_singleton _).mp
      (p.tendstoCofinite_of_natDegree_ne_zero hp) v).countable
  have hc : (p.eval ⁻¹' (Circle.exp ⁻¹' {z})).Countable := by
    rw [← Set.iUnion_of_singleton_coe (Circle.exp ⁻¹' {z}), Set.preimage_iUnion]
    let : Countable (Circle.exp ⁻¹' {z}) := countable_exp_fiber z
    exact Set.countable_iUnion fun v => hf v
  exact hc.preimage inv_injective

private theorem nontrivial_difference_nullSingleton {I : Type*} [Countable I]
    (μ : BackgroundSpec.Law I) (a : MonomialExponents I)
    (hμ : BackgroundSpec.IsAllowedBackground μ)
    (ha : ¬ (pathMonomial (differenceExponents a)
      =ᵐ[(μ : Measure (BackgroundSpec.Point I))] 1)) :
    NullSingletonClass (Measure.map (pathMonomial (differenceExponents a))
      (μ : Measure (BackgroundSpec.Point I))) := by
  obtain ⟨N, t, hNt⟩ := hμ
  obtain ⟨D, φ, _, _, hrules⟩ := BackgroundFourier.extractRules N t μ hNt
  let e := differenceExponents a
  let m := D e
  obtain ⟨_, c, hc, hr⟩ := hrules e
  rcases hr with ⟨b, hb, hfin⟩ | ⟨_, _, hdiv⟩
  · have hcz (j : ℕ) :
        BackgroundFourierSpec.constantAngle (N (φ j)) (t (φ j)) e m = 1 := by
      simp [BackgroundFourierSpec.constantAngle, e, difference_coefficient_zero]
    have hc1 : c = 1 := by
      change Tendsto (fun j => BackgroundFourierSpec.constantAngle
        (N (φ j)) (t (φ j)) e m) atTop (𝓝 c) at hc
      rw [funext hcz] at hc
      exact tendsto_nhds_unique hc tendsto_const_nhds
    have hb0 : b 0 = 0 := by
      have h : Tendsto (fun j => BackgroundFourierSpec.coefficients
          (N (φ j)) (t (φ j)) e m 0) atTop (𝓝 (b 0)) :=
        (continuous_apply (0 : Fin (m + 1))).continuousAt.tendsto.comp hb
      have hzero : (fun j => BackgroundFourierSpec.coefficients (N (φ j)) (t (φ j)) e m 0) =
          fun _ => 0 := funext fun j => difference_coefficient_zero a (N (φ j)) (t (φ j)) m
      rw [hzero] at h
      exact tendsto_nhds_unique h tendsto_const_nhds
    let p := inversePowerPolynomial m b
    have hphase (u : ℝ) : BackgroundFourierSpec.finiteValue m c b u =
        Circle.exp (p.eval u⁻¹) := by
      simp [BackgroundFourierSpec.finiteValue, hc1, p, inversePowerPolynomial_eval, hb0]
    have hval : pathMonomial e =ᵐ[(μ : Measure (BackgroundSpec.Point I))]
        (fun x => Circle.exp (p.eval x.2.1⁻¹)) := by
      filter_upwards [hfin.1] with x hx
      exact hx.trans (hphase x.2.1)
    have hp : p.natDegree ≠ 0 := by
      intro hd
      have hp0 : p = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
        change Polynomial.C ((inversePowerPolynomial m b).coeff 0) = 0
        simp [inversePowerPolynomial_coeff_zero]
      apply ha
      filter_upwards [hval] with x hx
      simpa [hp0] using hx
    have hpos : Measure.map (fun x : BackgroundSpec.Point I => x.2.1)
        (μ : Measure (BackgroundSpec.Point I)) = ResidueSpecs.positionMeasureValue :=
      (BackgroundFourier.independentResidues μ ⟨N, t, hNt⟩).2
    have hf : Measurable (fun u : ℝ => Circle.exp (p.eval u⁻¹)) :=
      Circle.exp.continuous.measurable.comp (p.continuous.measurable.comp measurable_inv)
    change NullSingletonClass (Measure.map (pathMonomial e) _)
    rw [Measure.map_congr hval]
    let pos : BackgroundSpec.Point I → ℝ := fun x => x.2.1
    have hmeas : Measurable pos := measurable_fst.comp measurable_snd
    change NullSingletonClass (Measure.map ((fun u : ℝ => Circle.exp (p.eval u⁻¹)) ∘ pos)
      (μ : Measure (BackgroundSpec.Point I)))
    rw [← Measure.map_map hf hmeas]
    change NullSingletonClass (Measure.map (fun u : ℝ => Circle.exp (p.eval u⁻¹))
      (Measure.map (fun x : BackgroundSpec.Point I => x.2.1) (μ : Measure _)))
    rw [hpos]
    constructor
    intro z
    rw [Measure.map_apply hf (measurableSet_singleton z)]
    let : NullSingletonClass ResidueSpecs.positionMeasureValue :=
      inferInstanceAs (NullSingletonClass (volume.restrict (Icc (0 : ℝ) 1)))
    exact (countable_poly_exp_fiber p hp z).measure_zero _
  · change NullSingletonClass (Measure.map (pathMonomial e) _)
    have hlaw : Measure.map (pathMonomial e) (μ : Measure (BackgroundSpec.Point I)) =
        BackgroundFourierSpec.uniformCircle := hdiv.2
    rw [hlaw]
    exact uniformCircle_nullSingleton

theorem highestDifference : HighestDifferenceSpec.highestDifferenceStatement := by
  classical
  intro I _ μ a hμ
  let S := @BackgroundSpec.backgroundShift I
  let P := (μ : Measure (BackgroundSpec.Point I))
  let M := pathMonomial a
  change (M ∘ S =ᵐ[P] M) ∨ ∃ d : ℕ, 1 ≤ d ∧
    (iteratedDifference S d M ∘ S =ᵐ[P] iteratedDifference S d M) ∧
    NullSingletonClass (Measure.map (iteratedDifference S d M) P)
  by_cases hinv : M ∘ S =ᵐ[P] M
  · exact Or.inl hinv
  right
  have hex : ∃ d : ℕ, iteratedDifference S (d + 1) M =ᵐ[P] 1 :=
    eventually_one_difference μ a hμ
  let d := Nat.find hex
  have hd : iteratedDifference S (d + 1) M =ᵐ[P] 1 := Nat.find_spec hex
  have hdpos : 0 < d := by
    refine (Nat.find_pos hex).mpr ?_
    rwa [difference_succ, difference_eq_one_iff]
  have hdnontrivial : ¬ (iteratedDifference S d M =ᵐ[P] 1) := by
    have h := Nat.find_min hex (show d - 1 < d by omega)
    rwa [show d - 1 + 1 = d by omega] at h
  refine ⟨d, hdpos, ?_, ?_⟩
  · rwa [difference_succ, difference_eq_one_iff] at hd
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdpos)
    rw [hk] at hdnontrivial ⊢
    rw [← pathMonomial_iterate, iterate_succ_apply']
    apply nontrivial_difference_nullSingleton μ _ hμ
    change ¬ (iteratedDifference BackgroundSpec.backgroundShift k.succ (pathMonomial a)
      =ᵐ[(μ : Measure (BackgroundSpec.Point I))] 1) at hdnontrivial
    rw [← pathMonomial_iterate, iterate_succ_apply'] at hdnontrivial
    exact hdnontrivial

end

end ArithmeticShiftLaws
