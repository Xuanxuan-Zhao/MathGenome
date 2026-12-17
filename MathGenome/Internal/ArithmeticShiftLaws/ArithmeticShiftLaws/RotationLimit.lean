import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RotationLimit
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundFourier
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Model
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology BigOperators ENNReal

namespace ArithmeticShiftLaws

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BackgroundFourierSpec RotationLimitSpec
open private empiricalPoint empirical_eq_map interval_measurable continuousMonomial
  from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BackgroundFourier
open private circlePolish exp_sum from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TaylorPaths
open private uniformAngle_integral from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointTaylor

theorem rotationRowComplete : completeStatement := by
  intro N
  refine ⟨by simp [row], ?_⟩
  intro m n hm hn
  simp only [row, Nat.cast_mul]
  rw [Real.log_mul (by positivity) (by positivity), mul_add, Circle.exp_add]

private def frequency (N : ℕ → ℕ+) (j : ℕ) (_ : Unit) : ℝ := (N j : ℕ)

private def liftPath (b : BackgroundSpec.Point Unit) : ShiftLawSpec.Path Circle :=
  fun h => b.2.2 h ()

private theorem continuous_liftPath : Continuous liftPath :=
  continuous_pi fun h => (continuous_apply ()).comp
    ((continuous_apply h).comp continuous_snd.snd)

private theorem measurable_rotationPath : Measurable (fun x : ℝ × Circle => path x.1 x.2) :=
  Measurable.of_eval fun _h => measurable_snd.mul
    (Circle.exp.continuous.measurable.comp (measurable_const.div measurable_fst))

private def realization (x : ResidueSpecs.profiniteIntValue × (ℝ × Circle)) :
    BackgroundSpec.Point Unit :=
  (x.1, x.2.1, fun h _ => path x.2.1 x.2.2 h)

private theorem measurable_realization : Measurable realization :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk
    (Measurable.of_eval fun h => Measurable.of_eval fun _ =>
      (measurable_pi_apply h).comp (measurable_rotationPath.comp measurable_snd)))

private def realizationInput : ProbabilityMeasure (ResidueSpecs.profiniteIntValue × (ℝ × Circle)) :=
  ⟨ResidueSpecs.haarValue.prod parameters.toMeasure, inferInstance⟩

private def rotationBackground : BackgroundSpec.Law Unit :=
  realizationInput.map realization

private def shiftSum (a : Test Unit) (k : ℕ) : ℝ :=
  ∑ p ∈ a.support, (a p : ℝ) * (p.2 : ℝ) ^ k

private theorem coefficient_formula (N : ℕ+) (a : Test Unit) (k : Fin 3) :
    coefficients N (fun _ : Unit => ((N : ℕ) : ℝ)) a 2 k =
      ((N : ℕ) : ℝ) / ((N : ℕ) : ℝ) ^ k.val * shiftSum a k.val := by
  unfold coefficients TaylorPathsSpec.frequencyCoefficient shiftSum
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  ring

private theorem finiteBound (N : ℕ → ℕ+) (a : Test Unit) :
    FiniteFrequencyBound N (frequency N) a 2 := by
  refine ⟨1, 1, le_rfl, by norm_num, zero_le_one, .of_forall ?_⟩
  intro j p hp
  simp [frequency, abs_of_nonneg (show (0 : ℝ) ≤ (N j : ℕ) by positivity)]

private theorem finite_coefficients (N : ℕ → ℕ+) (a : Test Unit)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (ha : shiftSum a 0 = 0) :
    Tendsto (fun j => coefficients (N j) (frequency N j) a 2) atTop
      (𝓝 ![0, shiftSum a 1, 0]) := by
  have hreal : Tendsto (fun j => ((N j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  apply tendsto_pi_nhds.mpr
  intro k
  change Tendsto (fun j => coefficients (N j) (frequency N j) a 2 k) atTop _
  have he (j : ℕ) : coefficients (N j) (frequency N j) a 2 k =
      ((N j : ℕ) : ℝ) / ((N j : ℕ) : ℝ) ^ k.val * shiftSum a k.val :=
    coefficient_formula (N j) a k
  simp only [he]
  have hn (j : ℕ) : ((N j : ℕ) : ℝ) ≠ 0 := by positivity
  fin_cases k
  · simp [ha]
  · simp [hn]
  · have he (x : ℝ) (hx : x ≠ 0) : x / x ^ 2 = x⁻¹ := by field_simp
    simp only [he _ (hn _)]
    simpa using (tendsto_inv_atTop_zero.comp hreal).mul_const (shiftSum a 2)

private theorem divergent_coefficients (N : ℕ → ℕ+) (a : Test Unit)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (ha : shiftSum a 0 ≠ 0) :
    Tendsto (fun j => ‖coefficients (N j) (frequency N j) a 2‖) atTop atTop := by
  have hreal : Tendsto (fun j => ((N j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hpos := abs_pos.mpr ha
  apply tendsto_atTop.mpr
  intro r
  filter_upwards [(tendsto_atTop.mp hreal) (r / |shiftSum a 0|)] with j hj
  refine (div_le_iff₀ hpos |>.mp hj).trans ?_
  have h := norm_le_pi_norm (coefficients (N j) (frequency N j) a 2) (0 : Fin 3)
  have he : coefficients (N j) (frequency N j) a 2 0 = (N j : ℕ) * shiftSum a 0 := by
    change coefficients (N j) (fun _ : Unit => ((N j : ℕ) : ℝ)) a 2 0 = _
    simpa using coefficient_formula (N j) a 0
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N j : ℕ))] at h
  exact h

private theorem finite_value (a : Test Unit) (u : ℝ) :
    finiteValue 2 1 ![0, shiftSum a 1, 0] u = Circle.exp (shiftSum a 1 / u) := by
  simp [finiteValue, ComplexShiftLimits.Specs.combinationPhaseValue, Fin.sum_univ_two]

private theorem monomial_path (a : Test Unit) (u : ℝ) (w : Circle) :
    monomial a (fun h _ => path u w h) =
      w ^ (∑ p ∈ a.support, a p) * Circle.exp (shiftSum a 1 / u) := by
  unfold monomial path
  simp_rw [mul_zpow, Finset.prod_mul_distrib]
  have hw (s : Finset (Unit × ℤ)) : (∏ p ∈ s, w ^ a p) = w ^ (∑ p ∈ s, a p) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s hp ih => rw [Finset.prod_insert hp, Finset.sum_insert hp, ih, zpow_add]
  rw [hw]
  simp_rw [← Circle.exp_intCast_mul]
  rw [← exp_sum]
  congr 2
  rw [shiftSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  simp [mul_div_assoc]

private theorem angle_moment (k : ℤ) :
    (∫ w : Circle, ((w ^ k : Circle) : ℂ) ∂uniformCircle) = if k = 0 then 1 else 0 := by
  have hg : Continuous fun w : Circle => ((w ^ k : Circle) : ℂ) :=
    continuous_subtype_val.comp ((continuous_id : Continuous (id : Circle → Circle)).zpow k)
  unfold uniformCircle
  rw [integral_map Circle.exp.continuous.measurable.aemeasurable hg.aestronglyMeasurable]
  split_ifs with hk
  · simp [hk]
  · exact uniformAngle_integral k hk

private theorem realization_moment (a : Test Unit) (q : ℕ) [NeZero q]
    (r : ZMod q) (l v : ℝ) :
    restrictedMoment rotationBackground a 1 q r l v =
      (q : ℂ)⁻¹ *
        (∫ u in Ioc l v, (Circle.exp (shiftSum a 1 / u) : ℂ)
          ∂ResidueSpecs.positionMeasureValue) *
        (if shiftSum a 0 = 0 then 1 else 0) := by
  classical
  let A := {z | ResidueSpecs.residueValue q z = r}
  have hA : MeasurableSet A :=
    (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber q r).1.measurableSet
  let R := Ioc l v
  let f (u : ℝ) : ℂ := Circle.exp (shiftSum a 1 / u)
  let k : ℤ := ∑ p ∈ a.support, a p
  let g (w : Circle) : ℂ := (w ^ k : Circle)
  let : IsProbabilityMeasure ResidueSpecs.positionMeasureValue :=
    ⟨by simp [ResidueSpecs.positionMeasureValue]⟩
  let : IsProbabilityMeasure uniformCircle := by
    unfold uniformCircle
    exact ⟨by rw [Measure.map_apply Circle.exp.continuous.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩
  have hk : shiftSum a 0 = (k : ℝ) := by simp [k, shiftSum]
  unfold restrictedMoment rotationBackground
  simp only [zpow_one, ProbabilityMeasure.toMeasure_map]
  have hf : Continuous (fun x : BackgroundSpec.Point Unit => (monomial a x.2.2 : ℂ)) :=
    continuous_subtype_val.comp ((continuousMonomial a).comp continuous_snd.snd)
  rw [setIntegral_map (μ := realizationInput.toMeasure) (interval_measurable q r l v)
    hf.aestronglyMeasurable measurable_realization.aemeasurable]
  have hpre : realization ⁻¹' residueInterval q r l v = A ×ˢ (R ×ˢ (univ : Set Circle)) := by
    ext x
    simp [realization, residueInterval, A, R]
  rw [hpre]
  change (∫ x in A ×ˢ (R ×ˢ (univ : Set Circle)),
    (monomial a (fun h _ => path x.2.1 x.2.2 h) : ℂ)
    ∂(ResidueSpecs.haarValue.prod (ResidueSpecs.positionMeasureValue.prod uniformCircle))) = _
  simp_rw [monomial_path, Circle.coe_mul]
  rw [show (fun x : ResidueSpecs.profiniteIntValue × (ℝ × Circle) => g x.2.2 * f x.2.1) =
      fun x => (1 : ℂ) * (f x.2.1 * g x.2.2) by
        funext x
        rw [one_mul, mul_comm]]
  rw [setIntegral_prod_mul (μ := ResidueSpecs.haarValue)
      (ν := ResidueSpecs.positionMeasureValue.prod uniformCircle)
      (fun _ => (1 : ℂ)) (fun y : ℝ × Circle => f y.1 * g y.2) A (R ×ˢ univ),
    setIntegral_prod_mul (μ := ResidueSpecs.positionMeasureValue) (ν := uniformCircle) f g R univ,
    integral_const, measureReal_restrict_apply_univ,
    measureReal_def, (ResidueLimits.uniformResidues.2.2 _).mp rfl q r,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_natCast, mul_one, setIntegral_univ, angle_moment]
  simp [hk, f, R]

private theorem identifies_background (N : ℕ → ℕ+) (μ : BackgroundSpec.Law Unit)
    (h : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (frequency N j)) μ) :
    μ = rotationBackground := by
  classical
  apply BackgroundFourier.determinesLaw μ rotationBackground
  intro a q _ r l v
  rw [realization_moment]
  by_cases ha : shiftSum a 0 = 0
  · have hc : Tendsto (fun j => constantAngle (N j) (frequency N j) a 2) atTop (𝓝 1) := by
      have he (j : ℕ) : coefficients (N j) (frequency N j) a 2 0 = 0 := by
        change coefficients (N j) (fun _ : Unit => ((N j : ℕ) : ℝ)) a 2 0 = _
        simpa [ha] using coefficient_formula (N j) a 0
      simp [constantAngle, he]
    have hf := BackgroundFourier.finiteLimit N (frequency N) μ a 2 1 ![0, shiftSum a 1, 0]
      h (finiteBound N a) hc (finite_coefficients N a h.1 ha)
    simpa only [zpow_one, finite_value, ha, ite_true, mul_one] using hf.2 1 q r l v
  · have hd := BackgroundFourier.divergentLimit N (frequency N) μ a 2 h
      (finiteBound N a) (divergent_coefficients N a h.1 ha)
    simpa [ha] using hd.1 1 one_ne_zero q r l v

private theorem background_tight (N : ℕ → ℕ+) :
    ExtractSpec.TightLaws (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (frequency N j)) := by
  rw [ExtractSpec.TightLaws, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let K : Set (BackgroundSpec.Point Unit) := univ ×ˢ (Icc 0 1 ×ˢ univ)
  refine ⟨K, isCompact_univ.prod (isCompact_Icc.prod isCompact_univ), ?_⟩
  rintro _ ⟨j, rfl⟩
  have hK : MeasurableSet Kᶜ :=
    (MeasurableSet.univ.prod (measurableSet_Icc.prod MeasurableSet.univ)).compl
  change (BackgroundSpec.backgroundEmpiricalLaw (N j) (frequency N j)).toMeasure Kᶜ ≤ ε
  rw [empirical_eq_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_of_countable _) hK]
  change ProbabilityTheory.uniformOn (Icc 1 (N j : ℕ)) (_ ⁻¹' Kᶜ) ≤ ε
  suffices hz : Icc 1 (N j : ℕ) ∩ empiricalPoint (N j) (frequency N j) ⁻¹' Kᶜ = ∅ by
    rw [(ProbabilityTheory.uniformOn_eq_zero_iff (finite_Icc _ _)).mpr hz]
    exact bot_le
  apply eq_empty_iff_forall_notMem.mpr
  intro n hn
  apply hn.2
  have hN : (0 : ℝ) < (N j : ℕ) := by positivity
  exact ⟨mem_univ _, ⟨by
    exact ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_one hN).mpr (by exact_mod_cast hn.1.2)⟩, mem_univ _⟩⟩

private theorem background_convergence (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    Tendsto (fun j => BackgroundSpec.backgroundEmpiricalLaw (N j) (frequency N j))
      atTop (𝓝 rotationBackground) := by
  let : PolishSpace Circle := circlePolish
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms, μ, hms, hμ⟩ := Extract.probabilitySubsequence
    (fun j => BackgroundSpec.backgroundEmpiricalLaw ((N ∘ ns) j) (frequency (N ∘ ns) j))
    (background_tight (N ∘ ns))
  have he := identifies_background (N ∘ ns ∘ ms) μ ⟨(hN.comp hns).comp hms.tendsto_atTop, hμ⟩
  exact ⟨ms, he ▸ hμ⟩

private theorem allowed_background (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    BackgroundSpec.IsAllowedBackground rotationBackground := by
  refine ⟨N, frequency N, fun _ => ⟨1, le_rfl, ?_⟩, hN, background_convergence N hN⟩
  intro j
  simp [frequency, abs_of_nonneg (show (0 : ℝ) ≤ (N j : ℕ) by positivity)]

private theorem map_map_probability {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : ProbabilityMeasure A) {f : A → B} {g : B → C}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

private theorem realization_marginal : rotationBackground.map liftPath = law := by
  rw [rotationBackground, map_map_probability _ measurable_realization continuous_liftPath.measurable]
  have hm : realizationInput.map Prod.snd = parameters := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map Prod.snd (ResidueSpecs.haarValue.prod parameters.toMeasure) = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [law, ← hm, map_map_probability _ measurable_snd measurable_rotationPath]
  rfl

private theorem empirical_marginal (N : ℕ+) :
    (BackgroundSpec.backgroundEmpiricalLaw N (fun _ : Unit => (N : ℕ))).map liftPath =
      ShiftLawSpec.ordinaryEmpiricalLaw 1 (row N) N := by
  rw [empirical_eq_map, map_map_probability _ (measurable_of_countable _) continuous_liftPath.measurable]
  congr 1
  funext n h
  change BackgroundSpec.frequencyPhase (N : ℕ) ((n : ℤ) + h) =
    CoreSpec.signedExtension 1 (row N) ((n : ℤ) + h)
  generalize (n : ℤ) + h = z
  by_cases hz : 0 < z
  · have hcast : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hz.le)
    simp [BackgroundSpec.frequencyPhase, CoreSpec.signedExtension, row, hz, hcast]
  · simp [BackgroundSpec.frequencyPhase, CoreSpec.signedExtension, hz]

theorem rotationConvergence : convergenceStatement := by
  let : PolishSpace Circle := circlePolish
  intro N default hN
  apply (ComplexShiftLimits.ShiftLaws.nonpositiveConvention
    (fun j => CoreSpec.signedExtension 1 (row (N j)))
    (fun j => CoreSpec.signedExtension default (row (N j))) N law
    (fun j z hz => by simp [CoreSpec.signedExtension, hz])).mp
  refine ⟨hN, ?_⟩
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (background_convergence N hN) continuous_liftPath
  change Tendsto (fun j => ShiftLawSpec.ordinaryEmpiricalLaw 1 (row (N j)) (N j)) atTop (𝓝 law)
  rw [realization_marginal] at ht
  apply ht.congr
  intro j
  exact empirical_marginal (N j)

private def pointLaw {E : Type*} [MeasurableSpace E] (x : E) : ProbabilityMeasure E :=
  ⟨Measure.dirac x, inferInstance⟩

private theorem measurable_pointLaw {E : Type*} [MeasurableSpace E] :
    Measurable (pointLaw (E := E)) := by
  apply (measurableKernelIff (B := E) (E := E) pointLaw).mpr
  intro s hs
  change Measurable (fun x : E => Measure.dirac x s)
  simp only [Measure.dirac_apply' _ hs]
  exact measurable_const.indicator hs

private theorem product_pointLaw (J : Finset ℤ) (x : J → Circle) :
    Measure.pi (fun i => Measure.dirac (x i)) = Measure.dirac x := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [Measure.dirac_apply' _ (hs _)]
  by_cases hx : ∀ i, x i ∈ s i
  · simp [hx]
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hz : (∏ i, (s i).indicator (1 : Circle → ℝ≥0∞) (x i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
    rw [hz, indicator_of_notMem (fun hx => hi (mem_univ_pi.mp hx i))]

private def rotationKernel (b : BackgroundSpec.Site Unit) : ProbabilityMeasure Circle :=
  pointLaw (b.2.2 ())

private def rotationGraph (b : BackgroundSpec.Point Unit) :
    BackgroundSpec.Point Unit × ShiftLawSpec.Path Circle := (b, liftPath b)

private theorem measurable_rotationGraph : Measurable rotationGraph :=
  measurable_id.prodMk continuous_liftPath.measurable

private def rotationJoint : ModelSpec.JointLaw Unit Circle :=
  rotationBackground.map rotationGraph

private theorem sampling_rotation :
    ModelSpec.hasSamplingProducts rotationJoint (ModelSpec.siteLaws rotationKernel) := by
  classical
  intro J
  let B := BackgroundSpec.Point Unit
  let Ω := B × ShiftLawSpec.Path Circle
  let P : Measure Ω := rotationJoint
  let X (b : B) : J → Circle := fun h => liftPath b h
  let Y (x : Ω) : J → Circle := fun h => x.2 h
  have hX : Measurable X :=
    Measurable.of_eval fun h => (measurable_pi_apply (h : ℤ)).comp continuous_liftPath.measurable
  have hY : @Measurable Ω (J → Circle) Prod.instMeasurableSpace MeasurableSpace.pi Y :=
    Measurable.of_eval fun h => (measurable_pi_apply (h : ℤ)).comp measurable_snd
  have hK : ComplexShiftLimits.EntropySpec.finiteKernelProduct
      (ModelSpec.siteLaws rotationKernel ∘ (Prod.fst : Ω → B)) J = fun x => pointLaw (X x.1) := by
    funext x
    apply ProbabilityMeasure.toMeasure_injective
    exact product_pointLaw J (X x.1)
  change ComplexShiftLimits.EntropySpec.IsConditionalLaw P
    (ComplexShiftLimits.EntropySpec.completedField P
      (MeasurableSpace.comap (Prod.fst : Ω → B) inferInstance)) Y _
  rw [hK]
  constructor
  · exact (measurable_pointLaw.comp (hX.comp (comap_measurable Prod.fst))).mono
      le_eventuallyMeasurableSpace le_rfl
  · intro s hs t ht
    change (∫⁻ x in t, Measure.dirac (X x.1) s ∂P.completion) = _
    have he : ∀ᵐ x ∂P, X x.1 = Y x := by
      change ∀ᵐ x ∂rotationJoint.toMeasure, _
      rw [rotationJoint, ProbabilityMeasure.toMeasure_map]
      exact (ae_map_iff measurable_rotationGraph.aemeasurable
        (measurableSet_eq_fun (hX.comp measurable_fst) hY)).mpr
          (ae_of_all _ (fun _ => rfl))
    let C := NullMeasurableSpace Ω P
    have he' : ∀ᵐ x : C ∂P.completion, X x.1 = Y x := he
    have hi : (fun x : C => Measure.dirac (X x.1) s) =ᵐ[P.completion.restrict t]
        (fun x : C => Measure.dirac (Y x) s) :=
      (ae_restrict_of_ae he').mono (fun x hx => congrArg (fun y => Measure.dirac y s) hx)
    rw [lintegral_congr_ae hi]
    simp only [Measure.dirac_apply' _ hs]
    change (∫⁻ x : C in t, (Y ⁻¹' s).indicator (fun _ => 1) x ∂P.completion) = _
    have hYs : @MeasurableSet C inferInstance (Y ⁻¹' s) :=
      (hY hs).nullMeasurableSet
    rw [lintegral_indicator hYs, setLIntegral_one, Measure.restrict_apply hYs, inter_comm]

theorem rotationModelLaw : modelStatement := by
  let N (j : ℕ) : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩
  have hN : Tendsto (fun j => (N j : ℕ)) atTop atTop := by
    change Tendsto (fun j : ℕ => j + 1) atTop atTop
    exact tendsto_add_atTop_nat 1
  refine ⟨Unit, inferInstance, rotationBackground, rotationKernel, rotationJoint,
    ⟨allowed_background N hN, measurable_pointLaw.comp ((measurable_pi_apply ()).comp measurable_snd.snd), ?_, sampling_rotation⟩, ?_⟩
  · rw [rotationJoint, map_map_probability _ measurable_rotationGraph measurable_fst]
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    exact Measure.map_id
  · rw [ModelSpec.observationLaw, rotationJoint,
      map_map_probability _ measurable_rotationGraph measurable_snd]
    exact realization_marginal

end

end ArithmeticShiftLaws
