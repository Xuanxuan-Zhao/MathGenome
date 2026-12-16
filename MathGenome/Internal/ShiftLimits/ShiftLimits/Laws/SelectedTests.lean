import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.FiniteFourier
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.SelectedTests
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApApproximation
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory Filter
open scoped BigOperators ENNReal

namespace ShiftLimits

noncomputable section

open SelectedTestsSpec (Ω past)

local notation "selectedCylinder" => SelectedTestsSpec.cylinder

abbrev selectedProjection := SelectedTestsSpec.projection
abbrev selectedField := SelectedTestsSpec.field
abbrev pastWord := SelectedTestsSpec.pastWord

theorem measurable_selectedProjection (S : Set ℤ) : Measurable (selectedProjection S) :=
  Measurable.of_eval fun i => measurable_pi_apply (i : ℤ)

theorem selectedField_le (S : Set ℤ) :
    selectedField S ≤ (inferInstance : MeasurableSpace Ω) :=
  (measurable_selectedProjection S).comap_le

private theorem measurable_cylinder_selected {S : Set ℤ} (H : Finset S) :
    Measurable[selectedField S] (selectedCylinder H) := by
  exact (Measurable.of_eval fun i : H => measurable_pi_apply (i : S)).comp
    (comap_measurable (selectedProjection S))

theorem selected_factorization : SelectedTestsSpec.factorizationStatement := by
  intro μ S f hf
  obtain ⟨g, hg, heq⟩ := hf.stronglyMeasurable_mk.measurable.exists_eq_measurable_comp
    (f := selectedProjection S)
  exact ⟨g, hg, hf.ae_eq_mk.trans (EventuallyEq.of_eq heq)⟩

theorem selected_trimmedMeasurability : SelectedTestsSpec.trimmedMeasurabilityStatement := by
  intro μ S f hS hf
  let : MeasurableSpace Ω := selectedField S
  have h := hf.aemeasurable.aestronglyMeasurable
  exact ⟨h.mk f, h.stronglyMeasurable_mk, ae_eq_of_ae_eq_trim h.ae_eq_mk⟩

private theorem exists_cylinder_approx_unbounded (μ : ProcessLaw Circle) (S : Set ℤ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) {f : Ω → ℂ}
    (hf : AEStronglyMeasurable[selectedField S] f (μ : Measure Ω))
    (hfp : MemLp f p (μ : Measure Ω)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (H : Finset S) (g : C(H → Circle, ℂ)),
      eLpNorm (g ∘ selectedCylinder H - f) p (μ : Measure Ω) < ε := by
  obtain ⟨v, hv, hvf⟩ := selected_factorization μ S f hf
  let ν := (μ : Measure Ω).map (selectedProjection S)
  have hm := measurable_selectedProjection S
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hvp : MemLp v p ν :=
    (memLp_map_measure_iff hv.aestronglyMeasurable hm.aemeasurable).2
      ((memLp_congr_ae hvf).1 hfp)
  have hd := OrdinaryV89.ApApproximation.cylinderLpDensity
    (ι := S) (𝕜 := ℂ) (X := fun _ => Circle) ν p hp
  obtain ⟨u, hnear, hu⟩ := EMetric.dense_iff.mp hd (hvp.toLp v) ε hε
  obtain ⟨H, g, heq⟩ := hu
  change edist u (hvp.toLp v) < ε at hnear
  rw [← heq] at hnear
  let G := g.comp (⟨H.restrict, continuous_pi fun i => continuous_apply (i : S)⟩ :
    C((S → Circle), (H → Circle)))
  have hG : Measurable G := G.continuous.measurable
  refine ⟨H, g, ?_⟩
  rw [Lp.edist_def, eLpNorm_congr_ae
    ((ContinuousMap.coeFn_toLp (𝕜 := ℝ) ν G).sub (MemLp.coeFn_toLp hvp))] at hnear
  rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub hvf)]
  rwa [eLpNorm_map_measure (hG.sub hv).aestronglyMeasurable hm.aemeasurable] at hnear

private def unitClip : C(ℂ, ℂ) :=
  ⟨fun z => (max 1 ‖z‖)⁻¹ • z,
    (continuous_const.max continuous_norm).inv₀
      (fun _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) |>.smul continuous_id⟩

private theorem norm_unitClip_le (z : ℂ) : ‖unitClip z‖ ≤ 1 := by
  have h : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
  change ‖(max 1 ‖z‖)⁻¹ • z‖ ≤ 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h.le), inv_mul_eq_div]
  exact (div_le_one h).2 (le_max_right _ _)

private theorem norm_unitClip_sub_le (z w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖unitClip z - w‖ ≤ 2 * ‖z - w‖ := by
  change ‖(max 1 ‖z‖)⁻¹ • z - w‖ ≤ 2 * ‖z - w‖
  by_cases hz : ‖z‖ ≤ 1
  · rw [max_eq_left hz, inv_one, one_smul]
    linarith [norm_nonneg (z - w)]
  rw [max_eq_right (le_of_lt (lt_of_not_ge hz))]
  have hpos : 0 < ‖z‖ := zero_lt_one.trans (lt_of_not_ge hz)
  have hd : ‖‖z‖⁻¹ • z - z‖ = ‖z‖ - 1 := by
    rw [show ‖z‖⁻¹ • z - z = (‖z‖⁻¹ - 1) • z by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr ((inv_le_one₀ hpos).2 (le_of_lt (lt_of_not_ge hz))))]
    rw [neg_sub, sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
  calc
    _ ≤ ‖‖z‖⁻¹ • z - z‖ + ‖z - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by rw [hd]; linarith [norm_sub_norm_le z w]

private theorem exists_real_tolerance {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (2 * δ) < ε := by
  obtain ⟨η, hη, hηε⟩ := exists_between hε
  have ht : η ≠ ∞ := ne_of_lt (hηε.trans_le le_top)
  refine ⟨η.toReal / 2, half_pos (ENNReal.toReal_pos hη.ne' ht), ?_⟩
  rwa [mul_comm (2 : ℝ), div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_toReal ht]

theorem exists_selected_continuous_approx : SelectedTestsSpec.continuousApproximationStatement := by
  classical
  intro μ S p f ε hp hpt hε hf hfp
  let : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_real_tolerance hε
  obtain ⟨H, g, hg⟩ := exists_cylinder_approx_unbounded μ S hpt hf hfp
    (ENNReal.ofReal_pos.mpr hδ)
  by_cases hb : ∀ᵐ x ∂(μ : Measure Ω), ‖f x‖ ≤ 1
  · refine ⟨H, unitClip.comp g, by simp, fun _ => (ContinuousMap.norm_le _ zero_le_one).2
      (fun x => norm_unitClip_le (g x)), ?_⟩
    have hm := (measurable_cylinder_selected H).mono (selectedField_le S) le_rfl
    have hmeas : AEStronglyMeasurable ((unitClip.comp g) ∘ selectedCylinder H - f) (μ : Measure Ω) :=
      (((unitClip.comp g).continuous.measurable.comp hm).aestronglyMeasurable).sub
        hfp.aestronglyMeasurable
    have hc := eLpNorm_mono_ae (p := p) hmeas
      (g := (2 : ℝ) • (g ∘ selectedCylinder H - f)) (hb.mono fun x hx => by
        simpa [Pi.smul_apply, norm_smul] using norm_unitClip_sub_le (g (selectedCylinder H x)) (f x) hx)
    refine hc.trans_lt ?_
    rw [eLpNorm_const_smul, show ‖(2 : ℝ)‖ₑ = ENNReal.ofReal 2 by rw [Real.enorm_eq_ofReal (by norm_num)]]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hδε
    exact (ENNReal.mul_lt_mul_right (by norm_num : ENNReal.ofReal 2 ≠ 0)
      ENNReal.ofReal_ne_top hg).trans hδε
  · exact ⟨H, g, by simp, fun h => (hb h).elim, hg.trans_le
      ((ENNReal.ofReal_le_ofReal (by linarith : δ ≤ 2 * δ)).trans hδε.le)⟩

theorem exists_selected_polynomial_approx : SelectedTestsSpec.polynomialApproximationStatement := by
  intro μ S p f ε hp hpt hε hf hfp
  obtain ⟨δ, hδ, hδε⟩ := exists_real_tolerance hε
  obtain ⟨H, g, _, hgb, hg⟩ := exists_selected_continuous_approx μ S p f
    (ENNReal.ofReal δ) hp hpt (ENNReal.ofReal_pos.mpr hδ) hf hfp
  obtain ⟨q, hq, hqb, hqg⟩ := exists_trigonometricPolynomial_approx g ‖g‖ δ le_rfl hδ
  refine ⟨H, q, fun _ => hq, fun h => hqb.trans (hgb h), ?_⟩
  have hm := (measurable_cylinder_selected H).mono (selectedField_le S) le_rfl
  have hqm : AEStronglyMeasurable (q ∘ selectedCylinder H - g ∘ selectedCylinder H) (μ : Measure Ω) :=
    (((q - g).continuous.measurable).comp hm).aestronglyMeasurable
  have hLp := eLpNorm_le_of_ae_bound (p := p) hqm (C := δ)
    (Eventually.of_forall fun x => ((q - g).norm_coe_le_norm (selectedCylinder H x)).trans hqg.le)
  calc
    _ = eLpNorm ((q ∘ selectedCylinder H - g ∘ selectedCylinder H) + (g ∘ selectedCylinder H - f))
        p (μ : Measure Ω) := by congr 1; abel
    _ ≤ eLpNorm (q ∘ selectedCylinder H - g ∘ selectedCylinder H) p (μ : Measure Ω) +
        eLpNorm (g ∘ selectedCylinder H - f) p (μ : Measure Ω) :=
      eLpNorm_add_le hp
    _ ≤ ENNReal.ofReal (2 * δ) := by
      rw [two_mul, ENNReal.ofReal_add hδ.le hδ.le]
      exact add_le_add (by simpa [measure_univ] using hLp) hg.le
    _ < ε := hδε

theorem past_cylinder_containment : SelectedTestsSpec.pastContainmentStatement := by
  classical
  intro H
  induction H using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | @insert i H _ ih =>
    obtain ⟨m, hm, hH⟩ := ih
    refine ⟨max m (Int.toNat (-i.val)), hm.trans (le_max_left _ _), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with hji | hj
    · subst j
      have hi : (i : ℤ) < 0 := i.property
      have hmax := Nat.le_max_right m (Int.toNat (-i.val))
      omega
    · have hj' := hH j hj
      have hmax := Nat.le_max_left m (Int.toNat (-i.val))
      omega

theorem exists_pastWord_continuous_approx : SelectedTestsSpec.pastApproximationStatement := by
  intro μ p f ε hp hpt hε hf hfp
  obtain ⟨H, g, _, hb, hg⟩ := exists_selected_continuous_approx μ past p f ε hp hpt hε hf hfp
  obtain ⟨m, hm, hH⟩ := past_cylinder_containment H
  let j (i : H) : Fin m := ⟨Int.toNat (i.val.val + (m : ℤ)), by
    have hi := hH i.val i.property
    omega⟩
  let T : C((Fin m → Circle), (H → Circle)) :=
    ⟨fun z i => z (j i), continuous_pi fun i => continuous_apply (j i)⟩
  refine ⟨m, g.comp T, hm, fun h => (ContinuousMap.norm_le _ zero_le_one).2 fun x =>
    (g.norm_coe_le_norm (T x)).trans (hb h), ?_⟩
  have heq : (g.comp T) ∘ pastWord m = g ∘ selectedCylinder H := by
    funext x
    apply congrArg g
    funext i
    change x (-(m : ℤ) + (Int.toNat (i.val.val + (m : ℤ)) : ℤ)) = x i.val.val
    congr 1
    have hi := hH i.val i.property
    omega
  rwa [heq]

private def cylinderIntegral {ν : Measure Ω} {f : Ω → ℂ} (hf : Integrable f ν)
    {S : Set ℤ} (H : Finset S) : C(H → Circle, ℂ) →ₗ[ℂ] ℂ where
  toFun g := ∫ x, f x * g (selectedCylinder H x) ∂ν
  map_add' g h := by
    simp only [ContinuousMap.add_apply, mul_add]
    apply integral_add
    all_goals
      apply hf.mul_bdd
      · exact (ContinuousMap.continuous _ |>.measurable.comp
          ((measurable_cylinder_selected H).mono (selectedField_le S) le_rfl)).aestronglyMeasurable
      · exact Eventually.of_forall fun x => ContinuousMap.norm_coe_le_norm _ (selectedCylinder H x)
  map_smul' c g := by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp only [mul_left_comm (f _), integral_const_mul]

theorem selected_condExp_ae_eq_zero_iff : SelectedTestsSpec.annihilationStatement := by
  intro μ S f hfm hb
  let ν : Measure Ω := μ
  have hm := selectedField_le S
  obtain ⟨R, hR⟩ := hb
  let K := max 1 R
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hfK : ∀ᵐ x ∂ν, ‖f x‖ ≤ K := hR.mono fun _ hx => hx.trans (le_max_right _ _)
  have hf : Integrable f ν := Integrable.of_bound hfm.aestronglyMeasurable K hfK
  change ν[f | selectedField S] =ᵐ[ν] 0 ↔ _
  constructor
  · intro hz H a
    let g := finiteCircleMonomial a ∘ selectedCylinder H
    have hgm : Measurable[selectedField S] g :=
      (finiteCircleMonomial a).continuous.measurable.comp (measurable_cylinder_selected H)
    have hfg : Integrable (fun x => f x * g x) ν :=
      hf.mul_bdd (hgm.mono hm le_rfl).aestronglyMeasurable
        (Eventually.of_forall fun x => (finiteCircleMonomial a).norm_coe_le_norm (selectedCylinder H x))
    have he := condExp_bilin_of_aestronglyMeasurable_right
      (ContinuousLinearMap.mul ℝ ℂ) hgm.stronglyMeasurable.aestronglyMeasurable hfg hf
    have hzero : ν[fun x => f x * g x | selectedField S] =ᵐ[ν] 0 := by
      filter_upwards [he, hz] with x hx hzx
      simpa [Pi.zero_apply, hzx] using hx
    change (∫ x, f x * g x ∂ν) = 0
    rw [← integral_condExp (m := selectedField S) hm, integral_congr_ae hzero]
    simp
  · intro ha
    have hpoly (H : Finset S) (g : C(H → Circle, ℂ))
        (hg : g ∈ trigonometricPolynomials H) : (∫ x, f x * g (selectedCylinder H x) ∂ν) = 0 := by
      change g ∈ LinearMap.ker (cylinderIntegral hf H)
      apply Submodule.span_le.mpr _ hg
      rintro _ ⟨a, rfl⟩
      exact ha H a
    symm
    apply ae_eq_condExp_of_forall_setIntegral_eq hm hf
      (fun _ _ _ => (integrable_zero _ _ ν).integrableOn) _ stronglyMeasurable_zero.aestronglyMeasurable
    intro A hA _
    simp only [Pi.zero_apply, integral_zero]
    let t : Ω → ℂ := A.indicator fun _ => 1
    have htm : Measurable[selectedField S] t := measurable_const.indicator hA
    have ht : Integrable t ν := integrable_const (1 : ℂ) |>.indicator (hm _ hA)
    have htest : (∫ x, f x * t x ∂ν) = 0 := by
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      apply le_of_forall_pos_le_add
      intro ε hε
      let δ := ε / K
      have hδ : 0 < δ := div_pos hε hK
      obtain ⟨H, g, hg, _, hnear⟩ := exists_selected_polynomial_approx μ S 1 t
        (ENNReal.ofReal δ) le_rfl ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hδ)
        htm.stronglyMeasurable.aestronglyMeasurable (memLp_one_iff_integrable.mpr ht)
      have hgm := g.continuous.measurable.comp
        ((measurable_cylinder_selected H).mono hm le_rfl)
      have hfg : Integrable (fun x => f x * g (selectedCylinder H x)) ν :=
        hf.mul_bdd hgm.aestronglyMeasurable
        (Eventually.of_forall fun x => g.norm_coe_le_norm (selectedCylinder H x))
      have hft : Integrable (fun x => f x * t x) ν :=
        hf.mul_bdd (htm.mono hm le_rfl).aestronglyMeasurable (c := 1)
          (Eventually.of_forall fun x => by
            by_cases hx : x ∈ A <;> simp [t, hx])
      let d := g ∘ selectedCylinder H - t
      have hd : Integrable d ν :=
        (Integrable.of_bound hgm.aestronglyMeasurable ‖g‖
          (Eventually.of_forall fun x => g.norm_coe_le_norm (selectedCylinder H x))).sub ht
      have hnear' : (∫ x, ‖d x‖ ∂ν) < δ := by
        rw [integral_norm_eq_lintegral_enorm hd.aestronglyMeasurable]
        change eLpNorm d 1 ν < ENNReal.ofReal δ at hnear
        rw [eLpNorm_one_eq_lintegral_enorm hd.aestronglyMeasurable] at hnear
        exact (ENNReal.toReal_lt_toReal hnear.ne_top ENNReal.ofReal_ne_top).2 hnear |>.trans_eq
          (ENNReal.toReal_ofReal hδ.le)
      have he : (∫ x, f x * t x ∂ν) = -(∫ x, f x * d x ∂ν) := by
        simp only [d, Pi.sub_apply, Function.comp_apply, mul_sub]
        rw [integral_sub hfg hft, hpoly H g (hg rfl), zero_sub, neg_neg]
      rw [he, norm_neg, zero_add]
      calc
        _ ≤ ∫ x, ‖f x * d x‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ x, K * ‖d x‖ ∂ν := by
          refine integral_mono_ae ?_ (hd.norm.const_mul K) ?_
          · exact (show Integrable (fun x => f x * d x) ν by
              simp only [d, Pi.sub_apply, Function.comp_apply, mul_sub]
              exact hfg.sub hft).norm
          · filter_upwards [hfK] with x hx
            exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
        _ ≤ ε := by
          rw [integral_const_mul]
          calc
            _ ≤ K * δ := mul_le_mul_of_nonneg_left hnear'.le hK.le
            _ = ε := by dsimp [δ]; field_simp
    have hind : (fun x => f x * t x) = A.indicator f := by
      funext x
      by_cases hx : x ∈ A <;> simp [t, hx]
    rw [hind, integral_indicator (hm _ hA)] at htest
    exact htest.symm

/-- The pullback of the product field is the field generated by the individual observations. -/
theorem selectedField_eq_iSup (S : Set ℤ) :
    selectedField S =
      ⨆ i : S, MeasurableSpace.comap (fun x : Ω => x i) (inferInstance : MeasurableSpace Circle) := by
  let F (i : S) := MeasurableSpace.comap (fun x : Ω => x i)
    (inferInstance : MeasurableSpace Circle)
  change selectedField S = ⨆ i, F i
  apply le_antisymm
  · let : MeasurableSpace Ω := ⨆ i, F i
    have h : Measurable (selectedProjection S) := Measurable.of_eval fun i =>
      (comap_measurable (fun x : Ω => x (i : ℤ))).mono (le_iSup F i) le_rfl
    exact h.comap_le
  · apply iSup_le
    intro i
    exact ((measurable_pi_apply i).comp (comap_measurable (selectedProjection S))).comap_le

/-- The annihilation test written using finite subsets of the original integer index set. -/
theorem selected_condExp_ae_eq_zero_iff_circleMonomial
    (μ : ProcessLaw Circle) (S : Set ℤ) (f : Ω → ℂ)
    (hf : AEMeasurable f (μ : Measure Ω))
    (hb : ∃ R : ℝ, ∀ᵐ x ∂(μ : Measure Ω), ‖f x‖ ≤ R) :
    (μ : Measure Ω)[f | selectedField S] =ᵐ[(μ : Measure Ω)] 0 ↔
      ∀ (H : Finset ℤ), (↑H : Set ℤ) ⊆ S → ∀ a : ℤ → ℤ,
        (∫ x, f x * circleMonomial H a x ∂(μ : Measure Ω)) = 0 := by
  classical
  rw [selected_condExp_ae_eq_zero_iff μ S f hf hb]
  constructor
  · intro h H hH a
    let T := H.subtype (· ∈ S)
    have he (x : Ω) :
        finiteCircleMonomial (fun j : T => a j.val.val) (selectedCylinder T x) =
          circleMonomial H a x := by
      rw [finiteCircleMonomial_apply]
      change (∏ j : T, (x j.val.val : ℂ) ^ a j.val.val) = ∏ j ∈ H, (x j : ℂ) ^ a j
      exact (Finset.prod_coe_sort T (fun i : S => (x i : ℂ) ^ a i)).trans
        (Finset.prod_subtype_of_mem (fun i : ℤ => (x i : ℂ) ^ a i) (fun i hi => hH hi))
    simpa only [he] using h T (fun j => a j.val.val)
  · intro h T a
    let e : S ↪ ℤ := Function.Embedding.subtype (· ∈ S)
    let j : T → ℤ := fun i => e i.val
    have hj : Function.Injective j := e.injective.comp Subtype.val_injective
    let b := Function.extend j a (fun _ => 0)
    have hb' (i : T) : b (j i) = a i := hj.extend_apply a (fun _ => 0) i
    have hT : (↑(T.map e) : Set ℤ) ⊆ S := by
      intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
      exact k.property
    have he (x : Ω) :
        circleMonomial (T.map e) b x = finiteCircleMonomial a (selectedCylinder T x) := by
      rw [finiteCircleMonomial_apply]
      change (∏ i ∈ T.map e, (x i : ℂ) ^ b i) = ∏ i : T, (x (j i) : ℂ) ^ a i
      rw [Finset.prod_map]
      refine (Finset.prod_coe_sort T (fun i : S => (x (e i) : ℂ) ^ b (e i))).symm.trans ?_
      apply Finset.prod_congr rfl
      intro i _
      change (x (j i) : ℂ) ^ b (j i) = (x (j i) : ℂ) ^ a i
      rw [hb']
    simpa only [he] using h (T.map e) hT b

end
end ShiftLimits
