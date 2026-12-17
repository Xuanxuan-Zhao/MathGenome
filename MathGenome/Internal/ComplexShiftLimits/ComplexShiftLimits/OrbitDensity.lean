import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.OrbitDensity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FourierTests
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology

namespace ComplexShiftLimits.OrbitDensity

noncomputable section

open OrbitDensitySpec (haar monomial fourierTerm squaredNorm memLp_squaredNorm
  IsUnitarySpectralMeasure)
open SpectralDataSpec (circleMoment)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem haar_monomial (n : ℤ) :
    (∫ z : Circle, (z : ℂ) ^ n ∂haar) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst n
    simp
  · let c := Circle.exp (Real.pi / (n : ℝ))
    have hc : (c : ℂ) ^ n ≠ 1 := by
      rw [← Circle.coe_zpow, ne_eq, Circle.coe_eq_one]
      dsimp [c]
      rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn)]
      exact Circle.exp_pi_ne_one
    have : haar.IsMulLeftInvariant := by
      change (Measure.haarMeasure _).IsMulLeftInvariant
      infer_instance
    have h := integral_mul_left_eq_self (μ := haar) (fun z : Circle ↦ (z : ℂ) ^ n) c
    simp only [Circle.coe_mul, mul_zpow, integral_const_mul] at h
    have hz : ((c : ℂ) ^ n - 1) * (∫ z : Circle, (z : ℂ) ^ n ∂haar) = 0 := by
      rw [sub_mul, one_mul, h, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hc)

private theorem coe_fourierTerm (j : ℤ) (v : H) :
    fourierTerm j v =ᵐ[haar] fun z => (z : ℂ) ^ j • v :=
  ContinuousMap.coeFn_toLp _ _

private theorem inner_fourierTerm (i j : ℤ) (x y : H) :
    inner ℂ (fourierTerm i x) (fourierTerm j y) =
      if i = j then inner ℂ x y else 0 := by
  have hz (z : Circle) : conj ((z : ℂ) ^ i) = (z : ℂ) ^ (-i) := by
    calc
      conj ((z : ℂ) ^ i) = (↑((z ^ i)⁻¹) : ℂ) :=
        (Circle.coe_inv_eq_conj (z ^ i)).symm
      _ = (z : ℂ) ^ (-i) := by rw [← zpow_neg, Circle.coe_zpow]
  rw [L2.inner_def]
  calc
    _ = ∫ z : Circle, (z : ℂ) ^ (j - i) * inner ℂ x y ∂haar := by
      apply integral_congr_ae
      filter_upwards [coe_fourierTerm i x, coe_fourierTerm j y] with z hi hj
      rw [hi, hj, inner_smul_left, inner_smul_right, hz, ← mul_assoc,
        ← zpow_add₀ (Circle.coe_ne_zero z)]
      congr 2
      omega
    _ = _ := by
      rw [integral_mul_const, haar_monomial]
      by_cases h : i = j
      · subst j
        simp
      · have hji : j - i ≠ 0 := by omega
        simp [h, hji]

private def fourierEmbedding (j : ℤ) : H →ₗᵢ[ℂ] Lp H 2 haar where
  toFun := fourierTerm j
  map_add' x y := by
    apply Lp.ext
    filter_upwards [coe_fourierTerm j (x + y), coe_fourierTerm j x, coe_fourierTerm j y,
      Lp.coeFn_add (fourierTerm j x) (fourierTerm j y)] with z hxy hx hy hsum
    change (fourierTerm j (x + y)) z = (fourierTerm j x + fourierTerm j y) z
    rw [hxy, hsum]
    change (z : ℂ) ^ j • (x + y) = fourierTerm j x z + fourierTerm j y z
    rw [hx, hy, smul_add]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [coe_fourierTerm j (c • x), coe_fourierTerm j x,
      Lp.coeFn_smul c (fourierTerm j x)] with z hcx hx hs
    change fourierTerm j (c • x) z = (c • fourierTerm j x) z
    rw [hcx, hs]
    change (z : ℂ) ^ j • c • x = c • fourierTerm j x z
    rw [hx, smul_comm]
  norm_map' x := by
    change ‖fourierTerm j x‖ = ‖x‖
    have h : ‖fourierTerm j x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_fourierTerm, ite_eq_left rfl,
        ← norm_sq_eq_re_inner (𝕜 := ℂ)]
    nlinarith [norm_nonneg (fourierTerm j x), norm_nonneg x]

private theorem continuous_squaredNorm : Continuous (squaredNorm (H := H)) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let B := (innerSL ℝ (E := H)).holderL haar 2 2 1
  have h : squaredNorm (H := H) = fun g => B g g := by
    funext g
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_squaredNorm g),
      (innerSL ℝ (E := H)).coeFn_holder (r := 1) g g] with z hs hb
    rw [show squaredNorm g z = ‖g z‖ ^ 2 from hs]
    exact (hb.trans (real_inner_self_eq_norm_sq (g z))).symm
  rw [h]
  exact B.continuous₂.comp (continuous_id.prodMk continuous_id)

private def monomialBounded (n : ℤ) : Lp ℂ ∞ haar := ContinuousMap.toLp ∞ haar ℂ (monomial n)

private def modulate (n : ℤ) : Lp H 2 haar →L[ℂ] Lp H 2 haar :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E := H)).holderL haar ∞ 2 2 (monomialBounded n)

private theorem coe_modulate (n : ℤ) (g : Lp H 2 haar) :
    modulate n g =ᵐ[haar] fun z => (z : ℂ) ^ n • g z := by
  filter_upwards [(ContinuousLinearMap.lsmul ℂ ℂ (E := H)).coeFn_holder (r := 2)
    (monomialBounded n) g, ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := ∞) haar (monomial n)] with z h hz
  rw [show (modulate n g) z = monomialBounded n z • g z from h]
  rw [show monomialBounded n z = (z : ℂ) ^ n from hz]

private theorem modulate_fourierTerm (n j : ℤ) (v : H) :
    modulate n (fourierTerm j v) = fourierTerm (n + j) v := by
  apply Lp.ext
  filter_upwards [coe_modulate n (fourierTerm j v), coe_fourierTerm j v,
    coe_fourierTerm (n + j) v] with z h hn hj
  rw [h, hn, hj, smul_smul, zpow_add₀ (Circle.coe_ne_zero z)]

private def densityMeasure (g : Lp H 2 haar) : FiniteMeasure Circle := by
  refine ⟨haar.withDensity (fun z => ENNReal.ofReal (‖g z‖ ^ 2)), ?_⟩
  apply isFiniteMeasure_withDensity
  have h := (memLp_one_iff_integrable.mp (memLp_squaredNorm g)).hasFiniteIntegral
  have he (z : Circle) : ENNReal.ofReal (‖g z‖ ^ 2) = ‖‖g z‖ ^ 2‖ₑ := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp_rw [he]
  exact h.ne

private theorem moment_densityMeasure (n : ℤ) (g : Lp H 2 haar) :
    circleMoment (densityMeasure g) n = inner ℂ g (modulate n g) := by
  rw [circleMoment, L2.inner_def]
  change (∫ z : Circle, (z : ℂ) ^ n
    ∂haar.withDensity (fun z => ENNReal.ofReal (‖g z‖ ^ 2))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀]
  · apply integral_congr_ae
    filter_upwards [coe_modulate n g] with z hz
    rw [hz, inner_smul_right, inner_self_eq_norm_sq_to_K, ENNReal.toReal_ofReal (sq_nonneg _)]
    change (‖g z‖ ^ 2 : ℝ) • (z : ℂ) ^ n = (z : ℂ) ^ n * (‖g z‖ : ℂ) ^ 2
    rw [Complex.real_smul, Complex.ofReal_pow, mul_comm]
  · exact (memLp_squaredNorm g).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

theorem orbitDensity : OrbitDensitySpec.orbitDensity := by
  classical
  intro H _ _ _ U H₀ horth v hv
  let V (j : ℤ) := (U ^ j).toLinearIsometry.comp H₀.subtypeₗᵢ
  have hV : OrthogonalFamily ℂ (fun _ : ℤ => H₀) V := horth
  have hFourier : OrthogonalFamily ℂ (fun _ : ℤ => H) fourierEmbedding := by
    intro i j hij x y
    exact (inner_fourierTerm i j x y).trans (ite_eq_right hij)
  obtain ⟨F, hF⟩ := (hV.summable_iff_norm_sq_summable v).mpr hv
  obtain ⟨g, hg⟩ := (hFourier.summable_iff_norm_sq_summable (fun j => (v j : H))).mpr hv
  have hF' : HasSum (fun j => (U ^ j) (v j : H)) F := hF
  have hg' : HasSum (fun j => fourierTerm j (v j : H)) g := hg
  refine ⟨F, g, densityMeasure g, hF', hg', continuous_squaredNorm.tendsto g |>.comp hg',
    rfl, ?_⟩
  intro n
  rw [moment_densityMeasure]
  have hlim₁ := hg'.inner (𝕜 := ℂ) ((modulate n).continuous.tendsto g |>.comp hg')
  have hlim₂ := hF'.inner (𝕜 := ℂ) ((U ^ n).continuous.tendsto F |>.comp hF')
  apply tendsto_nhds_unique hlim₁
  refine hlim₂.congr (fun s => ?_)
  simp only [Function.comp_apply, map_sum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [modulate_fourierTerm, inner_fourierTerm, ← Function.comp_apply (f := ⇑(U ^ n)),
    ← LinearIsometryEquiv.coe_mul, ← zpow_add]
  split_ifs with h
  · rw [← h, LinearIsometryEquiv.inner_map_map]
  · exact horth j (n + i) h (v j) (v i)

private def integrateContinuous (μ : Measure Circle) [IsFiniteMeasure μ] :
    C(Circle, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

private theorem integrateContinuous_apply (μ : Measure Circle) [IsFiniteMeasure μ]
    (f : C(Circle, ℂ)) : integrateContinuous μ f = ∫ z, f z ∂μ := by
  change L1.integralCLM' ℂ (ContinuousMap.toLp 1 μ ℂ f) = _
  let hf : Integrable f μ := memLp_one_iff_integrable.mp (ContinuousMap.memLp (μ := μ) ℂ f)
  have he : ContinuousMap.toLp 1 μ ℂ f = hf.toL1 f := by
    apply Lp.ext
    exact (ContinuousMap.coeFn_toLp (𝕜 := ℂ) μ f).trans (Integrable.coeFn_toL1 hf).symm
  rw [he, ← L1.integral_eq', ← integral_eq f hf]

theorem circleMomentUnique : OrbitDensitySpec.circleMomentUnique := by
  classical
  intro σ τ hm
  let diag : C(Circle, Unit → Circle) := ⟨fun z _ => z, continuous_pi fun _ => continuous_id⟩
  let pull := ContinuousMap.compRightAlgHom ℂ ℂ diag
  let A (μ : FiniteMeasure Circle) := (integrateContinuous (μ : Measure Circle)) ∘ pull
  have hc (μ : FiniteMeasure Circle) : Continuous (A μ) :=
    (integrateContinuous (μ : Measure Circle)).continuous.comp
      (ContinuousMap.compRightAlgHom_continuous ℂ ℂ diag)
  have hA : A σ = A τ := by
    apply Continuous.ext_on (FourierTests.cylinderUniformDensity (ι := Unit)) (hc σ) (hc τ)
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨⟨s, a⟩, rfl⟩ := hf
      have hp : pull (FourierTestsSpec.cylinderMonomial s a) = monomial (∑ i ∈ s, a i) := by
        ext z
        change (∏ i ∈ s, (z : ℂ) ^ a i) = (z : ℂ) ^ (∑ i ∈ s, a i)
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ (Circle.coe_ne_zero z)]
      simpa only [A, Function.comp_apply, hp, integrateContinuous_apply, circleMoment, monomial, ContinuousMap.coe_mk] using hm (∑ i ∈ s, a i)
    | zero => simp [A]
    | add f g _ _ hf hg => simpa only [A, Function.comp_apply, map_add] using congrArg₂ (· + ·) hf hg
    | smul c f _ hf => simpa only [A, Function.comp_apply, map_smul] using congrArg (c • ·) hf
  have hint (f : C(Circle, ℂ)) : (∫ z, f z ∂(σ : Measure Circle)) =
      ∫ z, f z ∂(τ : Measure Circle) := by
    let ev : C((Unit → Circle), Circle) := ⟨fun x => x (), continuous_apply ()⟩
    have he := congrFun hA (f.comp ev)
    have hp : pull (f.comp ev) = f := by ext z; rfl
    simpa only [A, Function.comp_apply, hp, integrateContinuous_apply] using he
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  let g : C(Circle, ℂ) := ⟨fun z => (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hg := hint g
  change (∫ z, (f z : ℂ) ∂(σ : Measure Circle)) = ∫ z, (f z : ℂ) ∂(τ : Measure Circle) at hg
  simp only [integral_complex_ofReal, Complex.ofReal_inj] at hg
  exact hg

private theorem moment_zero_mass (σ : FiniteMeasure Circle) :
    circleMoment σ 0 = ((σ : Measure Circle).real Set.univ : ℂ) := by
  simp [circleMoment, Measure.real]

theorem spectralMeasureSum : OrbitDensitySpec.spectralMeasureSum := by
  classical
  intro H _ _ ι _ U V horth hV F f σ hF hσ
  have h (n : ℤ) : HasSum (fun i => circleMoment (σ i) n) (inner ℂ F ((U ^ n) F)) := by
    have hlim := hF.inner (𝕜 := ℂ) ((U ^ n).continuous.tendsto F |>.comp hF)
    refine hlim.congr (fun s => ?_)
    simp only [Function.comp_apply, map_sum, sum_inner, inner_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_eq_single i, hσ i n]
    · intro j _ hji
      exact horth j i hji (f j) ⟨(U ^ n) (f i : H), hV i n (f i)⟩
    · exact fun hi' => (hi' hi).elim
  have hmass : Summable (fun i => (σ i : Measure Circle).real Set.univ) := by
    have hz := (h 0).mapL Complex.reCLM
    simpa only [moment_zero_mass, Complex.reCLM_apply, Complex.ofReal_re] using hz.summable
  let ν := Measure.sum (fun i => (σ i : Measure Circle))
  have hν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    change Measure.sum (fun i => (σ i : Measure Circle)) Set.univ < ∞
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hmass' := ENNReal.ofReal_tsum_of_nonneg (fun i => measureReal_nonneg) hmass
    simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hmass'
    rw [← hmass']
    exact ENNReal.ofReal_lt_top
  let τ : FiniteMeasure Circle := ⟨ν, hν⟩
  refine ⟨τ, rfl, fun n => ?_⟩
  have hi : Integrable (monomial n) ν := memLp_one_iff_integrable.mp (ContinuousMap.memLp (μ := ν) ℂ (monomial n))
  change (∫ z, monomial n z ∂ν) = _
  rw [integral_sum_measure hi]
  exact (h n).tsum_eq

theorem shiftSpectralMeasure : OrbitDensitySpec.shiftSpectralMeasure := by
  intro E _ μ U F hU σ
  unfold IsUnitarySpectralMeasure SpectralDataSpec.IsSpectralMeasure
  have h (n : ℤ) : inner ℂ F ((U ^ n) F) =
      ∫ x, F (SpectralDataSpec.shiftPower n x) * star (F x) ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hU n] with x hx
    rw [RCLike.inner_apply, hx]
    rfl
  simp_rw [h]

end
end ComplexShiftLimits.OrbitDensity
