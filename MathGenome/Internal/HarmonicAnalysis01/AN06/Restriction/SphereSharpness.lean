import MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.SphereGeometry
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.SphereSharpness
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology ContDiff

namespace AN06.Restriction

noncomputable section

open AN06.Fourier
open private coordinatesEquiv norm_sq_components measurableSet_closedNorthCap
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.SphereGeometry

variable {d n : ℕ}

private def scalarEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (hr : r ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse (r • ContinuousLinearMap.id ℝ E)
    (r⁻¹ • ContinuousLinearMap.id ℝ E)
    (fun x => by simp [smul_smul, hr]) (fun x => by simp [smul_smul, hr])

/-- The frequency cap has width `δ` along the tangent plane and thickness
`δ²` along the normal. -/
private def capDilation (d : ℕ) (δ : ℝ) (hδ : δ ≠ 0) :
    Euclidean (d + 1) ≃L[ℝ] Euclidean (d + 1) :=
  ((coordinatesEquiv d).trans
    ((scalarEquiv (Euclidean d) δ hδ).prodCongr
      (scalarEquiv ℝ (δ ^ 2) (pow_ne_zero _ hδ)))).trans (coordinatesEquiv d).symm

private theorem capDilation_coordinates (δ : ℝ) (hδ : δ ≠ 0) (x : Euclidean (d + 1)) :
    coordinatesEquiv d (capDilation d δ hδ x) =
      (δ • (coordinatesEquiv d x).1, δ ^ 2 * (coordinatesEquiv d x).2) := by
  change coordinatesEquiv d ((coordinatesEquiv d).symm _) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem capDilation_det (δ : ℝ) (hδ : δ ≠ 0) :
    (capDilation d δ hδ).toLinearEquiv.toLinearMap.det = δ ^ (d + 2) := by
  let e := (coordinatesEquiv d).toLinearEquiv
  let D₁ : Euclidean d →ₗ[ℝ] Euclidean d := δ • LinearMap.id
  let D₂ : ℝ →ₗ[ℝ] ℝ := δ ^ 2 • LinearMap.id
  change ((e.symm : Euclidean d × ℝ →ₗ[ℝ] Euclidean (d + 1)) ∘ₗ
    D₁.prodMap D₂ ∘ₗ (e : Euclidean (d + 1) →ₗ[ℝ] Euclidean d × ℝ)).det = _
  have hc := LinearMap.det_conj (D₁.prodMap D₂) e.symm
  rw [LinearEquiv.symm_symm] at hc
  rw [hc, LinearMap.det_prodMap]
  simp [D₁, D₂, LinearMap.det_smul, pow_add]

private theorem capDilation_dot (δ : ℝ) (hδ : δ ≠ 0) (x y : Euclidean (d + 1)) :
    dot x (capDilation d δ hδ y) = dot (capDilation d δ hδ x) y := by
  change inner ℝ x _ = inner ℝ _ y
  rw [← (splitCoordinates d).inner_map_map x, ← (splitCoordinates d).inner_map_map _ y,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change inner ℝ (coordinatesEquiv d x).1 (coordinatesEquiv d (capDilation d δ hδ y)).1 +
      inner ℝ (coordinatesEquiv d x).2 (coordinatesEquiv d (capDilation d δ hδ y)).2 =
    inner ℝ (coordinatesEquiv d (capDilation d δ hδ x)).1 (coordinatesEquiv d y).1 +
      inner ℝ (coordinatesEquiv d (capDilation d δ hδ x)).2 (coordinatesEquiv d y).2
  rw [capDilation_coordinates, capDilation_coordinates]
  simp [real_inner_smul_left, real_inner_smul_right, mul_left_comm, mul_comm]

private def northPole (d : ℕ) : Euclidean (d + 1) :=
  (coordinatesEquiv d).symm (0, 1)

private theorem capDilation_symm_norm_le (δ : ℝ) (hδ : 0 < δ)
    (ξ : UnitSphere (d + 1)) (hξ : ξ ∈ closedNorthCap δ) :
    ‖(capDilation d δ hδ.ne').symm (ξ.val - northPole d)‖ ≤ 2 := by
  let e := coordinatesEquiv d
  let y := (capDilation d δ hδ.ne').symm (ξ.val - northPole d)
  change ‖y‖ ≤ 2
  have hcoords := capDilation_coordinates δ hδ.ne' y
  have hpole : e (northPole d) = (0, 1) := e.apply_symm_apply _
  change e (capDilation d δ hδ.ne' y) = (δ • (e y).1, δ ^ 2 * (e y).2) at hcoords
  rw [ContinuousLinearEquiv.apply_symm_apply, map_sub, hpole] at hcoords
  have ht : (e ξ.val).1 = δ • (e y).1 := by simpa using congrArg Prod.fst hcoords
  have hz : (e ξ.val).2 - 1 = δ ^ 2 * (e y).2 := congrArg Prod.snd hcoords
  change ‖(e ξ.val).1‖ ≤ δ ∧ 0 < (e ξ.val).2 at hξ
  have hsq : ‖(e ξ.val).1‖ ^ 2 + (e ξ.val).2 ^ 2 = 1 := norm_sq_components ξ
  have hz1 : (e ξ.val).2 ≤ 1 := by nlinarith [sq_nonneg ‖(e ξ.val).1‖]
  have hheight : 1 - (e ξ.val).2 ≤ δ ^ 2 := by
    have h₁ : 0 ≤ (e ξ.val).2 * (1 - (e ξ.val).2) := mul_nonneg hξ.2.le (sub_nonneg.mpr hz1)
    have h₂ : ‖(e ξ.val).1‖ ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hξ.1 2
    nlinarith
  have htan : ‖(e y).1‖ ≤ 1 := by
    have h := hξ.1
    rw [ht, norm_smul, Real.norm_eq_abs, abs_of_pos hδ] at h
    exact (le_of_mul_le_mul_left (show δ * ‖(e y).1‖ ≤ δ * 1 by simpa using h) hδ)
  have hnormal : |(e y).2| ≤ 1 := by
    have h : |(e ξ.val).2 - 1| ≤ δ ^ 2 := by rwa [abs_of_nonpos (sub_nonpos.mpr hz1), neg_sub]
    rw [hz, abs_mul, abs_of_pos (pow_pos hδ 2)] at h
    exact (le_of_mul_le_mul_left (show δ ^ 2 * |(e y).2| ≤ δ ^ 2 * 1 by simpa using h)
      (pow_pos hδ 2))
  have hy := WithLp.prod_norm_sq_eq_of_L2 (splitCoordinates d y)
  rw [LinearIsometryEquiv.norm_map] at hy
  change ‖y‖ ^ 2 = ‖(e y).1‖ ^ 2 + ‖(e y).2‖ ^ 2 at hy
  rw [Real.norm_eq_abs] at hy
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) htan 2,
    pow_le_pow_left₀ (abs_nonneg _) hnormal 2, norm_nonneg y]

private def cutoff (n : ℕ) : ContDiffBump (0 : Euclidean n) where
  rIn := 2
  rOut := 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def frequencyBump (n : ℕ) : Schwartz n :=
  let b := cutoff n
  (b.hasCompactSupport.comp_left (g := Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

private theorem frequencyBump_eq_one (x : Euclidean n) (hx : ‖x‖ ≤ 2) :
    frequencyBump n x = 1 := by
  change ((cutoff n x : ℝ) : ℂ) = 1
  rw [(cutoff n).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx), Complex.ofReal_one]


private theorem map_volume_linear (A : Euclidean n ≃L[ℝ] Euclidean n) {J : ℝ}
    (hJ : 0 < J) (hA : A.toLinearEquiv.toLinearMap.det = J) :
    Measure.map A (volume : Measure (Euclidean n)) = ENNReal.ofReal J⁻¹ • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (Euclidean n)) (f := A.toLinearEquiv.toLinearMap) (hA ▸ hJ.ne')
  rw [hA, abs_of_pos (inv_pos.2 hJ)] at h
  exact h

private theorem map_volume_linear_symm (A : Euclidean n ≃L[ℝ] Euclidean n) {J : ℝ}
    (hJ : 0 < J) (hA : A.toLinearEquiv.toLinearMap.det = J) :
    Measure.map A.symm (volume : Measure (Euclidean n)) = ENNReal.ofReal J • volume := by
  have hdet : A.symm.toLinearEquiv.toLinearMap.det = J⁻¹ := by
    have h := A.toLinearEquiv.det_symm_mul_det
    change A.symm.toLinearEquiv.toLinearMap.det * A.toLinearEquiv.toLinearMap.det = 1 at h
    rw [hA] at h
    exact eq_inv_of_mul_eq_one_left h
  simpa using map_volume_linear A.symm (inv_pos.2 hJ) hdet

private def phase (x ξ : Euclidean n) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * dot x ξ) : ℂ) * Complex.I)

private theorem phase_add (x ξ b : Euclidean n) :
    phase x (ξ + b) = phase x ξ * phase x b := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  change ((↑(2 * Real.pi * inner ℝ x (ξ + b)) : ℂ) * Complex.I) = _
  rw [inner_add_right]
  change _ = (↑(2 * Real.pi * inner ℝ x ξ) : ℂ) * Complex.I +
    (↑(2 * Real.pi * inner ℝ x b) : ℂ) * Complex.I
  push_cast
  ring

private theorem norm_phase (x ξ : Euclidean n) : ‖phase x ξ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem inverseFourier_eq_integral (g : Schwartz n) (x : Euclidean n) :
    (schwartzFourier n).symm g x = ∫ ξ, g ξ * phase x ξ := by
  rw [schwartzFourierInv_apply, integralFourierInv_apply]
  apply integral_congr_ae
  filter_upwards [] with ξ
  unfold phase
  push_cast
  congr 2
  ring

private def affineFrequency (g : Schwartz n)
    (A : Euclidean n ≃L[ℝ] Euclidean n) (b : Euclidean n) : Schwartz n :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.symm g).compSubConstCLM ℂ b

private theorem affineFrequency_apply (g : Schwartz n)
    (A : Euclidean n ≃L[ℝ] Euclidean n) (b ξ : Euclidean n) :
    affineFrequency g A b ξ = g (A.symm (ξ - b)) := rfl

/-- Inverse Fourier transformation under a frequency translation and a
self-adjoint linear dilation. -/
private theorem inverseFourier_affine (g : Schwartz n)
    (A : Euclidean n ≃L[ℝ] Euclidean n) (b x : Euclidean n) {J : ℝ}
    (hJ : 0 < J) (hA : A.toLinearEquiv.toLinearMap.det = J)
    (hSelf : ∀ x ξ, dot x (A ξ) = dot (A x) ξ) :
    (schwartzFourier n).symm (affineFrequency g A b) x =
      J • ((schwartzFourier n).symm g (A x) * phase x b) := by
  rw [inverseFourier_eq_integral, inverseFourier_eq_integral]
  simp_rw [affineFrequency_apply]
  calc
    (∫ ξ, g (A.symm (ξ - b)) * phase x ξ) =
        ∫ ξ, g (A.symm ξ) * phase x (ξ + b) := by
      simpa only [sub_add_cancel] using integral_sub_right_eq_self
        (μ := (volume : Measure (Euclidean n))) (fun ξ => g (A.symm ξ) * phase x (ξ + b)) b
    _ = ∫ ξ, g ξ * phase x (A ξ + b) ∂Measure.map A.symm volume := by
      have h := (integral_map_equiv (μ := (volume : Measure (Euclidean n)))
        A.symm.toHomeomorph.toMeasurableEquiv (fun ξ => g ξ * phase x (A ξ + b))).symm
      change (∫ ξ, g (A.symm ξ) * phase x (A (A.symm ξ) + b)) =
        (∫ ξ, g ξ * phase x (A ξ + b) ∂Measure.map A.symm volume) at h
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
    _ = J • ((∫ ξ, g ξ * phase (A x) ξ) * phase x b) := by
      rw [map_volume_linear_symm A hJ hA, integral_smul_measure, ENNReal.toReal_ofReal hJ.le,
        ← integral_mul_const]
      apply congrArg (J • ·)
      apply integral_congr_ae
      filter_upwards [] with ξ
      rw [phase_add, mul_assoc, phase, hSelf]
      rfl

private theorem eLpNorm_inverseFourier_affine (g : Schwartz n)
    (A : Euclidean n ≃L[ℝ] Euclidean n) (b : Euclidean n) (p : ℝ≥0∞) {J : ℝ}
    (hJ : 0 < J) (hA : A.toLinearEquiv.toLinearMap.det = J)
    (hSelf : ∀ x ξ, dot x (A ξ) = dot (A x) ξ) :
    eLpNorm (((schwartzFourier n).symm (affineFrequency g A b)) : Euclidean n → ℂ) p volume =
      ENNReal.ofReal J ^ (1 - (1 / p).toReal) *
        eLpNorm (((schwartzFourier n).symm g) : Euclidean n → ℂ) p volume := by
  let f := (schwartzFourier n).symm g
  have hcont : Continuous (fun x => f (A x)) := f.continuous.comp A.continuous
  calc
    _ = eLpNorm (J • (fun x => f (A x))) p volume := by
      apply eLpNorm_congr_norm_ae (SchwartzMap.continuous _).aestronglyMeasurable
        (hcont.const_smul J).aestronglyMeasurable
      filter_upwards [] with x
      rw [inverseFourier_affine g A b x hJ hA hSelf, Pi.smul_apply, norm_smul, norm_smul,
        norm_mul, norm_phase, mul_one]
    _ = ENNReal.ofReal J * eLpNorm (fun x => f (A x)) p volume := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos hJ]
    _ = _ := by
      have hm : MeasurePreserving A (volume : Measure (Euclidean n))
          (ENNReal.ofReal J⁻¹ • volume) := ⟨A.continuous.measurable, map_volume_linear A hJ hA⟩
      have he := eLpNorm_comp_measurePreserving (p := p) f.continuous.aestronglyMeasurable hm
      change eLpNorm (fun x => f (A x)) p volume = _ at he
      rw [he, eLpNorm_smul_measure_of_ne_zero (by positivity : ENNReal.ofReal J⁻¹ ≠ 0),
        smul_eq_mul, ← mul_assoc, ENNReal.ofReal_inv_of_pos hJ, ENNReal.inv_rpow,
        ← ENNReal.rpow_neg, sub_eq_add_neg,
        ENNReal.rpow_add _ _ (by positivity : ENNReal.ofReal J ≠ 0) ENNReal.ofReal_ne_top,
        ENNReal.rpow_one]


private theorem capNorm_lower {δ : ℝ} (g : Schwartz (d + 1))
    (hg : ∀ ξ ∈ closedNorthCap δ, g ξ.val = 1) :
    (surfaceMeasure (d + 1) (closedNorthCap δ)) ^ (1 / 2 : ℝ) ≤
      eLpNorm (fun ξ : UnitSphere (d + 1) => g ξ.val) 2 (surfaceMeasure (d + 1)) := by
  let S := closedNorthCap (d := d) δ
  let h : UnitSphere (d + 1) → ℂ := S.indicator (fun _ => 1)
  have hm : NullMeasurableSet S (surfaceMeasure (d + 1)) :=
    (measurableSet_closedNorthCap (d := d) δ).nullMeasurableSet
  have hS : eLpNorm h 2 (surfaceMeasure (d + 1)) =
      (surfaceMeasure (d + 1) S) ^ (1 / 2 : ℝ) := by
    change eLpNorm (S.indicator (fun _ => (1 : ℂ))) 2 _ = _
    rw [eLpNorm_indicator_const hm (by norm_num) (by norm_num)]
    norm_num
  rw [← hS]
  apply eLpNorm_mono (aestronglyMeasurable_const.indicator₀ hm)
  intro ξ
  by_cases hξ : ξ ∈ S
  · simp [Set.indicator_of_mem hξ, hg ξ hξ]
  · simp [Set.indicator_of_notMem hξ]

private theorem scaling_contradiction {a b α γ : ℝ} (ha : 0 < a) (hαγ : α < γ)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → a * δ ^ α ≤ b * δ ^ γ) : False := by
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), a ≤ b * δ ^ (γ - α) := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with δ hδ
    have he := h δ hδ.1 hδ.2
    have hf : δ ^ γ = δ ^ α * δ ^ (γ - α) := by
      have hsum : α + (γ - α) = γ := by ring
      rw [← Real.rpow_add hδ.1, hsum]
    rw [hf] at he
    refine le_of_mul_le_mul_right (c := b * δ ^ (γ - α)) ?_ (Real.rpow_pos_of_pos hδ.1 α)
    calc
      a * δ ^ α ≤ b * (δ ^ α * δ ^ (γ - α)) := he
      _ = b * δ ^ (γ - α) * δ ^ α := by ring
  have ht : Tendsto (fun δ : ℝ => b * δ ^ (γ - α)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow := Real.continuousAt_rpow_const 0 (γ - α) (Or.inr (sub_nonneg.mpr hαγ.le))
    have hzero : (0 : ℝ) ^ (γ - α) = 0 := Real.zero_rpow (sub_ne_zero.mpr hαγ.ne')
    simpa only [hzero, mul_zero] using
      (hpow.tendsto.const_mul b).mono_left nhdsWithin_le_nhds
  exact ha.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds ht hsmall)

private theorem sharpness_exponents (d : ℕ) {p : ℝ≥0∞}
    (hp : ENNReal.ofReal (2 * ((d : ℝ) + 2) / ((d : ℝ) + 4)) < p) :
    (d : ℝ) / 2 < ((d : ℝ) + 2) * (1 - (1 / p).toReal) := by
  let T : ℝ := 2 * ((d : ℝ) + 2) / ((d : ℝ) + 4)
  have hT : 0 < T := by dsimp [T]; positivity
  have hrecip : (1 / p).toReal < T⁻¹ := by
    by_cases hinfty : p = ⊤
    · simp [hinfty, inv_pos.2 hT]
    · have hTp : T < p.toReal := by
        rw [← ENNReal.toReal_ofReal hT.le]
        exact (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hinfty).2 hp
      rw [one_div, ENNReal.toReal_inv]
      exact (inv_lt_inv₀ (hT.trans hTp) hT).2 hTp
  have hm := mul_lt_mul_of_pos_left hrecip (by positivity : (0 : ℝ) < d + 2)
  have he : ((d : ℝ) + 2) * T⁻¹ = ((d : ℝ) + 4) / 2 := by
    dsimp [T]
    field_simp
  rw [he] at hm
  linarith

/-- The Knapp test precludes every exponent above the Tomas–Stein endpoint,
including the supremum norm. -/
theorem sphere_restriction_sharpness : Specs.AN06.Restriction.sphereRestrictionSharpnessType := by
  intro n hn p hp hbound
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hp' : ENNReal.ofReal (2 * ((d : ℝ) + 2) / ((d : ℝ) + 4)) < p := by
    convert hp using 2
    push_cast
    ring
  obtain ⟨C, hC⟩ := hbound
  obtain ⟨c, _, hc, _, hcap⟩ := closed_cap_mass d
  let g := frequencyBump (d + 1)
  let f₀ := (schwartzFourier (d + 1)).symm g
  let M := eLpNorm (f₀ : Euclidean (d + 1) → ℂ) p volume
  have hM : M ≠ ⊤ := (f₀.memLp p volume).eLpNorm_ne_top
  let β := 1 - (1 / p).toReal
  have hγ := sharpness_exponents d hp'
  apply scaling_contradiction (a := c ^ (1 / 2 : ℝ)) (b := (C : ℝ) * M.toReal)
    (α := (d : ℝ) / 2) (γ := ((d : ℝ) + 2) * β) (Real.rpow_pos_of_pos hc _) hγ
  intro δ hδ hδhalf
  let D := capDilation d δ hδ.ne'
  let G := affineFrequency g D (northPole d)
  let f := (schwartzFourier (d + 1)).symm G
  have hG (ξ : UnitSphere (d + 1)) (hξ : ξ ∈ closedNorthCap δ) : G ξ.val = 1 := by
    rw [show G = affineFrequency g D (northPole d) from rfl, affineFrequency_apply]
    exact frequencyBump_eq_one _ (capDilation_symm_norm_le δ hδ ξ hξ)
  have hF (ξ : UnitSphere (d + 1)) :
      integralFourier (f : Euclidean (d + 1) → ℂ) ξ.val = G ξ.val := by
    rw [← schwartzFourier_apply, show f = (schwartzFourier (d + 1)).symm G from rfl,
      ContinuousLinearEquiv.apply_symm_apply]
  have htest := hC f
  simp_rw [hF] at htest
  have hlower := capNorm_lower G hG
  have hJ : 0 < δ ^ (d + 2) := pow_pos hδ _
  have hupper : eLpNorm (f : Euclidean (d + 1) → ℂ) p volume =
      (ENNReal.ofReal (δ ^ (d + 2))) ^ β * M :=
    eLpNorm_inverseFourier_affine g D (northPole d) p hJ
      (capDilation_det δ hδ.ne') (capDilation_dot δ hδ.ne')
  have hnonneg : 0 ≤ c * δ ^ d := (mul_pos hc (pow_pos hδ _)).le
  have hmeas : ENNReal.ofReal (c * δ ^ d) ≤ surfaceMeasure (d + 1) (closedNorthCap δ) := by
    have hfin : surfaceMeasure (d + 1) (closedNorthCap δ) ≠ ⊤ :=
      (measure_lt_top ((volume : Measure (Euclidean (d + 1))).toSphere) (closedNorthCap δ)).ne
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal (hcap δ hδ hδhalf).1
  have hh := (ENNReal.rpow_le_rpow hmeas (by norm_num : 0 ≤ (1 / 2 : ℝ))).trans
    (hlower.trans htest)
  rw [hupper] at hh
  have hfin : (C : ℝ≥0∞) * (ENNReal.ofReal (δ ^ (d + 2)) ^ β * M) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero (by positivity) ENNReal.ofReal_ne_top) hM)
  have hr := ENNReal.toReal_mono hfin hh
  rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hnonneg,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hJ.le,
    Real.mul_rpow hc.le (pow_nonneg hδ.le _), ← Real.rpow_natCast_mul hδ.le,
    ← Real.rpow_natCast_mul hδ.le] at hr
  push_cast at hr
  simpa only [div_eq_mul_inv, one_mul, mul_left_comm, mul_comm, mul_assoc] using hr

end
end AN06.Restriction
