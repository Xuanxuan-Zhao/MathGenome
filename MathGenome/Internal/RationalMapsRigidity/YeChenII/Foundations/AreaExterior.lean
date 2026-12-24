import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.AreaExterior
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GreenFormula
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle

noncomputable section

open Set Filter MeasureTheory Complex Real
open scoped Topology ComplexConjugate InnerProductSpace ContDiff

namespace YeChenII

private def exteriorWeights (b : ℕ → ℂ) (r : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * ‖b n‖ ^ 2 * r⁻¹ ^ (2 * (n + 1))

/-- Take the boundary limit on each finite sum before summing all coefficients. -/
private theorem areaExterior_of_radial_bounds (b : ℕ → ℂ)
    (h : ∀ r : ℝ, 1 < r → ∀ N : ℕ,
      (∑ n ∈ Finset.range N, exteriorWeights b r n) ≤ r ^ 2) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖b n‖ ^ 2) ∧
      (∑' n : ℕ, ((n : ℝ) + 1) * ‖b n‖ ^ 2) ≤ 1 := by
  have hn (n : ℕ) : 0 ≤ ((n : ℝ) + 1) * ‖b n‖ ^ 2 := by positivity
  have hs (N : ℕ) : (∑ n ∈ Finset.range N, ((n : ℝ) + 1) * ‖b n‖ ^ 2) ≤ 1 := by
    have hc : ContinuousAt (fun r : ℝ => ∑ n ∈ Finset.range N, exteriorWeights b r n) 1 := by
      generalize Finset.range N = S
      induction S using Finset.induction_on with
      | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 1)
      | insert n S hn ih =>
        simp only [Finset.sum_insert hn]
        exact ContinuousAt.add
          (continuousAt_const.mul ((continuousAt_id.inv₀ one_ne_zero).pow _)) ih
    have h₁ := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
    have h₂ : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 1) (𝓝 (1 ^ 2)) :=
      ((continuousAt_id (x := (1 : ℝ))).pow 2).tendsto.mono_left nhdsWithin_le_nhds
    simpa [exteriorWeights] using
      le_of_tendsto_of_tendsto h₁ h₂ (eventually_nhdsWithin_of_forall fun r hr => h r hr N)
  exact ⟨summable_of_sum_range_le hn hs, Real.tsum_le_of_sum_range_le hn hs⟩

/-- Absolute convergence at one real radius bounds each scaled coefficient. -/
private theorem exteriorCoeff_bound {G : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (h : ∀ w : ℂ, 1 < ‖w‖ →
      HasSum (fun n : ℕ => b n * w⁻¹ ^ (n + 1)) (G w - w - b₀))
    {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖b n‖ * s⁻¹ ^ (n + 1) ≤ C := by
  have hp : 0 < s := zero_lt_one.trans hs
  have ha := h (s : ℂ) (by simpa [abs_of_pos hp] using hs)
  have hb := (summable_norm_iff.mpr ha.summable)
  refine ⟨∑' n : ℕ, ‖b n * (s : ℂ)⁻¹ ^ (n + 1)‖, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro n
  simpa [norm_mul, norm_pow, norm_inv, abs_of_pos hp] using
    hb.le_tsum n (fun j _ => norm_nonneg (b j * (s : ℂ)⁻¹ ^ (j + 1)))

private theorem exteriorCoeff_summable {b : ℕ → ℂ} {s r C : ℝ}
    (hs : 0 < s) (hsr : s < r) (_hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖b n‖ * s⁻¹ ^ (n + 1) ≤ C) (k : ℕ) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ k * (‖b n‖ * r⁻¹ ^ (n + 1))) := by
  have hr : 0 < r := hs.trans hsr
  have hq : 0 ≤ s / r := div_nonneg hs.le hr.le
  have hlt : ‖s / r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hq]
    exact (div_lt_one hr).mpr hsr
  have hg := (summable_pow_mul_geometric_of_norm_lt_one k hlt)
  have hg' := (summable_nat_add_iff 1).2 hg
  apply (hg'.mul_left C).of_nonneg_of_le
  · intro n
    positivity
  · intro n
    have he : s⁻¹ * (s / r) = r⁻¹ := by field_simp
    have he' : ‖b n‖ * r⁻¹ ^ (n + 1) =
        (‖b n‖ * s⁻¹ ^ (n + 1)) * (s / r) ^ (n + 1) := by
      rw [mul_assoc, ← mul_pow, he]
    rw [he', Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ((n : ℝ) + 1) ^ k * (C * (s / r) ^ (n + 1)) := by gcongr; exact hb n
      _ = _ := by ring

private theorem inner_hasSum_of_orthonormal {ι : Type*} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E}
    (hv : Orthonormal ℂ v) {a d : ι → ℂ} {x y : E}
    (hx : HasSum (fun i => a i • v i) x) (hy : HasSum (fun i => d i • v i) y) :
    HasSum (fun i => conj (a i) * d i) ⟪x, y⟫_ℂ := by
  have hcoeff (j : ι) : ⟪x, v j⟫_ℂ = conj (a j) := by
    have hi := hx.map (innerSLFlip ℂ (v j)) (innerSLFlip ℂ (v j)).continuous
    change HasSum (fun i => ⟪a i • v i, v j⟫_ℂ) _ at hi
    simp only [inner_smul_left] at hi
    have hj : HasSum (fun i => conj (a i) * ⟪v i, v j⟫_ℂ) (conj (a j)) := by
      classical
      convert (hasSum_ite_eq j (conj (a j))) using 1
      ext i
      by_cases h : i = j
      · subst i
        simp [inner_self_eq_norm_sq_to_K, hv.1]
      · simp [h, hv.inner_eq_zero h]
    exact hi.unique hj
  have hi := hy.map (innerSL ℂ x) (innerSL ℂ x).continuous
  change HasSum (fun i => ⟪x, d i • v i⟫_ℂ) _ at hi
  simpa only [innerSL_apply_apply, inner_smul_right, hcoeff, mul_comm] using hi

set_option maxHeartbeats 600000 in
private theorem fourierPairing {a d : ℕ → ℂ} {k : ℕ → ℤ}
    (hk : Function.Injective k) (ha : Summable (fun i => ‖a i‖))
    (hd : Summable (fun i => ‖d i‖)) :
    HasSum (fun i => conj (a i) * d i)
      (∫ t : AddCircle (1 : ℝ),
        conj ((∑' i, a i • fourier (k i) : C(AddCircle (1 : ℝ), ℂ)) t) *
          (∑' i, d i • fourier (k i) : C(AddCircle (1 : ℝ), ℂ)) t ∂AddCircle.haarAddCircle) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let L := ContinuousMap.toLp (E := ℂ) 2 (@AddCircle.haarAddCircle 1 _) ℂ
  have hCa : Summable (fun i => a i • fourier (T := 1) (k i)) :=
    ha.of_norm_bounded fun i => by rw [norm_smul, fourier_norm, mul_one]
  have hCd : Summable (fun i => d i • fourier (T := 1) (k i)) :=
    hd.of_norm_bounded fun i => by rw [norm_smul, fourier_norm, mul_one]
  let F : C(AddCircle (1 : ℝ), ℂ) := ∑' i, a i • fourier (k i)
  let D : C(AddCircle (1 : ℝ), ℂ) := ∑' i, d i • fourier (k i)
  change HasSum _ (∫ t, conj (F t) * D t ∂AddCircle.haarAddCircle)
  have hint : (∫ t, conj (F t) * D t ∂AddCircle.haarAddCircle) = ⟪L F, L D⟫_ℂ := by
    rw [ContinuousMap.inner_toLp (@AddCircle.haarAddCircle 1 _) F D]
    exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  rw [hint]
  let v : ℕ → Lp ℂ 2 (@AddCircle.haarAddCircle 1 _) := fun i => fourierLp (T := 1) 2 (k i)
  have hv : Orthonormal ℂ v := orthonormal_fourier.comp k hk
  have hmap (c : ℕ → ℂ) (hc : Summable (fun i => c i • fourier (T := 1) (k i))) :
      HasSum (fun i => c i • v i) (L (∑' i, c i • fourier (k i))) := by
    have h := L.hasSum hc.hasSum
    change HasSum (fun i => L (c i • fourier (k i))) _ at h
    simpa only [map_smul] using h
  exact inner_hasSum_of_orthonormal hv (hmap a hCa) (hmap d hCd)


/-- The first two modes are the linear and constant terms. -/
private def exteriorFrequency (n : ℕ) : ℤ := 1 - n

private def exteriorCoefficient (b₀ : ℂ) (b : ℕ → ℂ) (r : ℝ) : ℕ → ℂ
  | 0 => r
  | 1 => b₀
  | n + 2 => b n * (r : ℂ)⁻¹ ^ (n + 1)

private def exteriorVelocity (n : ℤ) : ℂ := 2 * (π : ℂ) * I * (n : ℂ)

private def exteriorCircle (r : ℝ) (t : AddCircle (1 : ℝ)) : ℂ :=
  (r : ℂ) * fourier 1 t

private theorem exteriorCircle_norm {r : ℝ} (hr : 0 ≤ r) (t : AddCircle (1 : ℝ)) :
    ‖exteriorCircle r t‖ = r := by
  rw [exteriorCircle, norm_mul, fourier_apply, Circle.norm_coe, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_nonneg hr]

private theorem exteriorCoefficient_sums {G : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (h : ∀ w : ℂ, 1 < ‖w‖ →
      HasSum (fun n : ℕ => b n * w⁻¹ ^ (n + 1)) (G w - w - b₀))
    {r : ℝ} (hr : 1 < r) :
    Summable (fun n => ‖exteriorCoefficient b₀ b r n‖) ∧
      Summable (fun n => ‖exteriorCoefficient b₀ b r n * exteriorVelocity (exteriorFrequency n)‖) := by
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  obtain ⟨C, hC, hbound⟩ := exteriorCoeff_bound h hs
  have hs' := zero_lt_one.trans hs
  have hp := hs'.trans hsr
  constructor
  · apply (summable_nat_add_iff 2).mp
    simpa [exteriorCoefficient, norm_mul, norm_pow, norm_inv, abs_of_pos hp] using
      exteriorCoeff_summable hs' hsr hC hbound 0
  · apply (summable_nat_add_iff 2).mp
    convert (exteriorCoeff_summable hs' hsr hC hbound 1).mul_left (2 * π) using 1
    ext n
    have hz : (exteriorFrequency (n + 2) : ℂ) = -((n : ℂ) + 1) := by
      simp [exteriorFrequency]
      ring
    have hm : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [show (n : ℂ) + 1 = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [exteriorCoefficient, exteriorVelocity, hz, norm_mul, norm_pow, norm_inv,
      norm_real, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos Real.pi_pos, norm_I,
      norm_neg, hm, Complex.norm_ofNat, pow_one]
    ring

private theorem hasDerivAt_fourier_real (k : ℤ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => fourier (T := 1) k (u : AddCircle (1 : ℝ)))
      (exteriorVelocity k * fourier k (t : AddCircle (1 : ℝ))) t := by
  simp only [fourier_coe_apply, ofReal_one, div_one]
  have ht := (((hasDerivAt_id (x := (t : ℂ))).const_mul (exteriorVelocity k)).cexp).comp_ofReal
  convert ht using 1 <;> simp only [exteriorVelocity, mul_one, id_eq]
  all_goals ring_nf

private theorem exteriorMode_eval (b : ℕ → ℂ) (b₀ : ℂ) (r : ℝ) (n : ℕ)
    (t : AddCircle (1 : ℝ)) :
    exteriorCoefficient b₀ b r (n + 2) * fourier (exteriorFrequency (n + 2)) t =
      b n * (exteriorCircle r t)⁻¹ ^ (n + 1) := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hz : (exteriorFrequency (n + 2) : ℂ) = -((n : ℂ) + 1) := by
    simp [exteriorFrequency]
    ring
  rw [exteriorCircle, mul_inv, mul_pow]
  simp only [exteriorCoefficient, fourier_coe_apply, ofReal_one, div_one, hz, Int.cast_one,
    mul_one]
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
  rw [show 2 * (π : ℂ) * I * -((n : ℂ) + 1) * (u : ℂ) =
      ((n + 1 : ℕ) : ℂ) * -(2 * (π : ℂ) * I * (u : ℂ)) by push_cast; ring]
  ring

private theorem exteriorSeries_eval {G : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (h : ∀ w : ℂ, 1 < ‖w‖ →
      HasSum (fun n : ℕ => b n * w⁻¹ ^ (n + 1)) (G w - w - b₀))
    {r : ℝ} (hr : 1 < r) (t : AddCircle (1 : ℝ)) :
    HasSum (fun n => exteriorCoefficient b₀ b r n * fourier (exteriorFrequency n) t)
      (G (exteriorCircle r t)) := by
  let f := fun n => exteriorCoefficient b₀ b r n * fourier (exteriorFrequency n) t
  have hp := zero_lt_one.trans hr
  have htail := h _ (by rwa [exteriorCircle_norm hp.le])
  have heq (n : ℕ) : f (n + 2) = b n * (exteriorCircle r t)⁻¹ ^ (n + 1) :=
    exteriorMode_eval b b₀ r n t
  have hsum₂ : HasSum (fun n => f (n + 2)) (G (exteriorCircle r t) - exteriorCircle r t - b₀) :=
    (funext heq).symm ▸ htail
  have hsum : Summable f := (summable_nat_add_iff 2).mp hsum₂.summable
  have hsum₁ := (summable_nat_add_iff 1).mpr hsum
  have he₁ := hsum₁.tsum_eq_zero_add
  convert hsum.hasSum using 1
  rw [hsum.tsum_eq_zero_add, he₁, hsum₂.tsum_eq]
  have h0 : f 0 = exteriorCircle r t := rfl
  have h1 : f 1 = b₀ := by simp [f, exteriorCoefficient, exteriorFrequency]
  rw [h0, h1]
  ring


open P202Specs.PlanarRegionTopology
open P202.PlanarRegionComponents.SmoothNormal

private theorem exteriorCurve_smooth_regular {G : ℂ → ℂ} (hg : DiskSpec.UnivalentOn
    {w : ℂ | 1 < ‖w‖} G) {r : ℝ} (hr : 1 < r) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun u : ℝ => jordanComplexCoordinates.symm
      (G (exteriorCircle r (u : ParameterCircle)))) t ∧
    deriv (fun u : ℝ => jordanComplexCoordinates.symm
      (G (exteriorCircle r (u : ParameterCircle)))) t ≠ 0 := by
  let w : ℝ → ℂ := fun u => exteriorCircle r (u : ParameterCircle)
  have hp := zero_lt_one.trans hr
  have hw : w t ∈ {w : ℂ | 1 < ‖w‖} := by
    change 1 < ‖w t‖
    rwa [exteriorCircle_norm hp.le]
  have hdG : DifferentiableOn ℂ G {w : ℂ | 1 < ‖w‖} :=
    fun z hz => (hg.1.2 z hz).differentiableWithinAt
  have hcG : ContDiffAt ℝ ∞ G (w t) :=
    ((hdG.analyticAt (hg.1.1.mem_nhds hw)).restrictScalars (𝕜 := ℝ)).contDiffAt
  have hcW : ContDiff ℝ ∞ w := by
    simp only [w, exteriorCircle, fourier_coe_apply, Int.cast_one, mul_one, ofReal_one, div_one]
    fun_prop
  have hc := jordanComplexCoordinates.symm.contDiff.contDiffAt.comp t
    (hcG.comp t hcW.contDiffAt)
  refine ⟨hc, ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hg.1.1.mem_nhds hw)
  have hg' : deriv G (w t) ≠ 0 := by
    apply D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      (Metric.ball (w t) ε) G ⟨Metric.nonempty_ball.mpr hε, Metric.isOpen_ball, Metric.isPreconnected_ball⟩
      ⟨Metric.isOpen_ball, fun z hz => hg.1.2 z (hball hz)⟩ (hg.2.mono hball)
    exact Metric.mem_ball_self hε
  have hdw := (hasDerivAt_fourier_real 1 t).const_mul (r : ℂ)
  have hG := (hg.1.2 (w t) hw).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hd := hG.comp_hasDerivAt t hdw
  have hder := (jordanComplexCoordinates.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd).deriv
  change deriv (jordanComplexCoordinates.symm.toContinuousLinearMap ∘ G ∘ w) t ≠ 0
  rw [hder]
  intro h0
  have hmul := jordanComplexCoordinates.symm.injective (h0.trans (map_zero _).symm)
  have hmode : fourier (T := 1) 1 (t : ParameterCircle) ≠ 0 := by
    rw [fourier_apply]
    exact Circle.coe_ne_zero _
  change ((r : ℂ) * (exteriorVelocity 1 * fourier 1 (t : ParameterCircle))) * deriv G (w t) = 0 at hmul
  exact (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hp.ne')
    (mul_ne_zero (by simp [exteriorVelocity, I_ne_zero, Real.pi_ne_zero]) hmode)) hg') hmul

private def exteriorCurve {G : ℂ → ℂ} (hg : DiskSpec.UnivalentOn
    {w : ℂ | 1 < ‖w‖} G) {r : ℝ} (hr : 1 < r) : RegularJordanCurve where
  parametrization :=
    ⟨fun t => jordanComplexCoordinates.symm (G (exteriorCircle r t)), by
      apply jordanComplexCoordinates.symm.continuous.comp
      apply continuousOn_univ.mp
      have hc : Continuous (exteriorCircle r) := continuous_const.mul (map_continuous _)
      exact (show ContinuousOn G {w : ℂ | 1 < ‖w‖} from
        fun z hz => (hg.1.2 z hz).continuousAt.continuousWithinAt).comp
        hc.continuousOn (fun t _ => by
          change 1 < ‖exteriorCircle r t‖
          rwa [exteriorCircle_norm (by linarith)])⟩
  injective := by
    intro t u heq
    have hp := zero_lt_one.trans hr
    have ht : 1 < ‖exteriorCircle r t‖ := by rwa [exteriorCircle_norm hp.le]
    have hu : 1 < ‖exteriorCircle r u‖ := by rwa [exteriorCircle_norm hp.le]
    have htu := hg.2 ht hu (jordanComplexCoordinates.symm.injective heq)
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    simpa only [fourier_one] using (mul_left_cancel₀ (ofReal_ne_zero.mpr hp.ne') htu)
  joins := ∅
  smooth_off_joins := fun t _ => (exteriorCurve_smooth_regular hg hr t).1
  regular_joins := by
    intro t
    let f : ℝ → Plane := fun u => jordanComplexCoordinates.symm
      (G (exteriorCircle r (u : ParameterCircle)))
    have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr
      fun u => (exteriorCurve_smooth_regular hg hr u).1
    have hd := (exteriorCurve_smooth_regular hg hr t).2
    refine ⟨1, f, f, zero_lt_one, hf.contDiffOn, hf.contDiffOn, fun _ _ => rfl,
      fun _ _ => rfl, hd, hd, ?_⟩
    intro heq
    have hn : ‖NormedSpace.normalize (deriv f t)‖ = 1 := NormedSpace.norm_normalize hd
    have hz : NormedSpace.normalize (deriv f t) = 0 := by
      apply (smul_eq_zero.mp (show (2 : ℝ) • NormedSpace.normalize (deriv f t) = 0 by
        rw [two_smul]
        exact add_eq_zero_iff_eq_neg.mpr heq)).resolve_left (by norm_num)
    simp [hz] at hn


/-- Fixed-normal coordinates give two connected half-rectangles at each boundary point. -/
private theorem jordanSide_locallyOneSided (c : RegularJordanCurve) (A B : Set Plane)
    (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B)
    (hu : A ∪ B = c.traceᶜ) (hfA : frontier A = c.trace) (hfB : frontier B = c.trace)
    (hsmooth : c.joins = ∅) : LocallyOneSided A := by
  intro p hp O hO hpO
  rw [hfA] at hp
  obtain ⟨v, rfl⟩ := hp
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective v
  have htj : (t : ParameterCircle) ∉ c.joins := by simp [hsmooth]
  obtain ⟨e, he0, he⟩ := normal_chart (c.smooth_off_joins t htj) (realLift_deriv_ne_zero c t htj)
  obtain ⟨δ, ε, hδ, hε, hrect, htrace⟩ := trace_rectangle c t
    (quarterTurn (deriv (realLift c.parametrization) t)) e he0 he
  have hp' : e (t, 0) ∈ O := by simpa [he, realLift] using hpO
  obtain ⟨a, ha, haball⟩ := Metric.mem_nhds_iff.mp
    ((e.isOpen_inter_preimage hO).mem_nhds ⟨he0, hp'⟩)
  let d := min a (min δ ε)
  have hd' : 0 < d := lt_min ha (lt_min hδ hε)
  have hda : d ≤ a := min_le_left _ _
  have hdδ : d ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  let J := Ioo (t-d) (t+d)
  let W := J ×ˢ Ioo (-d) d
  let P := J ×ˢ Ioo 0 d
  let M := J ×ˢ Ioo (-d) 0
  have hWrect : W ⊆ Ioo (t-δ) (t+δ) ×ˢ Ioo (-ε) ε := by
    intro z hz
    rcases hz with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hWSource := hWrect.trans hrect
  have hWtrace : ∀ z ∈ W, e z ∈ c.trace ↔ z.2 = 0 :=
    fun z hz => htrace z (hWrect hz)
  have hWOpen : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have hWContains : (t, (0 : ℝ)) ∈ W := ⟨⟨by linarith, by linarith⟩, by linarith, hd'⟩
  have hWO : e '' W ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    apply (haball _).2
    have hb : z ∈ Metric.ball (t, (0 : ℝ)) d := by
      rcases hz with ⟨⟨h₁,h₂⟩,h₃,h₄⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
        sub_zero, abs_lt, abs_lt]
      exact ⟨⟨by linarith, by linarith⟩, h₃, h₄⟩
    exact Metric.ball_subset_ball hda hb
  have hP : P ⊆ W := fun z hz => ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
  have hM : M ⊆ W := fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hd'⟩
  have hJ : IsConnected J := isConnected_Ioo (by linarith : t - d < t + d)
  have hPc := (hJ.prod (isConnected_Ioo hd')).image e (e.continuousOn.mono (hP.trans hWSource))
  have hMc := (hJ.prod (isConnected_Ioo (neg_lt_zero.mpr hd'))).image e
    (e.continuousOn.mono (hM.trans hWSource))
  have hsplit := ChartSides.rectangle_sides e t d d hd' hd' hWSource
    A B c.trace hA hB hd hu hfA hfB hWtrace
  have hset (E F : Set Plane) (heF : Disjoint E F) (heT : Disjoint E c.trace)
      (hpe : e '' P ⊆ E) (hmf : e '' M ⊆ F) : e '' W ∩ E = e '' P := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z, hz, rfl⟩, hez⟩
      rcases lt_trichotomy z.2 0 with hneg | hz0 | hpos
      · exact (disjoint_left.mp heF hez (hmf ⟨z, ⟨hz.1, hz.2.1, hneg⟩, rfl⟩)).elim
      · exact (disjoint_left.mp heT hez ((hWtrace z hz).2 hz0)).elim
      · exact ⟨z, ⟨hz.1, hpos, hz.2.2⟩, rfl⟩
    · exact fun _ hx => ⟨image_mono hP hx, hpe hx⟩
  have hset' (E F : Set Plane) (heF : Disjoint E F) (heT : Disjoint E c.trace)
      (hme : e '' M ⊆ E) (hpf : e '' P ⊆ F) : e '' W ∩ E = e '' M := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z, hz, rfl⟩, hez⟩
      rcases lt_trichotomy z.2 0 with hneg | hz0 | hpos
      · exact ⟨z, ⟨hz.1, hz.2.1, hneg⟩, rfl⟩
      · exact (disjoint_left.mp heT hez ((hWtrace z hz).2 hz0)).elim
      · exact (disjoint_left.mp heF hez (hpf ⟨z, ⟨hz.1, hpos, hz.2.2⟩, rfl⟩)).elim
    · exact fun _ hx => ⟨image_mono hM hx, hme hx⟩
  have hAtrace : Disjoint A c.trace :=
    disjoint_left.mpr fun x hx hxt => (show x ∈ c.traceᶜ from hu ▸ Or.inl hx) hxt
  have hBtrace : Disjoint B c.trace :=
    disjoint_left.mpr fun x hx hxt => (show x ∈ c.traceᶜ from hu ▸ Or.inr hx) hxt
  have hBclosure : (closure A)ᶜ = B := by
    rw [closure_eq_self_union_frontier, hfA]
    ext x
    constructor
    · intro hx
      have hUnion : x ∈ A ∪ B := by rw [hu]; exact fun ht => hx (Or.inr ht)
      exact hUnion.resolve_left fun hxa => hx (Or.inl hxa)
    · intro hx hx'
      exact hx'.elim (fun ha' => disjoint_left.mp hd ha' hx)
        (fun ht => disjoint_left.mp hBtrace hx ht)
  refine ⟨e '' W, e.isOpen_image_of_subset_source hWOpen hWSource, ?_, hWO, ?_, ?_⟩
  · exact ⟨(t, 0), hWContains, by simp [he, realLift]⟩
  · rcases hsplit with ⟨hp, hm⟩ | ⟨hp, hm⟩
    · rwa [hset A B hd hAtrace hp hm]
    · rwa [hset' A B hd hAtrace hm hp]
  · change IsConnected (e '' W ∩ (closure A)ᶜ)
    rw [hBclosure]
    rcases hsplit with ⟨hp, hm⟩ | ⟨hp, hm⟩
    · rwa [hset' B A hd.symm hBtrace hm hp]
    · rwa [hset B A hd.symm hBtrace hp hm]


private def exteriorLoopIntegral (G : ℂ → ℂ) (r : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..1, conj (G (exteriorCircle r (t : ParameterCircle))) *
    deriv (fun u : ℝ => G (exteriorCircle r (u : ParameterCircle))) t

/-- The contour integral is nonzero for either induced orientation by Green’s theorem. -/
private theorem exteriorLoopIntegral_ne_zero {G : ℂ → ℂ}
    (hg : DiskSpec.UnivalentOn {w : ℂ | 1 < ‖w‖} G) {r : ℝ} (hr : 1 < r) :
    exteriorLoopIntegral G r ≠ 0 := by
  let c := exteriorCurve hg hr
  obtain ⟨A, B, hA, hB, hAc, _, hbA, _, hd, hu, hfA, hfB⟩ :=
    P202.PlanarRegionComponents.planarJordanSeparation c
  let R : PlanarRegion :=
    { domain := A
      open_domain := hA
      connected_domain := hAc
      compact_closure := Metric.isCompact_of_isClosed_isBounded isClosed_closure hbA.closure
      boundaryCount := 1
      boundaryCount_pos := le_rfl
      curve := fun _ => c
      disjoint_curves := fun i j hij => (hij (Subsingleton.elim i j)).elim
      boundary_eq := by rw [hfA]; exact (iUnion_const c.trace : (⋃ _ : Fin 1, c.trace) = c.trace).symm
      one_sided := jordanSide_locallyOneSided c A B hA hB hd hu hfA hfB rfl }
  obtain ⟨s, hs⟩ := (P202.PlanarRegionTopology.regionCollarAndOrientation R).2
  have hgreen := greenSignedArea_domain R s hs
  have hdif (t : ℝ) :
      jordanComplexCoordinates (deriv (realLift c.parametrization) t) =
        deriv (fun u : ℝ => G (exteriorCircle r (u : ParameterCircle))) t := by
    have htj : (t : ParameterCircle) ∉ c.joins := by
      change (t : ParameterCircle) ∉ (∅ : Finset ParameterCircle)
      simp
    have hcd : DifferentiableAt ℝ (realLift c.parametrization) t :=
      (c.smooth_off_joins t htj).differentiableAt (by simp)
    have h := (jordanComplexCoordinates.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      t hcd.hasDerivAt).deriv
    have heq : (jordanComplexCoordinates.toContinuousLinearMap ∘ realLift c.parametrization) =
        (fun u : ℝ => G (exteriorCircle r (u : ParameterCircle))) := by
      ext u
      exact jordanComplexCoordinates.apply_symm_apply _
    rw [heq] at h
    exact h.symm
  have hcont : GreenFormulaSpec.contourDz R (fun z => conj z) s =
      s ⟨0, Nat.zero_lt_one⟩ • exteriorLoopIntegral G r := by
    have hpoint (t : ℝ) : jordanComplexCoordinates (realLift c.parametrization t) =
        G (exteriorCircle r (t : ParameterCircle)) :=
      jordanComplexCoordinates.apply_symm_apply _
    simp only [GreenFormulaSpec.contourDz, GreenFormulaSpec.coordinates]
    change (∑ j : Fin 1, s j • (∫ t in (0 : ℝ)..1,
      conj (jordanComplexCoordinates (realLift c.parametrization t)) *
        jordanComplexCoordinates (deriv (realLift c.parametrization) t))) = _
    simp only [Fin.sum_univ_one, hpoint, hdif, exteriorLoopIntegral, Fin.zero_eta]
  intro hz
  rw [hcont, hz, smul_zero, mul_zero, ofReal_eq_zero] at hgreen
  let E := jordanComplexCoordinates '' A
  have hEo : IsOpen E := jordanComplexCoordinates.toHomeomorph.isOpenMap A hA
  have hEne := hAc.nonempty.image jordanComplexCoordinates
  have hEpos : 0 < DiskSpec.planeArea E := hEo.measure_pos volume hEne
  have hEtop : DiskSpec.planeArea E ≠ ⊤ := by
    have hcompact := R.compact_closure.image jordanComplexCoordinates.continuous
    change volume E ≠ ⊤
    exact ne_of_lt ((measure_mono (image_mono subset_closure)).trans_lt
      (hcompact.measure_lt_top (μ := volume)))
  exact (ENNReal.toReal_pos hEpos.ne' hEtop).ne' hgreen


/-- Termwise differentiation and orthogonality give the signed area integral. -/
private theorem exteriorLoopIntegral_fourier {G : ℂ → ℂ} {b₀ : ℂ} {b : ℕ → ℂ}
    (h : ∀ w : ℂ, 1 < ‖w‖ →
      HasSum (fun n : ℕ => b n * w⁻¹ ^ (n + 1)) (G w - w - b₀))
    {r : ℝ} (hr : 1 < r) :
    Summable (exteriorWeights b r) ∧ exteriorLoopIntegral G r =
      exteriorVelocity 1 * ((r ^ 2 - ∑' n, exteriorWeights b r n : ℝ) : ℂ) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let k := exteriorFrequency
  let a := exteriorCoefficient b₀ b r
  let d : ℕ → ℂ := fun n => a n * exteriorVelocity (k n)
  let F : C(ParameterCircle, ℂ) := ∑' n, a n • fourier (k n)
  let D : C(ParameterCircle, ℂ) := ∑' n, d n • fourier (k n)
  have hk : Function.Injective k := by
    intro i j hij
    simp only [k, exteriorFrequency, sub_right_inj, Nat.cast_inj] at hij
    exact hij
  obtain ⟨ha, hd⟩ := exteriorCoefficient_sums h hr
  have hF : Summable (fun n => a n • fourier (T := 1) (k n)) :=
    ha.of_norm_bounded fun i => by rw [norm_smul, fourier_norm, mul_one]
  have hD : Summable (fun n => d n • fourier (T := 1) (k n)) :=
    hd.of_norm_bounded fun i => by rw [norm_smul, fourier_norm, mul_one]
  have hFeval (t : ParameterCircle) : F t = G (exteriorCircle r t) := by
    have he := (ContinuousMap.evalCLM ℂ t).hasSum hF.hasSum
    change HasSum (fun i => a i * fourier (k i) t) (F t) at he
    exact he.unique (exteriorSeries_eval h hr t)
  have hDeval (t : ParameterCircle) : D t = ∑' i, d i * fourier (k i) t := by
    have he := (ContinuousMap.evalCLM ℂ t).hasSum hD.hasSum
    change HasSum (fun i => d i * fourier (k i) t) (D t) at he
    exact he.tsum_eq.symm
  have hDerivative (t : ℝ) :
      deriv (fun u : ℝ => G (exteriorCircle r (u : ParameterCircle))) t =
        D (t : ParameterCircle) := by
    rw [hDeval]
    have hDiff (n : ℕ) (u : ℝ) : HasDerivAt
        (fun x : ℝ => a n * fourier (k n) (x : ParameterCircle))
        (d n * fourier (k n) (u : ParameterCircle)) u := by
      simpa only [d, mul_assoc] using (hasDerivAt_fourier_real (k n) u).const_mul (a n)
    have hBd (n : ℕ) (u : ℝ) : ‖d n * fourier (k n) (u : ParameterCircle)‖ ≤ ‖d n‖ := by
      rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    have h0 := (exteriorSeries_eval h hr ((0 : ℝ) : ParameterCircle)).summable
    have hdif := (hasDerivAt_tsum hd hDiff hBd h0 t).deriv
    have heq : (fun u : ℝ => ∑' n, a n * fourier (k n) (u : ParameterCircle)) =
        (fun u : ℝ => G (exteriorCircle r (u : ParameterCircle))) :=
      funext fun u => (exteriorSeries_eval h hr (u : ParameterCircle)).tsum_eq
    rwa [heq] at hdif
  have hIntegral : exteriorLoopIntegral G r =
      ∫ t : ParameterCircle, conj (F t) * D t ∂AddCircle.haarAddCircle := by
    simp only [exteriorLoopIntegral, hDerivative]
    simp only [← hFeval]
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
    simpa only [zero_add] using
      (AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0 (fun t => conj (F t) * D t))
  have hPair := fourierPairing hk ha hd
  change HasSum (fun i => conj (a i) * d i)
    (∫ t : ParameterCircle, conj (F t) * D t ∂AddCircle.haarAddCircle) at hPair
  let p : ℕ → ℂ := fun i => conj (a i) * d i
  have hcalc (n : ℕ) : p n =
      exteriorVelocity 1 * ((k n : ℂ) * (‖a n‖ ^ 2 : ℝ)) := by
    have hp : conj (a n) * a n = (‖a n‖ ^ 2 : ℝ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp only [p, d]
    rw [← mul_assoc, hp]
    simp only [exteriorVelocity, Int.cast_one, mul_one]
    ring
  have hzero : p 0 = exteriorVelocity 1 * (r : ℂ) ^ 2 := by
    rw [hcalc]
    simp [k, exteriorFrequency, a, exteriorCoefficient, abs_of_pos (zero_lt_one.trans hr)]
  have hone : p 1 = 0 := by simp [hcalc, k, exteriorFrequency]
  have htail (n : ℕ) : p (n + 2) = -exteriorVelocity 1 * (exteriorWeights b r n : ℂ) := by
    have hk' : (k (n + 2) : ℂ) = -((n : ℂ) + 1) := by
      simp [k, exteriorFrequency]
      ring
    rw [hcalc, hk']
    have hp := zero_lt_one.trans hr
    simp only [a, exteriorCoefficient, exteriorWeights, norm_mul, norm_pow, norm_inv,
      norm_real, Real.norm_eq_abs, abs_of_pos hp, ofReal_mul, ofReal_pow, ofReal_inv,
      ofReal_add, ofReal_natCast, ofReal_one]
    rw [mul_pow, ← pow_mul, mul_comm (n + 1) 2]
    ring
  have ht : Summable (fun n => p (n + 2)) := (summable_nat_add_iff 2).mpr hPair.summable
  simp_rw [htail] at ht
  have hv : -exteriorVelocity 1 ≠ 0 := by simp [exteriorVelocity, Real.pi_ne_zero, I_ne_zero]
  have hw := Complex.summable_ofReal.mp ((summable_mul_left_iff hv).mp ht)
  refine ⟨hw, ?_⟩
  rw [hIntegral, ← hPair.tsum_eq]
  change (∑' n, p n) = _
  rw [hPair.summable.tsum_eq_zero_add,
    ((summable_nat_add_iff 1).mpr hPair.summable).tsum_eq_zero_add]
  change p 0 + (p 1 + ∑' n, p (n + 2)) = _
  simp_rw [hzero, hone, htail, zero_add]
  rw [tsum_mul_left, ← Complex.ofReal_tsum]
  push_cast
  ring

private theorem exteriorWeights_antitone (b : ℕ → ℂ) {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) (n : ℕ) :
    exteriorWeights b r n ≤ exteriorWeights b s n := by
  unfold exteriorWeights
  have hr := hs.trans_le hsr
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (inv_nonneg.mpr hr.le) ((inv_le_inv₀ hr hs).mpr hsr) _) (by positivity)

private theorem exteriorWeights_nonneg (b : ℕ → ℂ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 ≤ exteriorWeights b r n := by unfold exteriorWeights; positivity

/-- Gronwall’s area inequality for a univalent exterior Laurent expansion. -/
theorem areaExterior : AreaExteriorSpec.areaExterior_type := by
  intro G b₀ b hg h
  apply areaExterior_of_radial_bounds b
  intro r hr N
  let F : ℝ → ℝ := fun t => t ^ 2 - ∑' n, exteriorWeights b t n
  have hne (t : ℝ) (ht : 1 < t) : F t ≠ 0 := by
    intro hz
    apply exteriorLoopIntegral_ne_zero hg ht
    rw [(exteriorLoopIntegral_fourier h ht).2, show _ - ∑' n, exteriorWeights b t n = 0 from hz]
    simp
  obtain ⟨s, hs, hsr⟩ := exists_between hr
  have hs' := zero_lt_one.trans hs
  have hSs := (exteriorLoopIntegral_fourier h hs).1
  have hF : ContinuousOn F (Ioi s) := by
    apply (continuous_id.pow 2).continuousOn.sub
    refine continuousOn_tsum (u := exteriorWeights b s) ?_ hSs ?_
    · intro n t ht
      change s < t at ht
      unfold exteriorWeights
      exact (continuousAt_const.mul ((continuousAt_id.inv₀ (hs'.trans ht).ne').pow _)).continuousWithinAt
    · intro n t ht
      change s < t at ht
      rw [Real.norm_eq_abs, abs_of_nonneg (exteriorWeights_nonneg b (hs'.trans ht) n)]
      exact exteriorWeights_antitone b hs' ht.le n
  -- For large radii the leading quadratic term dominates the bounded tail.
  let T : ℝ := max (r + 1) ((∑' n, exteriorWeights b s n) + 1)
  have hrT : r < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hST : (∑' n, exteriorWeights b s n) < T :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hT : 1 < T := hr.trans hrT
  have hbound : (∑' n, exteriorWeights b T n) ≤ ∑' n, exteriorWeights b s n :=
    ((exteriorLoopIntegral_fourier h hT).1).tsum_le_tsum
      (fun n => exteriorWeights_antitone b hs' (hsr.trans hrT).le n) hSs
  have hFT : 0 < F T := by
    have hsq : T ≤ T ^ 2 := by nlinarith
    exact sub_pos.mpr ((hbound.trans_lt hST).trans_le hsq)
  have hFr : 0 < F r := by
    by_contra! hbad
    obtain ⟨t, ht, hz⟩ := (isPreconnected_Ioi.intermediate_value
      (show r ∈ Ioi s from hsr) (show T ∈ Ioi s from hsr.trans hrT) hF)
      (show 0 ∈ Icc (F r) (F T) from ⟨hbad, hFT.le⟩)
    exact hne t (hs.trans ht) hz
  exact (((exteriorLoopIntegral_fourier h hr).1).sum_le_tsum (Finset.range N)
    (fun n _ => exteriorWeights_nonneg b (zero_lt_one.trans hr) n)).trans
    (sub_pos.mp hFr).le

end YeChenII
