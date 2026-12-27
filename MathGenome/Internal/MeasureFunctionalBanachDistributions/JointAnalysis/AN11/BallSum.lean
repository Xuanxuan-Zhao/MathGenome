import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BallSum
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D02_01
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesovToDifference
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter AN06.Fourier AN06.FunctionSpaces
open scoped ENNReal RealInnerProductSpace Topology
open Specs.JointAnalysis.AN11.Diagonal
open private dyadicWeight summable_dyadicWeight scaleOffset shiftRight offset_sum_le
  sequenceNorm_weighted_shifts_le from MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesovToDifference

namespace JointAnalysis.AN11.BallSum
variable {d : ℕ} {a : Axis d} {φ : ℕ → Symbol d}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def kernel (m : Symbol d) : Schwartz d :=
  (schwartzFourier d).symm (m.property.2.toSchwartzMap m.property.1)

private lemma ker_eval (m : Symbol d) (x : Euclidean d) :
    kernel m x = ∫ ξ, m.val ξ * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ)) := by
  rw [kernel, schwartzFourierInv_apply, integralFourierInv_apply]
  rfl

private lemma young [NeZero d] (k : ℕ) (v : Lp ℂ p (volume : Measure (Euclidean d))) :
    eLpNorm (blockFun φ (Tempered.regularLp v) k) p volume ≤
    eLpNorm (kernel (φ k)) 1 volume * ‖v‖ₑ := by
  rw [Lp.enorm_def]
  refine le_trans ?_ (AN06.Convolution.young (NeZero.pos d) 1 p p le_rfl Fact.out Fact.out
    (by simp) (kernel (φ k)) v (kernel (φ k) |>.memLp 1) (Lp.memLp v)).2.2
  suffices blockFun φ (Tempered.regularLp v) k =
      AN06.Convolution.convolution (kernel (φ k)) v by rw [this]
  funext x
  unfold blockFun
  rw [Tempered.fourier_apply, Tempered.regularLp_apply]
  change _ = ∫ y, kernel (φ k) y * v (x-y)
  rw [← integral_sub_left_eq_self (fun y => kernel (φ k) y * v (x-y)) volume x]
  apply integral_congr_ae
  filter_upwards with y
  rw [sub_sub_cancel, ker_eval, schwartzFourier_apply, integralFourier_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  change Complex.exp _ * (φ k).val ξ * Complex.exp _ = _
  rw [mul_comm _ ((φ k).val ξ), mul_assoc, ← Complex.exp_add]
  congr 2
  rw [show dot ξ y = dot y ξ from real_inner_comm _ _]
  simp only [dot, Specs.AN06.Fourier.dot, inner_sub_left, Complex.ofReal_sub]
  ring

private lemma substD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Axis d) {r : ℝ} (hr : 0 < r) (f : Euclidean d → E) (hf : Continuous f) :
    (∫ y, f (dilation a r y)) = (r ^ Q a)⁻¹ • ∫ y, f y := by
  have h := Diagonal.determinant a hr
  have hp := Real.rpow_pos_of_pos hr (Q a)
  rw [← integral_map (dilation a r).continuous_of_finiteDimensional.aemeasurable
    hf.aestronglyMeasurable, Measure.map_linearMap_addHaar_eq_smul_addHaar volume
    (h.trans_ne hp.ne'), integral_smul_measure, h, abs_of_pos (inv_pos.mpr hp),
    ENNReal.toReal_ofReal (inv_pos.mpr hp).le]

private lemma sameNorm {m n : Symbol d} {r : ℝ} (hr : 0 < r)
    (h : ∀ ξ, m.val (dilation a r ξ) = n.val ξ) :
    eLpNorm (kernel m) 1 volume = eLpNorm (kernel n) 1 volume := by
  have e (x : Euclidean d) : kernel n (dilation a r x) = (r ^ Q a)⁻¹ • kernel m x := by
    rw [ker_eval, ker_eval, ← substD a hr _ (by
      have := m.property.1.continuous
      unfold dot Specs.AN06.Fourier.dot
      fun_prop)]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [h]
    have hd : dot (dilation a r x) ξ = dot x (dilation a r ξ) := by
      simp only [dot, Specs.AN06.Fourier.dot, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      change inner ℝ (r ^ a i * x i) (ξ i) = inner ℝ (x i) (r ^ a i * ξ i)
      simp only [Real.inner_apply]
      ring
    rw [hd]
  have eq := substD a hr (fun x => ‖kernel n x‖) (kernel n).continuous.norm
  have hp := inv_pos.mpr (Real.rpow_pos_of_pos hr (Q a))
  simp only [e, norm_smul, Real.norm_eq_abs, abs_of_pos hp, integral_const_mul, smul_eq_mul] at eq
  rw [eLpNorm_one_eq_lintegral_enorm (kernel m).continuous.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm (kernel n).continuous.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm (kernel m).integrable,
    ← ofReal_integral_norm_eq_lintegral_enorm (kernel n).integrable,
    mul_left_cancel₀ hp.ne' eq]

private lemma composeD (a : Axis d) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x : Euclidean d) :
    dilation a r (dilation a s x) = dilation a (r*s) x := by
  ext i
  change r ^ a i * (s ^ a i * x i) = (r*s) ^ a i * x i
  rw [Real.mul_rpow hr.le hs.le, mul_assoc]

private lemma oneD (a : Axis d) (x : Euclidean d) : dilation a 1 x = x := by
  ext i
  change (1:ℝ) ^ a i * x i = x i
  simp

private lemma profile (hφ : Admissible a φ) :
    (∀ᶠ x in 𝓝 0, (φ 1).val x = 0) ∧
    ∀ k : ℕ, ∀ x, (φ (k+1)).val x = (φ 1).val (dilation a ((2:ℝ)^k)⁻¹ x) := by
  have hs (m : Symbol d) (k : ℕ) (x : Euclidean d) :
      (rescale a (k+1) m).val x = (rescale a 1 m).val (dilation a ((2:ℝ)^k)⁻¹ x) := by
    change m.val (dilation a ((2:ℝ)^(k+1))⁻¹ x) =
      m.val (dilation a ((2:ℝ)^1)⁻¹ (dilation a ((2:ℝ)^k)⁻¹ x))
    rw [composeD a (by positivity) (by positivity), pow_succ, mul_inv_rev, pow_one]
  have ht : Tendsto (dilation a ((2:ℝ)^1)⁻¹) (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using (dilation a ((2:ℝ)^1)⁻¹).continuous_of_finiteDimensional.tendsto 0
  rcases hφ with ⟨χ,hχ,rfl⟩ | ⟨m,hm,he,_⟩
  · constructor
    · filter_upwards [ht.eventually hχ,hχ] with x hx hy
      change χ.val (dilation a ((2:ℝ)^1)⁻¹ x) - χ.val (dilation a ((2:ℝ)^0)⁻¹ x) = 0
      rw [hx,pow_zero,inv_one,oneD,hy,sub_self]
    · intro k x
      change (rescale a (k+1) χ).val x - (rescale a k χ).val x =
        (rescale a 1 χ).val (dilation a ((2:ℝ)^k)⁻¹ x) - χ.val (dilation a ((2:ℝ)^0)⁻¹ (dilation a ((2:ℝ)^k)⁻¹ x))
      rw [hs,pow_zero,inv_one,oneD]
      rfl
  · rw [show φ 1 = _ from he 0]
    exact ⟨ht.eventually hm, fun k x => by rw [he]; exact hs m k x⟩

private lemma uniform (hφ : Admissible a φ) :
    ∃ L : ℝ≥0∞, L < ∞ ∧ ∀ k, eLpNorm (kernel (φ k)) 1 volume ≤ L := by
  let b (j : ℕ) := eLpNorm (kernel (φ j)) 1 volume
  have hb (j : ℕ) : b j < ∞ := (kernel (φ j)).eLpNorm_lt_top 1 volume
  refine ⟨b 0 + b 1, ENNReal.add_lt_top.mpr ⟨hb 0,hb 1⟩, ?_⟩
  rintro (_|k)
  · exact le_self_add
  refine le_trans (le_of_eq (sameNorm (a := a) (n := φ 1)
    (show 0 < (2:ℝ)^k by positivity) ?_)) le_add_self
  intro ξ
  rw [(profile hφ).2, composeD a (by positivity) (by positivity), inv_mul_cancel₀ (by positivity), oneD]

private lemma separation [NeZero d] (ha : Valid a) (hφ : Admissible a φ) (C : ℝ) :
    ∃ N : ℕ, ∀ j k : ℕ, j + N < k → ∀ ξ, rho a ξ ≤ C * 2^j →
      ∀ᶠ y in 𝓝 ξ, (φ k).val y = 0 := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv
  have ht : Tendsto e (𝓝 0) (𝓝 0) := by simpa only [map_zero] using e.continuous.tendsto 0
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (profile hφ).1)
  let r := min δ 1
  have hr : 0 < r := lt_min hδ zero_lt_one
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (C/r) (by norm_num : (1:ℝ) < 2)
  refine ⟨N, fun j k hj ξ hξ => ?_⟩
  cases k with
  | zero => omega
  | succ k =>
    let D := dilation a ((2:ℝ)^k)⁻¹
    have hD : rho a (D ξ) < r := by
      rw [show D = dilation a ((2:ℝ)^k)⁻¹ from rfl, Diagonal.homogeneous ha (by positivity),
        inv_mul_lt_iff₀ (by positivity)]
      refine hξ.trans_lt ?_
      calc
        _ < (2^N * r) * 2^j := mul_lt_mul_of_pos_right ((div_lt_iff₀ hr).mp hN) (by positivity)
        _ = 2^(j+N) * r := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hr.le
    have hb : D ξ ∈ box a 0 r := by
      rw [← Diagonal.ball ha 0 hr]
      simpa only [Set.mem_ofPred_eq, sub_zero] using hD
    have hl : ‖e.symm (D ξ)‖ < δ := by
      refine (pi_norm_lt_iff hδ).mpr fun i => ?_
      change ‖D ξ i‖ < δ
      rw [Real.norm_eq_abs]
      refine lt_of_lt_of_le ?_ ((Real.rpow_le_self_of_le_one hr.le (min_le_right δ 1) (ha i)).trans
        (min_le_left δ 1))
      simpa [sides, interval, abs_lt] using hb i
    have hc := e.symm.continuous.comp D.continuous_of_finiteDimensional
    filter_upwards [hc.norm.continuousAt.eventually (gt_mem_nhds hl)] with y hy
    rw [(profile hφ).2]
    have hy' := h (y := e.symm (D y)) (by rw [dist_zero_right]; exact hy)
    rw [ContinuousLinearEquiv.apply_symm_apply] at hy'
    exact hy'

-- On the surviving indices, the symmetric weight loses at most 2^(2Nt).
-- This lets us apply the two-sided sequence estimate on the natural numbers.
private lemma ratio {t : ℝ} (ht : 0 < t) {j k N : ℕ} (hj : k ≤ j + N) :
    factor t k ≤ factor t (2*N) * (factor (-t) (scaleOffset j k) * factor t j) := by
  have h : k + scaleOffset j k ≤ 2*N + j := by
    unfold scaleOffset
    split <;> omega
  have hr : (k:ℝ) + scaleOffset j k ≤ ↑(2*N : ℕ) + (j:ℝ) := by exact_mod_cast h
  unfold factor
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  exact ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [mul_le_mul_of_nonneg_right hr ht.le]))

private lemma absolute {E : Type} [NormedAddCommGroup E] (v : ℕ → E)
    {t : ℝ} (ht : 0 < t) {u : ℝ≥0∞} (hu : 1 ≤ u)
    (hA : eLpNorm (fun j => factor t j * ‖v j‖ₑ) u Measure.count < ∞) :
    Summable (fun j => ‖v j‖) := by
  let A := eLpNorm (fun j => factor t j * ‖v j‖ₑ) u Measure.count
  refine ((summable_dyadicWeight (neg_neg_of_pos ht)).mul_right A.toReal).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun j => ?_
  have h : factor t j * ‖v j‖ₑ ≤ A :=
    enorm_le_eLpNorm_count (fun i => factor t i * ‖v i‖ₑ) j (zero_lt_one.trans_le hu).ne'
  have he : factor (-t) j * factor t j = 1 := by
    unfold factor
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
    simp
  have hb : ‖v j‖ₑ ≤ factor (-t) j * A := by
    simpa only [← mul_assoc, he, one_mul] using mul_le_mul_right h (a := factor (-t) j)
  have he' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA.ne) hb
  rw [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at he'
  exact he'

private lemma tail_eq (v : ℕ → Lp ℂ p (volume : Measure (Euclidean d)))
    (hv : Summable v) (k m : ℕ)
    (hz : ∀ j < m, ∀ x, blockFun φ (Tempered.regularLp (v j)) k x = 0) :
    blockFun φ (Tempered.regularLp (∑' j, v j)) k =
      blockFun φ (Tempered.regularLp (∑' i, v (i+m))) k := by
  rw [← hv.sum_add_tsum_nat_add m]
  funext x
  let F := fun w : Lp ℂ p (volume : Measure (Euclidean d)) =>
    blockFun φ (Tempered.regularLp w) k x
  have add (w z) : F (w+z) = F w + F z := by
    unfold F blockFun
    rw [map_add, map_add]
    rfl
  have zero : F 0 = 0 := by
    unfold F blockFun
    rw [map_zero, map_zero]
    rfl
  have h : F (∑ j ∈ Finset.range m, v j) = 0 := by
    apply Finset.sum_induction v (fun w => F w = 0)
    · intro w z hw hz'
      rw [add, hw, hz', add_zero]
    · exact zero
    · exact fun j hj => hz j (Finset.mem_range.mp hj) x
  exact (add _ _).trans (by rw [h,zero_add])

private theorem ballSum : ballSumType := by
  intro d hd a ha φ hφ t ht p hp u hu C
  have : Fact (1 ≤ u) := ⟨hu⟩
  obtain ⟨N, hN⟩ := separation ha hφ C
  obtain ⟨L,hL,hl⟩ := uniform hφ
  let w := factor (-t)
  let W := ∑' n, w n
  let B := L * factor t (2*N)
  have hW : W < ∞ := (summable_dyadicWeight (neg_neg_of_pos ht)).tsum_ofReal_lt_top
  have hB : B < ∞ := ENNReal.mul_lt_top hL ENNReal.ofReal_lt_top
  refine ⟨B * (W * 2), ENNReal.mul_lt_top hB (ENNReal.mul_lt_top hW (by simp)), ?_⟩
  intro v hv A hA
  have hs := absolute v ht hu hA
  have hvsum := hs.of_norm
  refine ⟨hs,hvsum,?_⟩
  let b := fun j => factor t j * ‖v j‖ₑ
  let g := fun k => ∑' n, w n * (shiftRight b n k + b (k+n))
  have hg : eLpNorm g u Measure.count ≤ W * (2*A) :=
    sequenceNorm_weighted_shifts_le hu b w
  have sp : spatial (1 : Euclidean d → ℝ) p = volume := by
    have e : (fun x : Euclidean d => ENNReal.ofReal ((1 : Euclidean d → ℝ) x)) = 1 := by
      ext; simp
    simp only [spatial,weighted,e,withDensity_one,ite_self]
  unfold bSize
  simp only [sp]
  calc
    _ ≤ eLpNorm (fun k => B * g k) u Measure.count := by
      apply eLpNorm_mono_enorm StronglyMeasurable.of_discrete.aestronglyMeasurable
      intro k
      change factor t k * eLpNorm _ p volume ≤ B * g k
      have hz (j : ℕ) (hj : j < k-N) (x : Euclidean d) :
          blockFun φ (Tempered.regularLp (v j)) k x = 0 := by
        unfold blockFun
        apply hv j
        · exact (φ k).property.2.mul_left
        · intro ξ hξ
          apply notMem_tsupport_iff_eventuallyEq.mpr
          filter_upwards [hN j k (by omega) ξ hξ] with y hy
          change Complex.exp _ * (φ k).val y = 0
          rw [hy,mul_zero]
      rw [tail_eq v hvsum k (k-N) hz]
      refine (mul_le_mul_right ((young k _).trans (mul_le_mul_left (hl k) _)) _).trans ?_
      have htail := tsum_of_enorm_bounded (f := fun i : ℕ => v (i+(k-N)))
        (g := fun i => ‖v (i+(k-N))‖ₑ) ENNReal.summable.hasSum (fun _ => le_rfl)
      refine (mul_le_mul_right (mul_le_mul_right htail L) (factor t k)).trans ?_
      refine le_trans ?_ (mul_le_mul_right (offset_sum_le b w k) B)
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective
        (f := fun i => i+(k-N)) (fun _ _ e => Nat.add_right_cancel e)
        (fun j => B * (w (scaleOffset j k) * b j)))
      apply ENNReal.tsum_le_tsum
      intro i
      let j := i + (k-N)
      change factor t k * (L * ‖v j‖ₑ) ≤ B * (w (scaleOffset j k) * b j)
      refine (mul_le_mul_left (ratio ht (j := j) (N := N) (by unfold j; omega)) _).trans_eq ?_
      unfold B w b
      ac_rfl
    _ ≤ _ := by
      rw [eLpNorm_const_mul_ennreal StronglyMeasurable.of_discrete.aestronglyMeasurable]
      exact (mul_le_mul_right hg B).trans_eq (by ac_rfl)

end JointAnalysis.AN11.BallSum

theorem JointAnalysis.AN11.Diagonal.ballSum : ballSumType := JointAnalysis.AN11.BallSum.ballSum
