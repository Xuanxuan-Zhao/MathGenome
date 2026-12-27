import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ScaledKernels
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D02_01
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
open Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open P102.Specs.U3 (Test WeakTempered)
open AN06.Fourier
open Specs.JointAnalysis.AN11.Diagonal
open Specs.JointAnalysis.AN11.ScaledKernels
namespace JointAnalysis.AN11.ScaledKernels
variable {d : ℕ}

theorem action : actionType := by
  intro d φ u j
  refine ⟨Diagonal.block_representation φ u j, fun η => rfl, ?_⟩
  intro x
  let phase := fun ξ : Euclidean d =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫ : ℂ))
  have hs : ContDiff ℝ (↑(⊤ : ℕ∞)) phase := by
    have h : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun ξ : Euclidean d => ⟪x, ξ⟫) :=
      contDiff_const.inner ℝ contDiff_id
    exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).cexp
  let ψ := ((φ j).property.2.mul_left (f := phase)).toSchwartzMap (hs.mul (φ j).property.1)
  refine ⟨schwartzFourier d ψ, ?_, rfl⟩
  intro y
  rw [kernel, schwartzFourier_apply, schwartzFourierInv_apply,
    integralFourier_apply, integralFourierInv_apply]
  apply integral_congr_ae
  filter_upwards with ξ
  change phase ξ * (φ j).val ξ * _ = (φ j).val ξ * _
  unfold phase
  rw [mul_comm _ ((φ j).val ξ), mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [dot, Specs.AN06.Fourier.dot, inner_sub_left, Complex.ofReal_sub,
    show ⟪ξ,y⟫ = ⟪y,ξ⟫ from real_inner_comm _ _]
  ring

theorem reproduce : reproduceType := by
  intro d hd a ha C j m hm u hu
  let n := rescale a j m
  rw [Tempered.multiplier_apply, ContinuousLinearEquiv.symm_apply_eq]
  ext φ
  rw [Tempered.multiply_apply, ← sub_eq_zero, ← map_sub]
  apply hu
  intro x hx
  let t := (2 : ℝ)^j
  have ht : 0 < t := by unfold t; positivity
  have he : rho a (dilation a t⁻¹ x) ≤ C := by
    rw [Diagonal.homogeneous ha (inv_pos.mpr ht), inv_mul_le_iff₀ ht, mul_comm t]
    exact hx
  have hn : n.val.HasTemperateGrowth :=
    (n.property.2.toSchwartzMap n.property.1).hasTemperateGrowth
  filter_upwards [((dilation a t⁻¹).continuous_of_finiteDimensional.tendsto x).eventually
    (hm _ he)] with y hy
  change SchwartzMap.smulLeftCLM ℂ n.val φ y - φ y = 0
  change n.val y = 1 at hy
  rw [Tempered.schwartzMultiply_apply hn, hy, one_mul, sub_self]

theorem cutoff : cutoffType := by
  intro d a ha C
  let R := max C 1
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let b := Real.sqrt (∑ i, (R ^ a i)^2)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  let f : ContDiffBump (0 : Euclidean d) := ⟨b+1,b+2,by linarith,by linarith⟩
  refine ⟨⟨Complex.ofReal ∘ f, Complex.ofRealCLM.contDiff.comp f.contDiff,
    f.hasCompactSupport.comp_left Complex.ofReal_zero⟩, ?_⟩
  intro x hx
  have h : ‖x‖ ≤ b := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    have hi : 0 < a i := lt_of_lt_of_le zero_lt_one (ha i)
    have he : |x i| ^ (1 / a i) ≤ R :=
      (le_ciSup (Set.finite_range (fun k => |x k| ^ (1 / a k))).bddAbove i).trans
        (hx.trans (le_max_left _ _))
    have H := Real.rpow_le_rpow (by positivity) he hi.le
    rw [← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hi.ne', Real.rpow_one] at H
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using H) _
  have hx' : x ∈ Metric.ball 0 f.rIn := mem_ball_zero_iff.mpr
    (show ‖x‖ < b+1 by linarith)
  filter_upwards [f.eventuallyEq_one_of_mem_ball hx'] with y hy
  change f y = 1 at hy
  exact congrArg Complex.ofReal hy |>.trans Complex.ofReal_one

lemma dilate_cancel (a : Axis d) {t : ℝ} (ht : 0 < t) (x : Euclidean d) :
    dilation a t⁻¹ (dilation a t x) = x := by
  ext i
  change (t⁻¹)^a i * (t^a i * x i) = x i
  rw [Real.inv_rpow ht.le, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos ht _).ne']

theorem scaling : scalingType := by
  intro d a j m x
  let t := (2 : ℝ)^j
  have ht : 0 < t := by unfold t; positivity
  let A := (dilation a t).toContinuousLinearMap
  have hi : Function.Injective A := Function.LeftInverse.injective
    (show Function.LeftInverse (dilation a t⁻¹) A from dilate_cancel a ht)
  have hs : Function.Surjective A := by
    intro y
    refine ⟨dilation a t⁻¹ y, ?_⟩
    simpa [A] using dilate_cancel a (inv_pos.mpr ht) y
  have hd : |A.det| = t ^ Q a := by
    change |LinearMap.det (dilation a t)| = _
    rw [Diagonal.determinant a ht, abs_of_pos (Real.rpow_pos_of_pos ht _)]
  have hp (ξ : Euclidean d) : dot x (A ξ) = dot (dilation a t x) ξ := by
    simp only [dot, Specs.AN06.Fourier.dot, PiLp.inner_apply, RCLike.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    change t ^ a i * ξ i * star (x i) = ξ i * star (t ^ a i * x i)
    simp only [star_trivial]
    ring
  rw [kernel, kernel, schwartzFourierInv_apply, schwartzFourierInv_apply,
    integralFourierInv_apply, integralFourierInv_apply]
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (f := A) (f' := fun _ => A) (fun x _ => A.hasFDerivAt.hasFDerivWithinAt)
    hi.injOn (fun ξ => (rescale a j m).val ξ *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (dot x ξ : ℝ)))
  rw [Set.image_univ, hs.range_eq, setIntegral_univ, setIntegral_univ] at h
  have hm (ξ : Euclidean d) : (rescale a j m).val (A ξ) = m.val ξ :=
    congrArg m.val (dilate_cancel a ht ξ)
  simp only [hd, hm, hp, integral_smul] at h
  exact h

private def combined (a : Axis d) (m n : Symbol d) (r : ℤ) : Symbol d :=
  ⟨m.val * (n.val ∘ dilation a ((2 : ℝ)^r)),
    m.property.1.mul (n.property.1.comp
      (dilation a ((2 : ℝ)^r)).toContinuousLinearMap.contDiff), m.property.2.mul_right⟩

lemma composition (a : Axis d) (m n : Symbol d) (j k : ℕ) :
    product (rescale a j m) (rescale a k n) =
      rescale a j (combined a m n ((j : ℤ) - k)) := by
  apply Subtype.ext
  funext x
  change m.val _ * n.val (dilation a ((2 : ℝ)^k)⁻¹ x) =
    m.val (dilation a ((2 : ℝ)^j)⁻¹ x) *
      n.val (dilation a ((2 : ℝ)^((j : ℤ)-k)) (dilation a ((2 : ℝ)^j)⁻¹ x))
  apply congrArg (fun z => m.val (dilation a ((2 : ℝ)^j)⁻¹ x) * n.val z)
  ext i
  change ((2 : ℝ)^k)⁻¹ ^ a i * x i =
    ((2 : ℝ)^((j : ℤ)-k)) ^ a i * (((2 : ℝ)^j)⁻¹ ^ a i * x i)
  rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast,
    div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]

theorem uniform : uniformType := by
  intro d a m n B p
  obtain ⟨C,hC⟩ := ((Set.finite_Icc (-(B : ℤ)) B).image
    (fun r => p (kernel (combined a m n r)))).bddAbove
  refine ⟨C, fun j k hjk => ⟨kernel (combined a m n ((j : ℤ)-k)), ?_, ?_⟩⟩
  · exact hC ⟨(j : ℤ)-k, ⟨by omega, by omega⟩, rfl⟩
  · rw [composition]
    exact scaling _ _ _

open scoped NNReal
open SchwartzMap

private lemma contraction {a : Axis d} (ha : Valid a) {t : ℝ} (ht : 1 ≤ t) :
    ‖(dilation a t⁻¹).toContinuousLinearMap‖ ≤ t⁻¹ := by
  have hp : 0 < t := zero_lt_one.trans_le ht
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖dilation a t⁻¹ x‖ ≤ _
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  conv_rhs => lhs; rw [← Real.sqrt_sq (inv_nonneg.mpr hp.le)]
  rw [← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  change ‖t⁻¹ ^ a i * x i‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ ht) (ha i)) (norm_nonneg _)

private lemma derivativeBound {a : Axis d} (ha : Valid a) (m : Symbol d)
    {δ : ℝ} (hδ : 0 < δ) (hm : ∀ x ∈ Metric.ball 0 δ, m.val x = 0)
    (N i : ℕ) : ∃ C : ℝ≥0, ∀ (j : ℕ) (x : Euclidean d),
    ((2 : ℝ)^j)^N * ‖iteratedFDeriv ℝ i (rescale a j m).val x‖ ≤ C * ‖x‖^N := by
  let g := m.property.2.toSchwartzMap m.property.1
  let M := SchwartzMap.seminorm ℂ 0 i g
  have hM : 0 ≤ M := apply_nonneg _ _
  refine ⟨⟨δ⁻¹ ^ N * M, by positivity⟩, ?_⟩
  intro j x
  let t := (2 : ℝ)^j
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have ht' := zero_lt_one.trans_le ht
  let A := (dilation a t⁻¹).toContinuousLinearMap
  have hA : ‖A‖ ≤ t⁻¹ := contraction ha ht
  change t^N * ‖iteratedFDeriv ℝ i (m.val ∘ A) x‖ ≤ δ⁻¹ ^ N * M * ‖x‖^N
  by_cases hx : A x ∈ Metric.ball 0 δ
  · have hz : m.val ∘ A =ᶠ[𝓝 x] 0 :=
      (A.continuous.tendsto x).eventually (Metric.isOpen_ball.eventually_mem hx |>.mono hm)
    rw [(hz.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero]
    simp only [Pi.zero_apply, norm_zero, mul_zero]
    positivity
  have hx' : δ ≤ ‖A x‖ := le_of_not_gt (fun h => hx (mem_ball_zero_iff.mpr h))
  have he : t ≤ δ⁻¹ * ‖x‖ := by
    rw [le_inv_mul_iff₀ hδ, mul_comm δ]
    apply (le_inv_mul_iff₀ ht').mp
    exact hx'.trans ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
  have hd : ‖iteratedFDeriv ℝ i (m.val ∘ A) x‖ ≤ M := by
    rw [A.iteratedFDeriv_comp_right m.property.1 x (by exact_mod_cast le_top)]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans
      (norm_iteratedFDeriv_le_seminorm ℂ g i (A x))
    rw [Finset.prod_const]
    exact pow_le_one₀ (norm_nonneg _) (hA.trans (inv_le_one_of_one_le₀ ht))
  calc
    _ ≤ (δ⁻¹ * ‖x‖)^N * M := by gcongr
    _ = _ := by rw [mul_pow]; ring

private lemma sum_eval (s : Finset ℕ) (p : ℕ → Seminorm ℂ (Test d)) (x : Test d) :
    (∑ i ∈ s, p i) x = ∑ i ∈ s, p i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private def Decays (a : Axis d) (m : Symbol d) (N : ℕ) (p : Seminorm ℂ (Test d)) : Prop :=
  ∃ q : Seminorm ℂ (Test d), Continuous q ∧ ∀ (j : ℕ) (φ : Test d),
    p (SchwartzMap.smulLeftCLM ℂ (rescale a j m).val φ) ≤ (((2 : ℝ)^j)^N)⁻¹ * q φ

private lemma nativeDecay {a : Axis d} (ha : Valid a) (m : Symbol d)
    (hm : ∀ᶠ x in 𝓝 0, m.val x = 0) (N k n : ℕ) :
    Decays a m N (SchwartzMap.seminorm ℂ k n) := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hm
  choose C hC using derivativeBound ha m hδ (fun x hx => h hx) N
  let q : ℕ → Seminorm ℂ (Test d) := fun i =>
    ((n.choose i : ℝ≥0) * C i) • SchwartzMap.seminorm ℂ (k+N) (n-i)
  refine ⟨∑ i ∈ Finset.range (n+1), q i, ?_, ?_⟩
  · simp only [continuous_iff_continuousAt]
    intro φ
    change ContinuousAt (fun x => (∑ i ∈ Finset.range (n+1), q i) x) φ
    simp_rw [sum_eval]
    apply Continuous.continuousAt
    apply continuous_finsetSum
    intro i _
    have hc := (schwartz_withSeminorms ℂ (Euclidean d) ℂ).continuous_seminorm (k+N,n-i)
    exact continuous_const.mul hc
  intro j φ
  have hp : 0 ≤ (∑ i ∈ Finset.range (n+1), q i) φ := apply_nonneg _ _
  apply seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  let b := rescale a j m
  have hb : b.val.HasTemperateGrowth := (b.property.2.toSchwartzMap b.property.1).hasTemperateGrowth
  rw [SchwartzMap.smulLeftCLM_apply hb, sum_eval]
  simp only [smul_eq_mul]
  have ht := norm_iteratedFDeriv_mul_le b.property.1 (φ.smooth ⊤) x
    (n := n) (by exact_mod_cast le_top)
  apply (mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg x) k)).trans
  rw [le_inv_mul_iff₀ (by positivity), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h1 := hC i j x
  have h2 := SchwartzMap.le_seminorm ℂ (k+N) (n-i) φ x
  change _ ≤ (↑((n.choose i : ℝ≥0) * C i) : ℝ) * SchwartzMap.seminorm ℂ (k+N) (n-i) φ
  rw [NNReal.coe_mul, NNReal.coe_natCast]
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (n.choose i : ℝ) * C i))
  rw [pow_add]
  convert mul_le_mul_of_nonneg_left h1
    (by positivity : 0 ≤ ‖x‖^k * (n.choose i : ℝ) * ‖iteratedFDeriv ℝ (n-i) φ x‖) using 1 <;>
      (try dsimp [b]) <;> ring

private lemma generalDecay {a : Axis d} (ha : Valid a) (m : Symbol d)
    (hm : ∀ᶠ x in 𝓝 0, m.val x = 0) (N : ℕ) (p : Seminorm ℂ (Test d))
    (hp : Continuous p) : Decays a m N p := by
  refine Seminorm.induction_sup_of_continuous (schwartz_withSeminorms ℂ (Euclidean d) ℂ)
    (motive := Decays a m N) (fun i => nativeDecay ha m hm N i.1 i.2) ?_ ?_ ?_ ?_ hp
  · exact ⟨0, continuous_const, by intros; simp⟩
  · rintro r s ⟨q,hq,H⟩ ⟨q',hq',H'⟩
    refine ⟨q ⊔ q', hq.max hq', fun j φ => ?_⟩
    rw [Seminorm.sup_apply, Seminorm.sup_apply]
    exact max_le ((H j φ).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
      ((H' j φ).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)))
  · rintro r s h ⟨q,hq,H⟩
    exact ⟨q,hq,fun j φ => (h _).trans (H j φ)⟩
  · rintro r C ⟨q,hq,H⟩
    refine ⟨C • q, continuous_const.mul hq, fun j φ => ?_⟩
    rw [smul_apply, smul_apply, NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
      mul_left_comm _ (C : ℝ)]
    exact mul_le_mul_of_nonneg_left (H j φ) C.coe_nonneg

theorem rapid : rapidType := by
  intro d a ha m hm p hp N
  let F := schwartzFourier d
  obtain ⟨q,hq,H⟩ := generalDecay ha m hm N (p.comp F.toLinearEquiv.toLinearMap)
    (hp.comp F.continuous)
  exact ⟨q.comp F.symm.toLinearEquiv.toLinearMap, hq.comp F.symm.continuous,
    fun j φ => H j (F.symm φ)⟩

end JointAnalysis.AN11.ScaledKernels
