import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CoordinateSobolev
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
import MathGenome.Internal.FourierSobolev.P102.U4.SmoothDistributionPullback
import Mathlib.Analysis.Normed.Operator.Extend
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory TopologicalSpace
open P102.U4 (SmoothChart)
open scoped ContDiff
namespace JointExpansions.AN19.CoordinateSobolev
open SobolevCore
open private W synth R coord coord_eq norm_eq pos recover member from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore
open private J A onto ae_J from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevDensity
variable {n : ℕ} {U V : Opens (E n)}

def localMul (a : TestSpace V) (b : E n → ℂ) (hb : ContDiffOn ℝ ∞ b V) :
    TestSpace V := by
  have hs : tsupport (fun t => a t * b t) ⊆ V :=
    tsupport_mul_subset_left.trans a.tsupport_subset
  exact ⟨fun t => a t * b t, P102.U4.smoothZeroExtension n ℂ V _
    (a.contDiff.contDiffOn.mul hb) hs, a.hasCompactSupport.mul_right, hs⟩

def pull (F : SmoothChart U V) (a : TestSpace V) :
    SchwartzTests n →ₗ[ℂ] SchwartzTests n where
  toFun f :=
    let q := localMul a (f ∘ F.toFun) (f.smooth'.contDiffOn.comp F.smooth (Set.mapsTo_univ _ _))
    q.hasCompactSupport.toSchwartzMap q.contDiff
  map_add' f g := by
    ext x
    change a x * (f (F.toFun x) + g (F.toFun x)) = _ + _
    exact mul_add _ _ _
  map_smul' c f := by
    ext x
    change a x * (c * f (F.toFun x)) = c * (a x * f (F.toFun x))
    ring

lemma pull_apply (F : SmoothChart U V) (a : TestSpace V) (f : SchwartzTests n) (x : E n) :
    pull F a f x = a x * f (F.toFun x) := rfl

lemma transpose_pair (F : SmoothChart U V) (a : TestSpace V) (f φ : SchwartzTests n) :
    testPairing (pull F a f) φ =
    testPairing f (pull F.symm (F.transportTest a) φ) := by
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
    U.isOpen.measurableSet (fun y hy => (F.inv_hasFDerivAt hy).hasFDerivWithinAt)
    F.symm.injOn (fun x => pull F a f x * φ x)
  rw [F.inv_image] at hcov
  unfold testPairing euclideanVolume
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (V : Set (E n))) (by
    intro x hx
    rw [pull_apply, image_eq_zero_of_notMem_tsupport (fun h => hx (a.tsupport_subset h)),
      zero_mul, zero_mul]), hcov]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set (E n)))
    (f := fun x => f x * pull F.symm (F.transportTest a) φ x) (by
      intro x hx
      rw [pull_apply, SmoothChart.transportTest_apply, SmoothChart.transportFunction,
        Set.indicator_of_notMem hx, zero_mul, mul_zero])]
  apply setIntegral_congr_fun U.isOpen.measurableSet
  intro y hy
  simp only [pull_apply, SmoothChart.transportTest_apply, SmoothChart.transportFunction,
    Set.indicator_of_mem hy, SmoothChart.symm, F.right_inv y hy, SmoothChart.inverseJacobian,
    Complex.real_smul]
  ring

lemma denseJ (s : ℝ) : DenseRange (@J n s) := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure (E n))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  exact hd.comp (onto s).denseRange (SchwartzMap.toLpCLM ℝ ℂ 2 volume).continuous

lemma synthJ (s : ℝ) (f φ : SchwartzTests n) :
    synth s (J s f) φ = testPairing f φ := by
  obtain ⟨u,hu,hf⟩ := SobolevDensity.inclusion n s f
  have he : J s f = (hf.1.toLp _ : Hilbert n) := by
    apply Lp.ext
    exact (ae_J s f).trans hf.1.coeFn_toLp.symm
  rw [he, recover hf, hu]

lemma synth_cont (s : ℝ) (φ : SchwartzTests n) :
    Continuous (fun g : Hilbert n => synth s g φ) := by
  change Continuous (fun g : Hilbert n => R n g (W (-s) (inverseFourierSchwartz n φ)))
  exact (continuous_eval_const (W (-s) (inverseFourierSchwartz n φ))).comp (R n).continuous

def Estimate (F : SmoothChart U V) (s : ℝ) : Prop :=
  ∀ a : TestSpace V, ∃ C : ℝ, ∀ f : SchwartzTests n,
    ‖J s (pull F a f)‖ ≤ C * ‖J s f‖

lemma synthNorm (s : ℝ) (g : Hilbert n) :
    sobolevNorm (s := s) ⟨synth s g, member _ _⟩ = factor n * ‖g‖ := by
  have h : (⟨synth s g, member _ _⟩ : SobolevSpace n s) = coord s (factor n • g) := by
    apply Subtype.ext
    change synth s g = synth s ((factor n)⁻¹ • factor n • g)
    rw [inv_smul_smul₀ (pos n).ne']
  rw [h, norm_eq, Equiv.symm_apply_apply, norm_smul, Real.norm_of_nonneg (pos n).le]

theorem extendEstimate (F : SmoothChart U V) (s : ℝ) (h : Estimate F s) :
    BoundedPullback F s := by
  intro a b hb
  let c := localMul a (b ∘ F.toFun) (hb.comp F.smooth F.mapsTo)
  let e := (J (n := n) s).toLinearMap
  let L := e.comp ((pull F c).restrictScalars ℝ)
  let T := L.extendOfNorm e
  have hd : DenseRange e := denseJ s
  have ht (f : SchwartzTests n) : T (J s f) = J s (pull F c f) :=
    LinearMap.extendOfNorm_eq (f := L) hd (h c) f
  refine ⟨‖T‖, norm_nonneg _, fun u => ?_⟩
  obtain ⟨f,hf⟩ := u.property
  let g : Hilbert n := hf.1.toLp _
  have hu : u = ⟨synth s g, member _ _⟩ := Subtype.ext (recover hf).symm
  rw [hu]
  refine ⟨⟨synth s (T g),member _ _⟩, ?_, fun φ => ?_⟩
  · rw [synthNorm, synthNorm, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm g) (pos n).le
  let ψ := pull F.symm (F.transportTest c) φ
  refine ⟨ψ, fun y => ?_, ?_⟩
  · change F.transportFunction (fun x => a x * b (F.toFun x)) y * φ (F.invFun y) = _
    by_cases hy : y ∈ U
    · simp only [SmoothChart.transportFunction, Set.indicator_of_mem hy, F.right_inv y hy,
        Complex.real_smul]
      ring
    · simp [SmoothChart.transportFunction, hy]
  · apply congrFun (hd.equalizer ((synth_cont s φ).comp T.continuous) (synth_cont s ψ) ?_) g
    funext p
    change synth s (T (J s p)) φ = synth s (J s p) ψ
    rw [ht, synthJ, synthJ, transpose_pair]

lemma square (f : SchwartzTests n) :
    ‖f.toLp 2 volume‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  apply Complex.ofRealLI.injective
  simpa [← LinearIsometry.integral_comp_comm, inner_self_eq_norm_sq_to_K] using
    SchwartzMap.inner_toL2_toL2_eq f f volume

lemma physical (F : SmoothChart U V) (a : TestSpace V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : SchwartzTests n,
      ‖(pull F a f).toLp 2 volume‖ ≤ C * ‖f.toLp 2 volume‖ := by
  obtain ⟨M,hM⟩ := a.hasCompactSupport.exists_bound_of_continuous a.contDiff.continuous
  obtain ⟨N,hN⟩ := (F.transportTest a).hasCompactSupport.exists_bound_of_continuous
    (F.transportTest a).contDiff.continuous
  have hm := (norm_nonneg _).trans (hM 0)
  have hn := (norm_nonneg _).trans (hN 0)
  refine ⟨Real.sqrt (N*M), by positivity, fun f => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), square, square, ← integral_const_mul]
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
    U.isOpen.measurableSet (fun y hy => (F.inv_hasFDerivAt hy).hasFDerivWithinAt)
    F.symm.injOn (fun x => ‖pull F a f x‖ ^ 2)
  rw [F.inv_image] at hcov
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (V : Set (E n))) (by
    intro x hx
    simp [pull_apply, image_eq_zero_of_notMem_tsupport (show x ∉ tsupport a from
      fun h => hx (a.tsupport_subset h))]), hcov, ← integral_indicator U.isOpen.measurableSet]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun y => Set.indicator_nonneg (fun _ _ => by
      dsimp; positivity) _
  · exact ((memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp (f.memLp 2 volume)).const_mul _
  apply Filter.Eventually.of_forall
  intro y
  by_cases hy : y ∈ U
  · have h := hN y
    simp only [SmoothChart.transportTest_apply, SmoothChart.transportFunction,
      Set.indicator_of_mem hy, SmoothChart.inverseJacobian, norm_smul, Real.norm_eq_abs,
      abs_abs] at h
    rw [Set.indicator_of_mem hy, smul_eq_mul, pull_apply, F.right_inv y hy, norm_mul, mul_pow,
      ← mul_assoc, pow_two ‖a _‖, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul h (hM _) (norm_nonneg _) hn) (by positivity)
  · rw [Set.indicator_of_notMem hy]
    positivity

theorem estimateZero (F : SmoothChart U V) : Estimate F 0 := by
  obtain ⟨T,hT,_⟩ := FourierScale.plancherel n
  have he (f : SchwartzTests n) : J 0 f = T (f.toLp 2 volume) := by
    apply Lp.ext
    refine (ae_J 0 f).trans ?_
    rw [show sobolevWeight 0 (fourierSchwartz n f) = fourier f by
      rw [TemperedTransform.forward_apply]; funext x; simp [sobolevWeight]]
    exact
      (hT f (f.memLp 2 volume) f.integrable).1.symm
  intro a
  obtain ⟨C,hC,h⟩ := physical F a
  refine ⟨‖T.toContinuousLinearMap‖ * C * ‖T.symm.toContinuousLinearMap‖, fun f => ?_⟩
  rw [he, he, mul_assoc, mul_assoc]
  apply (T.toContinuousLinearMap.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (h f).trans
  apply mul_le_mul_of_nonneg_left _ hC
  simpa using T.symm.toContinuousLinearMap.le_opNorm (T (f.toLp 2 volume))

open LineDeriv
open private W_apply w from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore

def unitVec (j : Fin n) : E n := EuclideanSpace.single j 1
def diff (j : Fin n) (f : SchwartzTests n) : SchwartzTests n :=
  (-Complex.I) • ∂_{unitVec j} f

lemma diff_apply (j : Fin n) (f : SchwartzTests n) (x : E n) :
    diff j f x = D j f x := rfl

lemma integrableSquare (f : SchwartzTests n) : Integrable (fun x => ‖f x‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp (f.memLp 2 volume)

lemma stepSquare (s : ℝ) (f : SchwartzTests n) :
    ‖J (s+1) f‖ ^ 2 = ‖J s f‖ ^ 2 + ∑ j, ‖J s (diff j f)‖ ^ 2 := by
  have he (r : ℝ) (g : SchwartzTests n) : ‖J r g‖ ^ 2 = ∫ x, ‖A r g x‖ ^ 2 :=
    square (A r g)
  simp_rw [he]
  rw [← integral_finsetSum _ (fun j _ => integrableSquare (A s (diff j f))),
    ← integral_add (integrableSquare _) (integrable_finsetSum _ (fun j _ => integrableSquare _))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have h (j : Fin n) : A s (diff j f) x = (x j : ℂ) * A s f x := by
    simp only [A, ContinuousLinearMap.comp_apply, W_apply, TemperedTransform.forward_apply,
      show ⇑(diff j f) = D j f by rfl, (FourierScale.schwartz f).2.2.2.2.1 j x]
    ring
  have h' : A (s+1) f x = (rho x : ℂ) * A s f x := by
    have hp : 0 < rho x := by unfold rho; positivity
    simp only [A, ContinuousLinearMap.comp_apply, W_apply, w, Real.rpow_add hp,
      Real.rpow_one, Complex.ofReal_mul]
    ring
  simp only [h', h, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.sum_mul]
  rw [rho, Real.sq_sqrt (by positivity), EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, add_mul]

def cutDiff (a : TestSpace V) (j : Fin n) : TestSpace V := by
  have hs : tsupport (D j a) ⊆ tsupport a := by
    apply Set.Subset.trans _ (tsupport_fderiv_subset ℝ)
    apply closure_mono
    intro x hx
    simp only [Function.mem_support] at *
    exact fun he => hx (by simp [D, he])
  refine ⟨D j a, ?_, a.hasCompactSupport.of_isClosed_subset isClosed_closure hs,
    hs.trans a.tsupport_subset⟩
  exact contDiff_const.mul ((a.contDiff.fderiv_right (by simp)).clm_apply contDiff_const)

def chainCut (F : SmoothChart U V) (a : TestSpace V) (j i : Fin n) : TestSpace V :=
  localMul a (fun x => ((fderiv ℝ F.toFun x (unitVec j) i : ℝ) : ℂ)) (by
    have h : ContDiffOn ℝ ∞ (fun x => fderiv ℝ F.toFun x (unitVec j)) V :=
      (F.smooth.fderiv_of_isOpen V.isOpen (by simp)).clm_apply contDiffOn_const
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn h))

lemma chain (F : SmoothChart U V) (a : TestSpace V) (j : Fin n) (f : SchwartzTests n) :
    diff j (pull F a f) = pull F (cutDiff a j) f +
      ∑ i, pull F (chainCut F a j i) (diff i f) := by
  ext x
  rw [diff_apply, add_apply, sum_apply]
  by_cases hx : x ∈ V
  · have hd := (F.hasFDerivAt hx).differentiableAt
    have he (v : E n) : fderiv ℝ f (F.toFun x) v =
        ∑ i, (v i : ℂ) * fderiv ℝ f (F.toFun x) (unitVec i) := by
      have hsum : ∑ i, v i • unitVec i = v := by simpa [unitVec] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
      conv => lhs; rw [← hsum, map_sum]
      simp [map_smul, Complex.real_smul]
    change -Complex.I * fderiv ℝ (⇑a * (⇑f ∘ F.toFun)) x (unitVec j) =
      D j a x * f (F.toFun x) +
      ∑ i, a x * (fderiv ℝ F.toFun x (unitVec j) i : ℂ) * D i f (F.toFun x)
    rw [fderiv_mul (a.contDiff.differentiable (by simp) x) (f.differentiableAt.comp x hd),
      fderiv_comp x f.differentiableAt hd]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Function.comp_apply, he (fderiv ℝ F.toFun x (unitVec j)),
      D]
    rw [mul_add]
    simp only [Finset.mul_sum, unitVec]
    rw [add_comm]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intros
      ring
  · have hz (b : TestSpace V) : b x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (b.tsupport_subset h))
    have hs : tsupport (fderiv ℝ (pull F a f)) ⊆ V :=
      (tsupport_fderiv_subset ℝ).trans (tsupport_mul_subset_left.trans a.tsupport_subset)
    simp [D, image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (fderiv ℝ (pull F a f))
      from fun h => hx (hs h)), pull_apply, hz]

lemma stepLe (s : ℝ) (f : SchwartzTests n) :
    ‖J s f‖ ≤ ‖J (s+1) f‖ ∧ ∀ j, ‖J s (diff j f)‖ ≤ ‖J (s+1) f‖ := by
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [stepSquare]
    exact le_add_of_nonneg_right (by positivity)
  intro j
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [stepSquare]
  exact le_add_of_nonneg_of_le (sq_nonneg _)
    (Finset.single_le_sum (f := fun i => ‖J s (diff i f)‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j))

theorem estimateSucc (F : SmoothChart U V) (s : ℝ) (h : Estimate F s) :
    Estimate F (s+1) := by
  choose B hB using h
  let C := fun a => |B a|
  have bound (a : TestSpace V) (g f : SchwartzTests n) (hg : ‖J s g‖ ≤ ‖J (s+1) f‖) :
      ‖J s (pull F a g)‖ ≤ C a * ‖J (s+1) f‖ :=
    (hB a g).trans (mul_le_mul (le_abs_self _) hg (norm_nonneg _) (abs_nonneg _))
  intro a
  let K := fun j => C (cutDiff a j) + ∑ i, C (chainCut F a j i)
  have hd (f : SchwartzTests n) (j : Fin n) :
      ‖J s (diff j (pull F a f))‖ ≤ K j * ‖J (s+1) f‖ := by
    rw [chain, map_add, map_sum, show K j = _ + _ from rfl, add_mul, Finset.sum_mul]
    refine (norm_add_le _ _).trans (add_le_add (bound _ _ _ (stepLe s f).1)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
    exact bound _ _ _ ((stepLe s f).2 i)
  refine ⟨Real.sqrt (C a ^ 2 + ∑ j, K j ^ 2), fun f => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [stepSquare, mul_pow, Real.sq_sqrt (by positivity), add_mul, Finset.sum_mul]
  apply add_le_add
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (bound _ _ _ (stepLe s f).1) _
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hd f j) _

theorem estimateNat (F : SmoothChart U V) (k : ℕ) : Estimate F k := by
  induction k with
  | zero => simpa using estimateZero F
  | succ k ih => simpa using estimateSucc F k ih

open scoped ComplexConjugate
open private cancel from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SobolevCore

def conjugate (f : SchwartzTests n) : SchwartzTests n :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap f

def conjugateCut (a : TestSpace V) : TestSpace V := by
  have hs : tsupport (fun x => conj (a x)) ⊆ tsupport a := by
    apply closure_mono
    intro x hx
    exact fun h => hx (by simp [h])
  exact ⟨fun x => conj (a x), Complex.conjCLE.contDiff.comp a.contDiff,
    a.hasCompactSupport.of_isClosed_subset isClosed_closure hs, hs.trans a.tsupport_subset⟩

lemma dualPair (s : ℝ) (f g : SchwartzTests n) :
    testPairing f (conjugate g) =
    ((2 * (Real.pi : ℂ)) ^ n)⁻¹ * inner ℂ (J s g) (J (-s) f) := by
  obtain ⟨T,hT,h⟩ := FourierScale.plancherel n
  have e (u : SchwartzTests n) : T (u.toLp 2 volume) = (fourierSchwartz n u).toLp 2 volume := by
    apply Lp.ext
    refine (hT u (u.memLp 2 volume) u.integrable).1.trans ?_
    simpa only [TemperedTransform.forward_apply] using ((fourierSchwartz n u).coeFn_toLp 2 volume).symm
  have hp := h (f.toLp 2 volume) (g.toLp 2 volume)
  erw [e, e, hermitian, hermitian, SchwartzMap.inner_toL2_toL2_eq g f volume,
    SchwartzMap.inner_toL2_toL2_eq _ _ volume] at hp
  change (∫ x, f x * conj (g x)) = _ * inner ℂ ((A s g).toLp 2 volume) ((A (-s) f).toLp 2 volume)
  erw [SchwartzMap.inner_toL2_toL2_eq _ _ volume]
  refine Eq.trans ?_ (hp.trans ?_)
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by simp [RCLike.inner_apply]
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hc := cancel s x
  unfold w at hc
  simp only [A, ContinuousLinearMap.comp_apply, W_apply, RCLike.inner_apply, w, map_mul,
    Complex.conj_ofReal]
  linear_combination -(fourierSchwartz n f x * conj (fourierSchwartz n g x)) * hc

lemma adjointPair (F : SmoothChart U V) (a : TestSpace V) (s : ℝ) (f g : SchwartzTests n) :
    inner ℂ (J s g) (J (-s) (pull F a f)) =
    inner ℂ (J s (pull F.symm (conjugateCut (F.transportTest a)) g)) (J (-s) f) := by
  apply mul_left_cancel₀ (show ((2 * (Real.pi : ℂ)) ^ n)⁻¹ ≠ 0 by
    exact inv_ne_zero (pow_ne_zero _ (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))))
  rw [← dualPair, ← dualPair, transpose_pair]
  congr 1
  funext y
  change F.transportTest a y * conj (g (F.invFun y)) =
    conj (conj (F.transportTest a y) * g (F.invFun y))
  simp

theorem estimateNeg (F : SmoothChart U V) (s : ℝ) (h : Estimate F.symm s) :
    Estimate F (-s) := by
  intro a
  let b := conjugateCut (F.transportTest a)
  obtain ⟨C,hC⟩ := h b
  refine ⟨|C|, fun f => ?_⟩
  obtain ⟨g,hg⟩ := onto s (A (-s) (pull F a f))
  have eg : J s g = J (-s) (pull F a f) := congrArg (fun p : SchwartzTests n => p.toLp 2 volume) hg
  have hp := adjointPair F a s f g
  rw [eg] at hp
  by_cases hz : ‖J s g‖ = 0
  · rw [← eg, hz]
    positivity
  have hpos : 0 < ‖J (-s) (pull F a f)‖ := by
    rw [← eg]
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  apply le_of_mul_le_mul_left _ hpos
  have hn := congrArg norm hp
  simp only [inner_self_eq_norm_sq_to_K, Complex.norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at hn
  rw [← sq, hn]
  apply (norm_inner_le_norm _ _).trans
  rw [← eg, ← mul_assoc, mul_comm _ |C|]
  exact mul_le_mul_of_nonneg_right ((hC g).trans
    (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) (norm_nonneg _)

/- Real interpolation on the Fourier side, following the weighted L² argument
   of Chandler-Wilde, Hewett and Moiola (arXiv:1404.3599, Theorem 3.1).
   We use the minimum of the two squared weights and logarithmic scale t.
   A smooth split within a factor two of the crossing point keeps both
   pieces Schwartz, at the expense of an absolute constant. -/
section Interpolation
open Real (exp log)
def profile (r t : ℝ) := min (exp (2*r*t)) (exp (2*(r-1)*t))
lemma profile_int {r : ℝ} (hr : 0 < r) (hr' : r < 1) : Integrable (profile r) := by
  have hc : Continuous (profile r) := by unfold profile; fun_prop
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · apply (integrableOn_exp_mul_Iic (show 0 < 2*r by positivity) 0).mono'
      hc.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ profile r x by unfold profile; positivity)]
      exact min_le_left _ _
  · apply (integrableOn_exp_mul_Ioi (show 2*(r-1) < 0 by linarith) 0).mono'
      hc.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ profile r x by unfold profile; positivity)]
      exact min_le_right _ _

def energy (k r : ℝ) (f : SchwartzTests n) (t : ℝ) (x : E n) :=
  min (exp (2*r*t) * ‖A k f x‖ ^ 2) (exp (2*(r-1)*t) * ‖A (k+1) f x‖ ^ 2)

lemma energy_nonneg (k r : ℝ) (f : SchwartzTests n) (t : ℝ) (x : E n) :
    0 ≤ energy k r f t x := by unfold energy; positivity

lemma energy_int (k r : ℝ) (f : SchwartzTests n) (t : ℝ) : Integrable (energy k r f t) := by
  apply ((integrableSquare (A k f)).const_mul (exp (2*r*t))).mono'
    (show Continuous (energy k r f t) by unfold energy; fun_prop).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (energy_nonneg _ _ _ _ _)]
    exact min_le_left _ _

lemma scaled (k r : ℝ) (f : SchwartzTests n) (x : E n) :
    ‖A (k+r) f x‖ ^ 2 = exp (2*r*log (rho x)) * ‖A k f x‖ ^ 2 := by
  have hp : 0 < rho x := by unfold rho; positivity
  have he : A (k+r) f x = (exp (log (rho x)*r) : ℂ) * A k f x := by
    simp only [A, ContinuousLinearMap.comp_apply, W_apply, w, Real.rpow_add hp,
      ← Real.rpow_def_of_pos hp, Complex.ofReal_mul]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
    sq (exp _), ← Real.exp_add]
  ring_nf

lemma energy_eq (k r : ℝ) (f : SchwartzTests n) (t : ℝ) (x : E n) :
    energy k r f t x = profile r (t - log (rho x)) * ‖A (k+r) f x‖ ^ 2 := by
  rw [energy, profile, min_mul_of_nonneg _ _ (sq_nonneg _), scaled k r, scaled k 1]
  simp only [← mul_assoc, ← Real.exp_add]
  ring_nf

lemma integrated (k r : ℝ) (hr : 0 < r) (hr' : r < 1) (f : SchwartzTests n) :
    Integrable (fun t => ∫ x, energy k r f t x) ∧
    (∫ t, ∫ x, energy k r f t x) = (∫ t, profile r t) * ‖J (k+r) f‖ ^ 2 := by
  have he (x : E n) : (∫ t, energy k r f t x) =
      (∫ t, profile r t) * ‖A (k+r) f x‖ ^ 2 := by
    simp_rw [energy_eq]
    rw [integral_mul_const, integral_sub_right_eq_self]
  have hi : Integrable (Function.uncurry (energy k r f)) (volume.prod volume) := by
    have hc : Continuous (Function.uncurry (energy k r f)) := by
      unfold Function.uncurry energy
      fun_prop
    apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
    constructor
    · apply Filter.Eventually.of_forall
      intro x
      simp only [Function.uncurry, energy_eq]
      exact ((profile_int hr hr').comp_sub_right _).mul_const _
    · simp only [Function.uncurry, Real.norm_of_nonneg (energy_nonneg _ _ _ _ _), he]
      exact (integrableSquare _).const_mul _
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  simp_rw [he]
  rw [integral_const_mul, ← square]
  rfl

lemma energy_factor (k r : ℝ) (f : SchwartzTests n) (t : ℝ) (x : E n) :
    energy k r f t x = min (exp (2*r*t)) (exp (2*(r-1)*t) * rho x ^ 2) * ‖A k f x‖^2 := by
  have hp : 0 < rho x := by unfold rho; positivity
  rw [energy, scaled k 1, min_mul_of_nonneg _ _ (sq_nonneg _), mul_assoc,
    show 2*1*log (rho x) = log (rho x) + log (rho x) by ring,
    Real.exp_add, Real.exp_log hp, sq (rho x)]
  simp only [mul_assoc]

lemma energy_add (k r : ℝ) (f g : SchwartzTests n) (t : ℝ) (x : E n) :
    energy k r (f+g) t x ≤ 2 * (exp (2*r*t) * ‖A k f x‖^2 +
      exp (2*(r-1)*t) * ‖A (k+1) g x‖^2) := by
  apply le_trans (b := 2 * (energy k r f t x + energy k r g t x))
  · simp only [energy_factor, map_add, add_apply]
    rw [← mul_add, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    nlinarith [sq_nonneg (‖A k f x‖ - ‖A k g x‖)]
  exact mul_le_mul_of_nonneg_left (add_le_add (min_le_left _ _) (min_le_right _ _)) (by norm_num)

def low (t : ℝ) (x : E n) := Real.smoothTransition (2 - exp (-t) * rho x)

lemma splitLow (t k : ℝ) (f : SchwartzTests n) :
    ∃ g : SchwartzTests n, ∀ x, A k g x = (low t x : ℂ) * A k f x := by
  have hρ : ContDiff ℝ ∞ (@rho n) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun x => by positivity)
  have hl : ContDiff ℝ ∞ (@low n t) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul hρ))
  let p := fun x => (low t x : ℂ) * A k f x
  have hc : HasCompactSupport p := by
    apply (isCompact_closedBall (0 : E n) (2 / exp (-t))).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ (Real.exp_pos _), mul_comm]
    by_contra! h
    have hh : ‖x‖ ≤ rho x := by
      unfold rho
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hz : low t x = 0 :=
      Real.smoothTransition.zero_of_nonpos (by
        linarith [mul_le_mul_of_nonneg_left hh (Real.exp_pos (-t)).le])
    exact hx (by simp [p, hz])
  obtain ⟨g,hg⟩ := onto k (hc.toSchwartzMap ((Complex.ofRealCLM.contDiff.comp hl).mul (A k f).smooth'))
  exact ⟨g, fun x => by rw [hg]; rfl⟩

lemma scalarSplit (z : ℝ) (hz : 0 ≤ z) :
    let c := Real.smoothTransition (2-z)
    (1-c)^2 ≤ min 1 (z^2) ∧ z^2*c^2 ≤ 4 * min 1 (z^2) := by
  intro c
  have hc : 0 ≤ c := Real.smoothTransition.nonneg _
  have hc' : c ≤ 1 := Real.smoothTransition.le_one _
  have hc2 : c^2 ≤ 1 := by nlinarith
  constructor
  · apply le_min
    · nlinarith
    by_cases h : z ≤ 1
    · rw [show c = 1 from Real.smoothTransition.one_of_one_le (by linarith)]
      nlinarith
    nlinarith
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  have hh := mul_le_mul_of_nonneg_left hc2 (sq_nonneg z)
  apply le_min
  · by_cases h : 2 ≤ z
    · rw [show c = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]
      norm_num
    nlinarith
  nlinarith

lemma weightedStep (k r t : ℝ) (f : SchwartzTests n) (x : E n) :
    exp (2*(r-1)*t) * ‖A (k+1) f x‖^2 =
    exp (2*r*t) * (exp (-t)*rho x)^2 * ‖A k f x‖^2 := by
  have hp : 0 < rho x := by unfold rho; positivity
  rw [scaled k 1, ← mul_assoc, ← Real.exp_add, mul_pow, sq (exp (-t)), sq (rho x),
    ← Real.exp_log hp, Real.log_exp, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  ring_nf

lemma splitPoint (k r t : ℝ) (f g : SchwartzTests n) (x : E n)
    (hg : A k g x = (low t x : ℂ) * A k f x) :
    exp (2*r*t) * ‖A k (f-g) x‖^2 ≤ energy k r f t x ∧
    exp (2*(r-1)*t) * ‖A (k+1) g x‖^2 ≤ 4 * energy k r f t x := by
  have hp : 0 < rho x := by unfold rho; positivity
  have hc : 0 ≤ low t x := Real.smoothTransition.nonneg _
  have hd : low t x ≤ 1 := Real.smoothTransition.le_one _
  have hs : (1-low t x)^2 ≤ min 1 ((exp (-t)*rho x)^2) ∧
      (exp (-t)*rho x)^2 * low t x ^ 2 ≤ 4 * min 1 ((exp (-t)*rho x)^2) :=
    scalarSplit _ (by positivity)
  have he : energy k r f t x =
      exp (2*r*t) * min 1 ((exp (-t)*rho x)^2) * ‖A k f x‖^2 := by
    rw [energy, weightedStep, mul_min_of_nonneg _ _ (Real.exp_pos _).le,
      mul_one, min_mul_of_nonneg _ _ (sq_nonneg _)]
  rw [he, weightedStep, map_sub, sub_apply, hg, ← one_sub_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hc,
    Real.norm_of_nonneg (sub_nonneg.mpr hd), mul_pow, mul_pow (low t x)]
  constructor
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.1 (Real.exp_pos _).le)
      (sq_nonneg _)
  · convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2
      (Real.exp_pos (2*r*t)).le) (sq_nonneg ‖A k f x‖) using 1 <;> ring

lemma normSquare (k : ℝ) (f : SchwartzTests n) :
    ‖J k f‖^2 = ∫ x, ‖A k f x‖^2 := square _

lemma splitIntegral (k r t : ℝ) (f : SchwartzTests n) :
    ∃ g : SchwartzTests n,
      exp (2*r*t) * ‖J k (f-g)‖^2 ≤ (∫ x, energy k r f t x) ∧
      exp (2*(r-1)*t) * ‖J (k+1) g‖^2 ≤ 4 * (∫ x, energy k r f t x) := by
  obtain ⟨g,hg⟩ := splitLow t k f
  have h (x : E n) := splitPoint k r t f g x (hg x)
  refine ⟨g, ?_, ?_⟩
  · rw [normSquare, ← integral_const_mul]
    exact integral_mono ((integrableSquare _).const_mul _) (energy_int _ _ _ _)
      (fun x => (h x).1)
  · rw [normSquare, ← integral_const_mul, ← integral_const_mul]
    exact integral_mono ((integrableSquare _).const_mul _) ((energy_int _ _ _ _).const_mul _)
      (fun x => (h x).2)

lemma addIntegral (k r t : ℝ) (f g : SchwartzTests n) :
    (∫ x, energy k r (f+g) t x) ≤
      2 * (exp (2*r*t) * ‖J k f‖^2 + exp (2*(r-1)*t) * ‖J (k+1) g‖^2) := by
  have h₁ := (integrableSquare (A k f)).const_mul (exp (2*r*t))
  have h₂ := (integrableSquare (A (k+1) g)).const_mul (exp (2*(r-1)*t))
  have h := integral_mono (energy_int k r (f+g) t) ((h₁.add h₂).const_mul 2)
    (energy_add k r f g t)
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add h₁ h₂, integral_const_mul, integral_const_mul] at h
  rwa [normSquare, normSquare]

lemma endpointCost {F : SmoothChart U V} {a : TestSpace V} {k C : ℝ}
    (h : ∀ f : SchwartzTests n, ‖J k (pull F a f)‖ ≤ C * ‖J k f‖)
    (f : SchwartzTests n) {d z : ℝ} (hd : 0 ≤ d) (hz : d * ‖J k f‖^2 ≤ z) :
    d * ‖J k (pull F a f)‖^2 ≤ C^2 * z := by
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h f) 2) hd).trans
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)

theorem interpolate (F : SmoothChart U V) (k r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (h₀ : Estimate F k) (h₁ : Estimate F (k+1)) : Estimate F (k+r) := by
  intro a
  obtain ⟨C,hC⟩ := h₀ a
  obtain ⟨B,hB⟩ := h₁ a
  let M := 2 * (C^2 + B^2*4)
  have hm : 0 ≤ M := by unfold M; positivity
  refine ⟨Real.sqrt M, fun f => ?_⟩
  have h (t : ℝ) : (∫ x, energy k r (pull F a f) t x) ≤ M * (∫ x, energy k r f t x) := by
    obtain ⟨g,hg,hg'⟩ := splitIntegral k r t f
    have ha := addIntegral k r t (pull F a (f-g)) (pull F a g)
    rw [← map_add, sub_add_cancel] at ha
    apply ha.trans
    unfold M
    rw [mul_assoc 2 (C^2 + B^2*4), add_mul, mul_assoc (B^2)]
    exact mul_le_mul_of_nonneg_left (add_le_add
      (endpointCost hC _ (Real.exp_pos _).le hg)
      (endpointCost hB _ (Real.exp_pos _).le hg')) (by norm_num)
  obtain ⟨hi,he⟩ := integrated k r hr hr' f
  obtain ⟨hi',he'⟩ := integrated k r hr hr' (pull F a f)
  have bound := integral_mono hi' (hi.const_mul M) h
  rw [he', integral_const_mul, he, mul_left_comm M] at bound
  have hp : 0 < ∫ t, profile r t :=
    integral_pos_of_integrable_nonneg_nonzero (by unfold profile; fun_prop)
      (profile_int hr hr') (fun x => by change 0 ≤ profile r x; unfold profile; positivity)
      (x := 0) (by simp [profile])
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hm]
  exact le_of_mul_le_mul_left bound hp

end Interpolation

theorem estimateNonneg (F : SmoothChart U V) (s : ℝ) (hs : 0 ≤ s) : Estimate F s := by
  let k := ⌊s⌋₊
  have hk : (k : ℝ) ≤ s := Nat.floor_le hs
  rcases hk.eq_or_lt with h|h
  · rw [← h]
    exact estimateNat F k
  have h' : s < (k : ℝ) + 1 := Nat.lt_floor_add_one s
  simpa using interpolate F k (s-k) (by linarith) (by linarith)
    (estimateNat F k) (estimateSucc F _ (estimateNat F k))

theorem estimateReal (F : SmoothChart U V) (s : ℝ) : Estimate F s := by
  rcases le_total 0 s with h|h
  · exact estimateNonneg F s h
  simpa using estimateNeg F (-s) (estimateNonneg F.symm _ (neg_nonneg.mpr h))

theorem coordinates : Expected.coordinates := by
  intro n U V F s
  exact ⟨extendEstimate F s (estimateReal F s), extendEstimate F.symm s (estimateReal F.symm s)⟩

end JointExpansions.AN19.CoordinateSobolev
