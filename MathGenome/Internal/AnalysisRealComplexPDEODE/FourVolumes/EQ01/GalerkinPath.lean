import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.GalerkinPath
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.MatrixTime
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

noncomputable section
namespace FourVolumes.EQ01.GalerkinPath
open Forms.Spec Triple.Spec MeasureTheory Set Filter
open scoped ENNReal
set_option maxHeartbeats 250000

variable {𝕜 V H : Type} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {m : ℕ}
  (i : HilbertTriple 𝕜 V H) (e : Fin m → V)

private def synth : (Fin m → 𝕜) →L[𝕜] V :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight (e j)

private def coord : V →L[𝕜] (Fin m → 𝕜) :=
  ContinuousLinearMap.pi fun j => (innerSL 𝕜 (i.val (e j))).comp i.val

omit [CompleteSpace V] in
private lemma synth_apply (x : Fin m → 𝕜) :
    synth e x = ∑ j, x j • e j := by
  simp [synth]

omit [CompleteSpace V] in
private lemma synth_mem (x : Fin m → 𝕜) :
    synth e x ∈ Submodule.span 𝕜 (range e) := by
  rw [synth_apply]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

variable (ho : Orthonormal 𝕜 (fun j => i.val (e j)))
include ho in
private lemma leftInv (x : Fin m → 𝕜) : coord i e (synth e x) = x := by
  funext j
  change inner 𝕜 (i.val (e j)) (i.val (synth e x)) = _
  have h : ∀ k, inner 𝕜 (i.val (e j)) (i.val (e k)) = if j = k then 1 else 0 :=
    orthonormal_iff_ite.mp ho j
  simp [synth_apply, map_sum, inner_sum, inner_smul_right, h, mul_ite]

include ho in
private lemma rightInv (v : V) (hv : v ∈ Submodule.span 𝕜 (range e)) :
    synth e (coord i e v) = v := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨j, rfl⟩ := h
    have h : ∀ k, coord i e (e j) k = if k = j then 1 else 0 :=
      fun k => orthonormal_iff_ite.mp ho k j
    simp [synth_apply, h, ite_smul]
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul c x _ hx => simp [map_smul, hx]

private def force : Antidual 𝕜 V →L[𝕜] (Fin m → 𝕜) :=
  ContinuousLinearMap.pi fun j =>
    (ContinuousLinearMap.id 𝕜 (Antidual 𝕜 V)).flip (e j)

private def unitMap (j k : Fin m) : (Fin m → 𝕜) →L[𝕜] (Fin m → 𝕜) :=
  (ContinuousLinearMap.proj j).smulRight (Pi.single k (1 : 𝕜))

variable (a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜)

private def mat (t : ℝ) : (Fin m → 𝕜) →L[𝕜] (Fin m → 𝕜) :=
  ∑ j, ∑ k, a t (e j) (e k) • unitMap j k

omit [CompleteSpace V] in
private lemma mat_apply (t : ℝ) (x : Fin m → 𝕜) (l : Fin m) :
    mat e a t x l = a t (synth e x) (e l) := by
  simp [mat, unitMap, Finset.sum_apply,
    Pi.single_apply, mul_ite, synth_apply, map_sum, LinearMap.sum_apply, mul_comm]

private lemma mat_lp {T : {t : ℝ // 0 < t}} {M : ℝ} (ha : MeasurableFamily T a M) :
    MemLp (mat e a) ∞ (Time.timeMeasure T) := by
  unfold mat
  refine memLp_finsetSum Finset.univ (f := fun j t => ∑ k, a t (e j) (e k) • unitMap (𝕜 := 𝕜) j k) ?_
  intro j _
  refine memLp_finsetSum Finset.univ (f := fun k t => a t (e j) (e k) • unitMap (𝕜 := 𝕜) j k) ?_
  intro k _
  have h := memLp_top_of_bound (ha.1 (e j) (e k)) (M * ‖e j‖ * ‖e k‖)
    (ha.2.mono fun _ ht => ht (e j) (e k))
  exact ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (unitMap (𝕜 := 𝕜) j k)).comp_memLp' h

private lemma all_tests (t : ℝ) (x : Fin m → 𝕜) (b : Antidual 𝕜 V) (w : V)
    (hw : coord i e w = force e b - mat e a t x) :
    ∀ z ∈ Submodule.span 𝕜 (range e),
      inner 𝕜 (i.val z) (i.val w) + a t (synth e x) z = b z := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨j, rfl⟩ := h
    have hj := congrFun hw j
    rw [Pi.sub_apply, mat_apply] at hj
    exact eq_sub_iff_add_eq.mp hj
  | zero => simp
  | add u v _ _ hu hv =>
    rw [map_add, inner_add_left, map_add, map_add, add_add_add_comm, hu, hv]
  | smul c v _ hv =>
    rw [map_smul, inner_smul_left, map_smulₛₗ, map_smulₛₗ, smul_eq_mul,
      smul_eq_mul, ← mul_add, hv]

theorem existsUnique : Spec := by
  intro 𝕜 V H _ _ _ _ _ _ _ _ _ m i e ho T a M ha f hf g
  let y : Fin m → 𝕜 := fun j => inner 𝕜 (i.val (e j)) g
  let F := force (𝕜 := 𝕜) e ∘ f
  have hμ : Time.timeMeasure T = volume.restrict (Icc 0 T.val) :=
    restrict_Ioo_eq_restrict_Icc
  have hA := mat_lp e a ha
  have hF : MemLp F 2 (Time.timeMeasure T) := (force (𝕜 := 𝕜) e).comp_memLp' hf
  rw [hμ] at hA hF
  obtain ⟨d, ⟨hd0, hdac, hd⟩, huniq⟩ :=
    matrixTime T.property.le (mat e a) F y hA hF
  rw [← hμ] at hd
  let u := synth (𝕜 := 𝕜) e ∘ d
  have du : ∀ᵐ t ∂Time.timeMeasure T,
      HasDerivAt u (synth (𝕜 := 𝕜) e (F t - mat e a t (d t))) t := by
    filter_upwards [hd] with t ht
    exact ((synth (𝕜 := 𝕜) e).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ht
  refine ⟨u, ⟨?_, (synth (𝕜 := 𝕜) e).lipschitzWith.comp_absolutelyContinuousOnInterval hdac,
    fun t _ => synth_mem e (d t), ?_⟩, ?_, ?_⟩
  · change synth (𝕜 := 𝕜) e (d 0) = _
    rw [hd0, synth_apply]
  · filter_upwards [du] with t ht
    exact ⟨_, ht, all_tests i e a t (d t) (f t) _ (leftInv i e ho _)⟩
  · filter_upwards [du] with t ht
    rw [ht.deriv]
    exact synth_mem e _
  · rintro v ⟨hv0, hvac, hvm, hv⟩
    have hc : MatrixSolution T.val (mat e a) F y (coord i e ∘ v) := by
      refine ⟨?_, (coord i e).lipschitzWith.comp_absolutelyContinuousOnInterval hvac, ?_⟩
      · change coord i e (v 0) = y
        rw [hv0]
        exact (congrArg (coord i e) (synth_apply e y).symm).trans (leftInv i e ho y)
      · rw [← hμ]
        have hi : ∀ᵐ t ∂Time.timeMeasure T, t ∈ Icc 0 T.val := by
          rw [hμ]
          exact ae_restrict_mem measurableSet_Icc
        filter_upwards [hv, hi] with t ht hit
        obtain ⟨w, hw, he⟩ := ht
        have eq : coord i e w = F t - mat e a t ((coord i e ∘ v) t) := by
          funext j
          rw [Pi.sub_apply, mat_apply, show (coord i e ∘ v) t = coord i e (v t) from rfl, rightInv i e ho _ (hvm t hit)]
          exact eq_sub_iff_add_eq.mpr (he (e j) (Submodule.subset_span ⟨j, rfl⟩))
        rw [← eq]
        exact ((coord i e).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hw
    intro t ht
    exact (rightInv i e ho _ (hvm t ht)).symm.trans (congrArg (synth (𝕜 := 𝕜) e) (huniq _ hc ht))

end FourVolumes.EQ01.GalerkinPath
