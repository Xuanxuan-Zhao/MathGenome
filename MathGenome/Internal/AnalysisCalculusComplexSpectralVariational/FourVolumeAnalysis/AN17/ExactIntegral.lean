import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.Forms
import MathGenome.Internal.MultivariableAnalysis.D04.C13.OrientedEuclideanDictionary
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
namespace FourVolumeAnalysis.AN17.Forms
open D04 D04.Dictionary MeasureTheory Set Filter
open Specs.FourVolumeAnalysis.AN02.Forms (Alt)
open scoped ContDiff Topology

variable {k : ℕ}

theorem signedCoordinates (k : ℕ) :
    ∃ T : Alt (k+1) k ≃L[ℝ] (Fin (k+1) → ℝ),
      ∀ (a : Alt (k+1) k) j, T a j = signedCoeff (fun _ => a) j 0 := by
  let b := (covectorBasis (standardBasis (k+1)) k).map (AN02.Forms.equiv (k+1) k)
  let : FiniteDimensional ℝ (Alt (k+1) k) := Module.Finite.of_basis b
  let L : Alt (k+1) k →ₗ[ℝ] (Fin (k+1) → ℝ) :=
    { toFun := fun a j => signedCoeff (fun _ => a) j 0
      map_add' := by intro a c; ext j; simp [signedCoeff, mul_add]
      map_smul' := by intro r a; ext j; simp [signedCoeff, mul_left_comm] }
  have hi : Function.Injective L := by
    intro a c h
    apply (AN02.Forms.equiv (k+1) k).symm.injective
    apply (covectorBasis (standardBasis (k+1)) k).repr.injective
    ext I
    obtain ⟨j, rfl⟩ := (missingIndexEquiv k).surjective I
    rw [← coefficient_eq_repr, ← coefficient_eq_repr]
    change a (fun i => standardBasis _ (indexTuple (missingIndexEquiv k j) i)) =
      c (fun i => standardBasis _ (indexTuple (missingIndexEquiv k j) i))
    simp_rw [indexTuple_missing]
    exact mul_left_cancel₀ (show (-1 : ℝ) ^ j.val ≠ 0 by simp) (congrFun h j)
  have hd : Module.finrank ℝ (Alt (k+1) k) = Module.finrank ℝ (Fin (k+1) → ℝ) := by
    rw [Module.finrank_eq_card_basis b, Module.finrank_pi]
    exact Fintype.card_congr (missingIndexEquiv k).symm
  exact ⟨(LinearEquiv.ofBijective L ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩).toContinuousLinearEquiv,
    fun _ _ => rfl⟩

theorem smooth_signed_iff (α : field (k+1) k) : smooth α ↔
    ∀ j, ContDiff ℝ ∞ (signedCoeff α j) := by
  obtain ⟨T, hT⟩ := signedCoordinates k
  have e (j : Fin (k+1)) : signedCoeff α j = fun x => T (α x) j :=
    funext fun x => (hT (α x) j).symm
  simp_rw [e]
  constructor
  · intro h
    exact contDiff_pi.mp (T.contDiff.comp (show ContDiff ℝ ∞ α from h))
  · intro h
    have ht : ContDiff ℝ ∞ (T ∘ α) := contDiff_pi.mpr h
    unfold smooth
    simpa [Function.comp_def] using T.symm.contDiff.comp ht

theorem exterior_divergence (α : field (k+1) k) (x : E (k+1))
    (h : DifferentiableAt ℝ α x) :
    top (exterior α) x =
      ∑ j, fderiv ℝ (signedCoeff α j) x (standardBasis (k+1) j) := by
  change extDeriv α x (standardBasis (k+1)) = _
  rw [extDeriv_apply h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold signedCoeff
  rw [fderiv_const_mul (h.continuousAlternatingMap_apply_const _)]
  simp [smul_eq_mul]
  rfl


private theorem partial_integral {n : ℕ} (g : E n → ℝ) (v : E n)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Integrable (fun x => fderiv ℝ g x v) volume ∧
    (∫ x, fderiv ℝ g x v) = 0 := by
  have hi : Integrable (fun x => fderiv ℝ g x v) volume :=
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  refine ⟨hi, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : E n => (1 : ℝ)) (g := g) (v := v)
    (by simp) (by simpa using hi)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => hg.differentiable (by simp) x)
  simpa using h

private theorem global_zero (α : field (k+1) k) (h : ContDiff ℝ ∞ α)
    (hc : HasCompactSupport α) : (∫ x, top (exterior α) x) = 0 := by
  have hp (j : Fin (k+1)) := partial_integral (signedCoeff α j) (standardBasis (k+1) j)
    ((smooth_signed_iff α).mp h j)
    (hc.comp_left (g := fun a : Alt (k+1) k => (-1 : ℝ) ^ j.val *
      a (fun i => standardBasis (k+1) (j.succAbove i))) (by simp))
  simp_rw [fun x => exterior_divergence α x (h.differentiable (by simp) x)]
  rw [integral_finsetSum _ (fun j _ => (hp j).1)]
  exact Finset.sum_eq_zero fun j _ => (hp j).2

theorem integral_exterior_zero (U : Set (E (k+1))) (α : field (k+1) k) (hU : IsOpen U)
    (h : ContDiffOn ℝ ∞ α U) (K : Set (E (k+1))) (hK : IsCompact K) (hKU : K ⊆ U)
    (hz : ∀ x ∈ U, x ∉ K → α x = 0) : integral U (exterior α) = 0 := by
  classical
  let β := U.indicator α
  have hin (x) (hx : x ∈ U) : β =ᶠ[𝓝 x] α := by
    filter_upwards [hU.mem_nhds hx] with y hy using indicator_of_mem hy _
  have hz' (x) (hx : x ∉ K) : β x = 0 := by
    by_cases hu : x ∈ U
    · exact (indicator_of_mem hu α).trans (hz x hu hx)
    · exact indicator_of_notMem hu _
  have hout (x) (hx : x ∉ K) : β =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using hz' y hy
  have hc : HasCompactSupport β :=
    HasCompactSupport.of_support_subset_isCompact hK fun x hx => by
      by_contra hn
      exact hx (hz' x hn)
  have hs : ContDiff ℝ ∞ β := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ U
    · exact (h.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq (hin x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hout x (mt (@hKU x) hx))
  unfold integral
  rw [← integral_indicator hU.measurableSet]
  refine Eq.trans ?_ (global_zero β hs hc)
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    unfold top exterior
    rw [(hin x hx).extDeriv_eq]
  · rw [indicator_of_notMem hx]
    unfold top exterior
    rw [(hout x (mt (@hKU x) hx)).extDeriv_eq]
    simp [AN02.Forms.coefficient, extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

end FourVolumeAnalysis.AN17.Forms
