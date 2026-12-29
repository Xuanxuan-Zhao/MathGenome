import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C05_COMPACT_SOLVE
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CauchyTransform
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Complex
open scoped ContDiff Convolution
namespace FourVolumes.AN05
open private conv L localK from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.CauchyTransform
variable {n : ℕ}

private abbrev axis (i : Fin n) : ℂ →L[ℝ] Cn n :=
  ContinuousLinearMap.single ℝ (fun _ => ℂ) i

private def T (i : Fin n) (f : Cn n → ℂ) (z : Cn n) :=
  cauchyTransform (fun w => f (z + axis i w)) 0

private lemma sliceCompact {E : Type} [Zero E] {f : Cn n → E}
    (hc : HasCompactSupport f) (i : Fin n) (z : Cn n) :
    HasCompactSupport (fun w => f (z + axis i w)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((show IsCompact (tsupport f) from hc).image
      (show Continuous (fun x : Cn n => x i - z i) by fun_prop))
  intro w hw
  refine ⟨z + axis i w, subset_tsupport f hw, ?_⟩
  change (z + (Pi.single i w : Cn n)) i - z i = w
  simp

private lemma invert {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (i : Fin n) (z : Cn n)
    (hc : HasCompactSupport (fun w => f (z + axis i w))) :
    T i (partialZBar i f) z = f z := by
  let g := fun w => z + axis i w
  have hg : ContDiff ℝ ∞ g := contDiff_const.add (axis i).contDiff
  have h : planeDbar (f ∘ g) = fun w => partialZBar i f (g w) := by
    funext w
    have d := hf.differentiable (by simp) (g w)
    have dg : HasFDerivAt g (axis i) w :=
      ((axis i).hasFDerivAt).const_add z
    unfold planeDbar partialZBar partialX partialY
    rw [(d.hasFDerivAt.comp w dg).fderiv, d.lineDeriv_eq_fderiv, d.lineDeriv_eq_fderiv]
    rfl
  have e := congrFun (CauchyTransform.transformSolution (f ∘ g) (hf.comp hg) hc).2.2.1 0
  rw [h] at e
  simpa only [Function.comp_apply, T, g, map_zero, add_zero] using e

private lemma derivT {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i : Fin n) : ContDiff ℝ ∞ (T i f) ∧ ∀ z v : Cn n,
      fderiv ℝ (T i f) z v = T i (fun x => fderiv ℝ f x v) z := by
  let A : Cn n × ℂ →L[ℝ] Cn n :=
    ContinuousLinearMap.fst ℝ _ _ + (axis i).comp (ContinuousLinearMap.snd ℝ _ _)
  let B := ContinuousLinearMap.inl ℝ (Cn n) ℂ
  let a := fun (x : Cn n) (w : ℂ) => f (x + axis i w)
  have ha : ContDiff ℝ ∞ (Function.uncurry a) := hf.comp A.contDiff
  have H := CauchyTransform.transformParameters univ a isOpen_univ ha.contDiffOn
  rw [prod_univ] at H
  have H' := H (by
    intro p _
    refine ⟨Metric.ball p 1, Metric.isOpen_ball, Metric.mem_ball_self one_pos,
      subset_univ _, _, (((show IsCompact (tsupport f) from hc).prod
        (isCompact_closedBall p 1)).image
          (show Continuous (fun x : Cn n × Cn n => x.1 i - x.2 i) by fun_prop)), ?_⟩
    intro q w hq hw
    by_contra hn
    apply hw
    refine ⟨(q + axis i w, q), ⟨subset_tsupport f hn, Metric.ball_subset_closedBall hq⟩, ?_⟩
    change (q + (Pi.single i w : Cn n)) i - q i = w
    simp)
  let F := fun q : Cn n × ℂ => cauchyTransform (a q.1) q.2
  have hF : ContDiff ℝ ∞ F := contDiffOn_univ.mp H'.1
  refine ⟨hF.comp B.contDiff, ?_⟩
  intro z v
  change fderiv ℝ (F ∘ B) z v = _
  rw [((hF.differentiable (by simp) (B z)).hasFDerivAt.comp z B.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply]
  have eq : fderiv ℝ F (B z) (B v) =
      cauchyTransform (fun w => fderiv ℝ (f ∘ A) (z,w) (B v)) 0 :=
    H'.2 (B z) trivial (B v)
  rw [eq]
  unfold T
  congr 1
  funext w
  rw [((hf.differentiable (by simp) (A (z,w))).hasFDerivAt.comp (z,w) A.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, show A (B v) = v from
      show v + axis i 0 = v by simp]
  rfl

private lemma commute {f : Cn n → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (i j : Fin n) : partialZBar j (T i f) = T i (partialZBar j f) := by
  obtain ⟨ht, hd⟩ := derivT hf hc i
  funext z
  have hi : ∀ v : Cn n, Integrable
      (fun w : ℂ => cauchyKernel w * fderiv ℝ f (z + axis i (0-w)) v) volume := by
    intro v
    exact Integrable.apply_continuousLinearMap
      ((sliceCompact (hc.fderiv ℝ) i z).convolutionExists_right (L.precompR (Cn n)) localK
        ((hf.continuous_fderiv (by simp)).comp (continuous_const.add (axis i).continuous)) 0) v
  have dt := ht.differentiable (by simp) z
  unfold partialZBar partialX partialY
  rw [dt.lineDeriv_eq_fderiv, dt.lineDeriv_eq_fderiv, hd, hd]
  have df : ∀ x v, lineDeriv ℝ f x v = fderiv ℝ f x v :=
    fun x _ => (hf.differentiable (by simp) x).lineDeriv_eq_fderiv
  unfold T
  simp_rw [df, conv, convolution_def]
  let x : Cn n := Pi.single j 1
  let y : Cn n := Pi.single j I
  let D := fun w : ℂ => fderiv ℝ f (z + axis i (0-w))
  change ((∫ w, cauchyKernel w * D w x) + I * (∫ w, cauchyKernel w * D w y)) / 2 =
    ∫ w, cauchyKernel w * ((D w x + I * D w y) / 2)
  rw [← integral_const_mul, ← integral_add (hi x) ((hi y).const_mul I), ← integral_div]
  apply integral_congr_ae
  filter_upwards with w
  ring

private lemma transverse {f : Cn n → ℂ} (hc : HasCompactSupport f) (i : Fin n) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z, T i f z ≠ 0 → ∀ j, j ≠ i → ‖z j‖ ≤ R := by
  obtain ⟨r, hr⟩ := (show IsCompact (tsupport f) from hc).isBounded.exists_norm_le
  refine ⟨max r 0, le_max_right _ _, ?_⟩
  intro z hz j hj
  by_contra h
  apply hz
  have e : ∀ w, f (z + axis i w) = 0 := by
    intro w
    by_contra hw
    have b := (norm_le_pi_norm (z + axis i w) j).trans (hr _ (subset_tsupport f hw))
    apply h
    have e' : (axis i w) j = 0 := Pi.single_eq_of_ne hj _
    simpa only [Pi.add_apply, e', add_zero] using b.trans (le_max_left r 0)
  simp only [T, cauchyTransform, e, zero_div, integral_zero, mul_zero]

theorem compactSolve : Expected.compactSolve := by
  intro n hn a ha hc closed
  let i : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨1, by omega⟩
  have hki : k ≠ i := by simp [k, i]
  let u := T i (a i)
  have hu : ContDiff ℝ ∞ u := (derivT (ha i) (hc i) i).1
  have sol : ∀ j, partialZBar j u = a j := by
    intro j
    unfold u
    rw [commute (ha i) (hc i), closed j i]
    exact funext fun z => invert (ha j) i z (sliceCompact (hc j) i z)
  obtain ⟨R, hR, b⟩ := transverse (hc i) i
  have repr : T k (a k) = u := by
    rw [← sol k]
    funext z
    apply invert hu
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (R + ‖z k‖))
    intro w hw
    have bw := b (z + axis k w) hw k hki
    have ek : (axis k w) k = w := by simp
    rw [Pi.add_apply, ek] at bw
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa using (norm_sub_le (z k + w) (z k)).trans (add_le_add_left bw ‖z k‖)
  obtain ⟨S, _, c⟩ := transverse (hc k) k
  rw [repr] at c
  refine ⟨u, ⟨hu, ?_, sol⟩, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cn n) (max R S))
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (hR.trans (le_max_left _ _))]
    intro j
    by_cases e : j = i
    · subst j
      exact (c z hz i hki.symm).trans (le_max_right _ _)
    exact (b z hz j e).trans (le_max_left _ _)
  · rintro v ⟨hv, cv, ev⟩
    funext z
    rw [← invert hv i z (sliceCompact cv i z), ev]

end FourVolumes.AN05
