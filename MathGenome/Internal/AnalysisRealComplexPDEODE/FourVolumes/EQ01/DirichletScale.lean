import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DirichletScale
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DirichletEmbedding
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.GradientNorm
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Triple
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace FourVolumes.EQ01.DirichletScale
open Forms.Spec Triple.Spec GradientNorm.Spec Spec MeasureTheory
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

variable {𝕜 V W H : Type} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedAddCommGroup H]

section
variable [NormedSpace 𝕜 V] [NormedSpace 𝕜 W]

private theorem lift_inverse (T : {t : ℝ // 0 < t}) (E : V ≃L[𝕜] W) (x : Paths T V) :
    E.symm.toContinuousLinearMap.compLpL 2 (Time.timeMeasure T)
      (E.toContinuousLinearMap.compLpL 2 (Time.timeMeasure T) x) = x := by
  apply Lp.ext
  filter_upwards [E.symm.toContinuousLinearMap.coeFn_compLpL
    (E.toContinuousLinearMap.compLpL 2 (Time.timeMeasure T) x),
    E.toContinuousLinearMap.coeFn_compLpL x] with t ht hx
  rw [ht, hx]
  exact E.symm_apply_apply _

theorem lift_paths (T : {t : ℝ // 0 < t}) (E : V ≃L[𝕜] W) :
    ∃ P : Paths T V ≃L[𝕜] Paths T W, ∀ u, ∀ᵐ t ∂Time.timeMeasure T, P u t = E (u t) := by
  let L := E.toContinuousLinearMap.compLpL 2 (Time.timeMeasure T)
  let R := E.symm.toContinuousLinearMap.compLpL 2 (Time.timeMeasure T)
  exact ⟨{ L.toLinearMap with
            invFun := R
            left_inv := lift_inverse T E
            right_inv := lift_inverse T E.symm
            continuous_toFun := L.continuous
            continuous_invFun := R.continuous }, fun u => E.toContinuousLinearMap.coeFn_compLpL u⟩

def dualTransport (E : V ≃L[𝕜] W) : Antidual 𝕜 V ≃L[𝕜] Antidual 𝕜 W :=
  E.arrowCongrSL (σ₁₃ := starRingEnd 𝕜) (σ₂₄ := starRingEnd 𝕜)
    (ContinuousLinearEquiv.refl 𝕜 𝕜)

theorem dual_apply (E : V ≃L[𝕜] W) (f : Antidual 𝕜 V) (v : V) :
    dualTransport E f (E v) = f v := by
  change f (E.symm (E v)) = _
  rw [E.symm_apply_apply]

theorem dual_norm (E : V ≃L[𝕜] W) (f : Antidual 𝕜 V) :
    ‖dualTransport E f‖ = sSup {r : ℝ | ∃ v, ‖E v‖ ≤ 1 ∧ r = ‖f v‖} := by
  let S := {r : ℝ | ∃ v, ‖E v‖ ≤ 1 ∧ r = ‖f v‖}
  have hz : (0 : ℝ) ∈ S := ⟨0, by simp, by simp⟩
  have hb : ‖dualTransport E f‖ ∈ upperBounds S := by
    rintro _ ⟨v, hv, rfl⟩
    rw [← dual_apply E f v]
    exact ((dualTransport E f).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have h : BddAbove S := ⟨_, hb⟩
  apply le_antisymm _ (csSup_le ⟨_, hz⟩ hb)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (le_csSup h hz)
  intro w hw
  obtain ⟨v, rfl⟩ := E.surjective w
  rw [dual_apply]
  exact le_csSup h ⟨v, hw.le, rfl⟩
end

section
variable [NormedSpace ℝ V] [NormedSpace ℝ W] [CompleteSpace V] [CompleteSpace W]
  {T : {t : ℝ // 0 < t}}

omit [CompleteSpace V] [CompleteSpace W] in
private theorem local_map (D : V ≃L[ℝ] W) {x : ℝ → V} {y : ℝ → W}
    (hy : ∀ᵐ t ∂Time.timeMeasure T, y t = D (x t))
    (hx : LocallyIntegrableOn x (Time.timeInterval T) volume) :
    LocallyIntegrableOn y (Time.timeInterval T) volume := by
  apply LocallyIntegrableOn.congr (f := fun t => D (x t)) (Filter.EventuallyEq.symm hy)
  intro a ha
  obtain ⟨s, hs, h⟩ := hx a ha
  exact ⟨s, hs, D.toContinuousLinearMap.integrable_comp h⟩

private theorem map_deriv (D : V ≃L[ℝ] W) {x d : ℝ → V} {y b : ℝ → W}
    (hy : ∀ᵐ t ∂Time.timeMeasure T, y t = D (x t))
    (hb : ∀ᵐ t ∂Time.timeMeasure T, b t = D (d t))
    (h : Time.HasTimeDeriv T x d) : Time.HasTimeDeriv T y b := by
  refine ⟨local_map D hy h.1, local_map D hb h.2.1, fun η hη => ?_⟩
  have aux (a : ℝ → ℝ) (u : ℝ → V) (v : ℝ → W)
      (hv : ∀ᵐ t ∂Time.timeMeasure T, v t = D (u t)) :
      (∫ t, a t • v t ∂Time.timeMeasure T) = D (∫ t, a t • u t ∂Time.timeMeasure T) := by
    rw [← D.integral_comp_comm]
    apply integral_congr_ae
    filter_upwards [hv] with t ht
    rw [ht, map_smul]
  rw [aux _ _ _ hy, aux _ _ _ hb, ← map_neg, h.2.2 η hη]

theorem deriv_iff (D : V ≃L[ℝ] W) {x d : ℝ → V} {y b : ℝ → W}
    (hy : ∀ᵐ t ∂Time.timeMeasure T, y t = D (x t))
    (hb : ∀ᵐ t ∂Time.timeMeasure T, b t = D (d t)) :
    Time.HasTimeDeriv T x d ↔ Time.HasTimeDeriv T y b := by
  refine ⟨map_deriv D hy hb, map_deriv D.symm ?_ ?_⟩
  · filter_upwards [hy] with t ht
    rw [ht, D.symm_apply_apply]
  · filter_upwards [hb] with t ht
    rw [ht, D.symm_apply_apply]
end

section
variable [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [InnerProductSpace 𝕜 W] [CompleteSpace W]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

theorem transport (i : HilbertTriple 𝕜 V H) (E : V ≃L[𝕜] W) :
    ∃ k : HilbertTriple 𝕜 W H, Transport i k E (dualTransport E) := by
  let k : HilbertTriple 𝕜 W H :=
    ⟨i.val.comp E.symm.toContinuousLinearMap, i.property.1.comp E.symm.injective,
      i.property.2.comp E.symm.surjective.denseRange i.val.continuous⟩
  have hk (v : V) : k.val (E v) = i.val v :=
    congrArg i.val (E.symm_apply_apply v)
  have hj (h : H) : dualTransport E (j i h) = j k h := by
    ext w
    rfl
  refine ⟨k, hk, dual_apply E, hj, dual_norm E, fun T =>
    ⟨lift_paths T E, lift_paths T (dualTransport E), ?_⟩⟩
  intro x y hy
  have he : ∀ᵐ t ∂Time.timeMeasure T, k.val (y t) = i.val (x t) := by
    filter_upwards [hy] with t ht
    rw [ht, hk]
  constructor
  · intro r
    apply and_congr_right
    intro _
    constructor
    · intro h
      filter_upwards [he, h] with t ht hr
      exact hr.trans ht.symm
    · intro h
      filter_upwards [he, h] with t ht hr
      exact hr.trans ht
  · intro d b hb
    have hJ : ∀ᵐ t ∂Time.timeMeasure T, J k (y t) = dualTransport E (J i (x t)) := by
      filter_upwards [he] with t ht
      change j k (k.val (y t)) = dualTransport E (j i (i.val (x t)))
      rw [ht, hj]
    let D : Antidual 𝕜 V ≃L[ℝ] Antidual 𝕜 W :=
      { toLinearEquiv := (dualTransport E).toLinearEquiv.restrictScalars ℝ
        continuous_toFun := (dualTransport E).continuous
        continuous_invFun := (dualTransport E).symm.continuous }
    exact deriv_iff (T := T) (x := fun t => J i (x t)) (y := fun t => J k (y t))
      (d := d) (b := b) D hJ hb
end

theorem scale : Spec.Scale := by
  intro n hn 𝕜 inst Ω hΩ
  obtain ⟨hc, E, he, hnrm, _⟩ := GradientNorm.gradientEquivalence hn 𝕜 Ω hΩ
  obtain ⟨_, _, hs, _, hi, hd, _⟩ := DirichletEmbedding.embedding 𝕜 Ω
  let i : HilbertTriple 𝕜 (Spatial.Spec.H10 𝕜 Ω) (Spatial.Spec.Lp 𝕜 Ω 2) :=
    ⟨P201.hZeroUnderlying Ω, hi, hd⟩
  obtain ⟨k, hk⟩ := transport i E
  exact ⟨hc, E.surjective.denseRange.separableSpace E.continuous,
    i, k, E, dualTransport E, rfl, he, hnrm, hk⟩

end FourVolumes.EQ01.DirichletScale
