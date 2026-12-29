import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.MatrixTime
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology
noncomputable section
namespace FourVolumes.EQ01

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : ℝ}

omit [CompleteSpace E] in
private lemma primitiveAC {f : ℝ → E} (hf : IntervalIntegrable f volume 0 T) (v : E) :
    AbsolutelyContinuousOnInterval (fun t => v + ∫ s in (0 : ℝ)..t, f s) 0 T := by
  have hc := (LipschitzWith.const (α := ℝ) v).lipschitzOnWith
    (s := uIcc 0 T)
  apply hc.absolutelyContinuousOnInterval.add
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hd, h⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp
    (hf.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc) ε hε
  refine ⟨δ, hd, fun I hI hi => lt_of_le_of_lt ?_ (h I hI hi)⟩
  refine Finset.sum_le_sum fun i hmem => ?_
  obtain ⟨hx, hy⟩ := hI.1 i hmem
  have h₁ := hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hx)
  have h₂ := hf.mono_set (uIcc_subset_uIcc left_mem_uIcc hy)
  rw [dist_eq_norm, Real.dist_eq, intervalIntegral.integral_interval_sub_left h₁ h₂,
    intervalIntegral.integral_interval_sub_left h₁.norm h₂.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

private lemma primitiveDeriv {f : ℝ → E} (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) (v : E) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt (fun x => v + ∫ s in (0 : ℝ)..x, f s) (f t) t := by
  rw [ae_restrict_iff' measurableSet_Icc, ← uIcc_of_le hT]
  filter_upwards [hf.ae_hasDerivAt_integral] with t ht h
  exact (ht h 0 left_mem_uIcc).const_add v

private lemma weightedFixed (hT : 0 ≤ T) (k : ℝ)
    (G : (ℝ → E) → ℝ → E)
    (hc : ∀ x, ContinuousOn x (Icc 0 T) → ContinuousOn (G x) (Icc 0 T))
    (hl : ∀ x y, ContinuousOn x (Icc 0 T) → ContinuousOn y (Icc 0 T) →
      ∀ D : ℝ, 0 ≤ D → (∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ exp (k*t) * D) →
      ∀ t ∈ Icc 0 T, ‖G x t - G y t‖ ≤ exp (k*t) * (1/2 * D)) :
    ∃ x, ContinuousOn x (Icc 0 T) ∧ EqOn (G x) x (Icc 0 T) ∧
      ∀ y, ContinuousOn y (Icc 0 T) → EqOn (G y) y (Icc 0 T) → EqOn y x (Icc 0 T) := by
  let lift := fun (u : C(Icc (0:ℝ) T, E)) (t : ℝ) => exp (k*t) • IccExtend hT u t
  have cont (u) : ContinuousOn (lift u) (Icc 0 T) :=
    ((continuous_const.mul continuous_id).rexp.smul
      (continuous_IccExtend_iff.mpr u.continuous)).continuousOn
  let lower := fun (x : ℝ → E) (hx : ContinuousOn x (Icc 0 T)) =>
    (⟨fun t => (exp (k*t.1))⁻¹ • x t,
      (((continuous_const.mul continuous_subtype_val).rexp.inv₀
        (fun _ => exp_ne_zero _)).smul hx.domRestrict)⟩ : C(Icc (0:ℝ) T, E))
  let P := fun u => lower (G (lift u)) (hc _ (cont u))
  have hP : ContractingWith (1/2) P := by
    refine ⟨by norm_num, lipschitzWith_iff_norm_sub_le.mpr fun u v => ?_⟩
    push_cast
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    change ‖(exp (k*t.1))⁻¹ • G (lift u) t - (exp (k*t.1))⁻¹ • G (lift v) t‖ ≤ _
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (exp_pos _),
      inv_mul_le_iff₀ (exp_pos _)]
    refine hl _ _ (cont u) (cont v) _ (norm_nonneg _) ?_ t t.2
    intro s hs
    unfold lift
    rw [IccExtend_of_mem hT _ hs, IccExtend_of_mem hT _ hs, ← smul_sub,
      norm_smul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm ⟨s,hs⟩) (exp_pos _).le
  let u := hP.fixedPoint P
  refine ⟨lift u, cont u, ?_, ?_⟩
  · intro t ht
    change G (lift u) t = exp (k*t) • IccExtend hT u t
    rw [IccExtend_of_mem hT _ ht]
    have hu : P u = u := hP.fixedPoint_isFixedPt
    conv_rhs => rw [← hu]
    exact (smul_inv_smul₀ (exp_ne_zero _) (G (lift u) t)).symm
  intro y hy hey
  let v := lower y hy
  have hv : EqOn (lift v) y (Icc 0 T) := by
    intro t ht
    unfold lift
    rw [IccExtend_of_mem hT _ ht]
    exact smul_inv_smul₀ (exp_ne_zero _) _
  have he : EqOn (G (lift v)) (G y) (Icc 0 T) := by
    intro t ht
    have h := hl _ _ (cont v) hy 0 le_rfl (by
      intro s hs
      simp [hv hs]) t ht
    simpa [sub_eq_zero] using h
  have hp : P v = v := by
    ext t
    change (exp (k*t.1))⁻¹ • G (lift v) t = (exp (k*t.1))⁻¹ • y t
    rw [he t.2, hey t.2]
  have hvu : v = u := hP.fixedPoint_unique hp
  rw [← hvu]
  exact hv.symm

omit [CompleteSpace E] in
private lemma integralEstimate {k D t : ℝ} (ht : 0 ≤ t) (hD : 0 ≤ D)
    {f : ℝ → E} (h : ∀ᵐ s, s ∈ Ioc 0 t → ‖f s‖ ≤ (k/2) * (exp (k*s) * D)) :
    ‖∫ s in (0 : ℝ)..t, f s‖ ≤ exp (k*t) * (1/2 * D) := by
  have hi : IntervalIntegrable (fun s => (k/2) * (exp (k*s) * D)) volume 0 t :=
    (by fun_prop : Continuous (fun s : ℝ => (k/2) * (exp (k*s) * D))).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le ht h hi).trans ?_
  have hd (s : ℝ) (_ : s ∈ uIcc 0 t) :
      HasDerivAt (fun x => exp (k*x) * (1/2 * D)) ((k/2) * (exp (k*s) * D)) s := by
    convert (((hasDerivAt_id' s).const_mul k).exp.mul_const (1/2 * D)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  exact sub_le_self _ (by positivity)

variable {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E]

private lemma solve (hT : 0 ≤ T) (A : ℝ → E →L[𝕜] E) (F : ℝ → E) (v : E)
    (hA : MemLp A ∞ (volume.restrict (Icc 0 T)))
    (hF : MemLp F 2 (volume.restrict (Icc 0 T))) :
    ∃ d, (d 0 = v ∧ AbsolutelyContinuousOnInterval d 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt d (F t - A t (d t)) t) ∧
      ∀ e : ℝ → E, (e 0 = v ∧ AbsolutelyContinuousOnInterval e 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt e (F t - A t (e t)) t) →
        EqOn e d (Icc 0 T) := by
  let μ := volume.restrict (Icc 0 T)
  let k := 2 * (eLpNormEssSup A μ).toReal
  have hb : ∀ᵐ t ∂μ, ‖A t‖ ≤ k/2 := by
    have hfin : eLpNormEssSup A μ ≠ ∞ := by
      rw [← eLpNorm_exponent_top hA.aestronglyMeasurable]
      exact hA.eLpNorm_lt_top.ne
    filter_upwards [enorm_ae_le_eLpNormEssSup A μ] with t ht
    have h := ENNReal.toReal_mono hfin ht
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at h
    unfold k
    linarith
  let R := fun (x : ℝ → E) t => F t - A t (x t)
  let G := fun (x : ℝ → E) (t : ℝ) => v + ∫ s in (0:ℝ)..t, R x s
  have hi (x : ℝ → E) (hx : ContinuousOn x (Icc 0 T)) :
      IntervalIntegrable (R x) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hx
    apply (hF.integrable (by norm_num)).sub
    refine (integrable_const ((k/2)*B)).mono' ?_ ?_
    · have hcont : Continuous (fun p : (E →L[𝕜] E) × E => p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      exact hcont.comp_aestronglyMeasurable
        (hA.aestronglyMeasurable.prodMk (hx.aestronglyMeasurable measurableSet_Icc))
    · filter_upwards [hb, ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht hm
      exact ((A t).le_opNorm (x t)).trans
        (mul_le_mul ht (hB t hm) (norm_nonneg _) ((norm_nonneg _).trans ht))
  have hc (x) (hx : ContinuousOn x (Icc 0 T)) : ContinuousOn (G x) (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using (primitiveAC (hi x hx) v).continuousOn
  have hl (x y) (hx : ContinuousOn x (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
      (D : ℝ) (hD : 0 ≤ D) (hxy : ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ exp (k*t) * D)
      (t) (ht : t ∈ Icc 0 T) : ‖G x t - G y t‖ ≤ exp (k*t) * (1/2 * D) := by
    have hs : uIcc 0 t ⊆ uIcc 0 T := by
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl ht.2
    unfold G
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      ((hi x hx).mono_set hs) ((hi y hy).mono_set hs)]
    apply integralEstimate ht.1 hD
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hb] with s h hs'
    have hm : s ∈ Icc 0 T := ⟨hs'.1.le, hs'.2.trans ht.2⟩
    unfold R
    rw [sub_sub_sub_cancel_left, ← map_sub]
    refine ((A s).le_opNorm _).trans (mul_le_mul (h hm) ?_ (norm_nonneg _)
      ((norm_nonneg _).trans (h hm)))
    rw [norm_sub_rev]
    exact hxy s hm
  obtain ⟨x, hx, he, hu⟩ := weightedFixed hT k G hc hl
  refine ⟨G x, ⟨by simp [G], primitiveAC (hi x hx) v, ?_⟩, ?_⟩
  · filter_upwards [primitiveDeriv hT (hi x hx) v,
      ae_restrict_mem (μ := volume) measurableSet_Icc] with t hd ht
    rw [he ht]
    exact hd
  rintro e ⟨h0, hac, hd⟩
  have ce : ContinuousOn e (Icc 0 T) := by
    simpa only [uIcc_of_le hT] using hac.continuousOn
  have hz : ∀ᵐ t, t ∈ uIcc 0 T → HasDerivAt (G e - e) 0 t := by
    rw [uIcc_of_le hT, ← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [primitiveDeriv hT (hi e ce) v, hd] with t h₁ h₂
    change HasDerivAt (G e) (R e t) t at h₁
    change HasDerivAt e (R e t) t at h₂
    simpa only [sub_self] using h₁.sub h₂
  obtain ⟨c, hc'⟩ := ((primitiveAC (hi e ce) v).sub hac).const_of_ae_hasDerivAt_zero hz
  have cz := hc' 0 left_mem_uIcc
  simp [h0] at cz
  refine (hu e ce ?_).trans he.symm
  intro t ht
  exact sub_eq_zero.mp ((hc' t (by rwa [uIcc_of_le hT])).trans cz.symm)

theorem matrixTime : matrixTimeSpec := by
  intro 𝕜 inst m T hT A F v hA hF
  exact solve hT A F v hA hF

end FourVolumes.EQ01
