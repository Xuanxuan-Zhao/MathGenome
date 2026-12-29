import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C01_STRONG_UNIQUENESS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C01_HAAR
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace JointExpansions.AN13

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private theorem active_lower {e : C(K, ℝ)} (he : 0 < ‖e‖) {x : K}
    (hx : x ∈ activeSet e) (h : C(K, ℝ)) :
    ‖e‖ + -(activeSign e x * h x) ≤ ‖e - h‖ := by
  have b := (e - h).norm_coe_le_norm x
  rw [Real.norm_eq_abs, ContinuousMap.sub_apply, abs_le] at b
  change |e x| = ‖e‖ at hx
  unfold activeSign
  rcases (abs_eq he.le).mp hx with hp | hn
  · rw [hp, div_self he.ne', one_mul]
    linarith
  · rw [hn, neg_div, div_self he.ne', neg_one_mul]
    linarith

private theorem certificate_growth (V : Submodule ℝ C(K, ℝ)) [FiniteDimensional ℝ V]
    {d : ℕ} (haar : IsHaar V d) {e : C(K, ℝ)} (he : 0 < ‖e‖)
    (x : Fin (d + 1) → K) (w : Fin (d + 1) → ℝ) (hi : Function.Injective x)
    (hx : ∀ i, x i ∈ activeSet e) (hw : ∀ i, 0 < w i)
    (ha : ∀ h ∈ V, (∑ i, w i * activeSign e (x i) * h (x i)) = 0) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ h ∈ V, ‖e‖ + γ * ‖h‖ ≤ ‖e - h‖ := by
  let L (i : Fin (d + 1)) (u : V) := -(activeSign e (x i) * u.val (x i))
  let M (u : V) := Finset.univ.sup' Finset.univ_nonempty (fun i => L i u)
  have hc : Continuous M := by
    apply Continuous.finset_sup'_apply (f := L)
    intro i _
    exact (continuous_const.mul
      ((ContinuousMap.evalCLM ℝ (x i) : C(K, ℝ) →L[ℝ] ℝ).continuous.comp
        continuous_subtype_val)).neg
  have hp : ∀ u ∈ Metric.sphere (0 : V) 1, 0 < M u := by
    intro u hu
    by_contra! hn
    have hn' := (Finset.sup'_le_iff _ _).mp hn
    have hpos (i) : 0 ≤ w i * activeSign e (x i) * u.val (x i) := by
      rw [mul_assoc]
      exact mul_nonneg (hw i).le (neg_nonpos.mp (hn' i (Finset.mem_univ i)))
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hpos i)).mp (ha u.val u.property)
    have vanish (i) : u.val (x i) = 0 := by
      have hs : activeSign e (x i) ≠ 0 :=
        abs_ne_zero.mp ((Extrema.abs_activeSign he (hx i)).trans_ne one_ne_zero)
      exact (mul_eq_zero.mp (hz i (Finset.mem_univ i))).resolve_left
        (mul_ne_zero (hw i).ne' hs)
    have inj : Function.Injective (fun i : Fin d => x i.castSucc) :=
      hi.comp (fun _ _ hij => Fin.ext (congrArg (@Fin.val (d + 1)) hij))
    have hu0 : u = 0 := by
      apply (haar _ inj).1
      rw [map_zero]
      exact funext fun i => vanish i.castSucc
    simpa [hu0] using mem_sphere_zero_iff_norm.mp hu
  obtain ⟨γ, hγ, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_forall_le' hc.continuousOn hp
  refine ⟨γ, hγ, ?_⟩
  intro h hh
  by_cases hz : h = 0
  · simp [hz]
  have hn := norm_pos_iff.mpr hz
  let u : V := ‖h‖⁻¹ • (⟨h, hh⟩ : V)
  have hu : u ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm]
    change ‖‖h‖⁻¹ • h‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  obtain ⟨i, _, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => L i u)
  have hb : γ ≤ -(activeSign e (x i) * (‖h‖⁻¹ * h (x i))) :=
    (hmin u hu).trans_eq hi'
  refine le_trans (add_le_add_right ?_ _) (active_lower he (hx i) h)
  rw [mul_left_comm, ← mul_neg, inv_mul_eq_div] at hb
  exact (le_div_iff₀ hn).mp hb

theorem strong_uniqueness : Expected.strong_uniqueness := by
  intro K _ _ _ V _ d hd hK hdim haar f v hv
  have growth : ∃ γ : ℝ, 0 < γ ∧ ∀ h ∈ V, ‖f - v‖ + γ * ‖h‖ ≤ ‖f - v - h‖ := by
    rcases (norm_nonneg (f - v)).eq_or_lt with hz | he
    · exact ⟨1, one_pos, fun h _ => by simp [norm_eq_zero.mp hz.symm]⟩
    obtain ⟨y, _, _⟩ := (Set.le_encard_iff_exists_fin_injective _ d).mp hK
    let _ : Nonempty K := ⟨y ⟨0, hd⟩⟩
    let b := Module.finBasisOfFinrankEq ℝ V hdim
    obtain ⟨_, s, x, w, hs, hi, hx, hw, hw1, ha⟩ :=
      (active b f v hd hv.1 he).2.mp hv
    rw [hdim] at hs
    have size := haar_certificate_size V hd hK hdim haar _ he x w hs hi hx hw hw1 ha
    subst s
    exact certificate_growth V haar he x w hi hx hw ha
  obtain ⟨γ, hγ, hg⟩ := growth
  refine ⟨γ, hγ, hg, ?_⟩
  intro g w hw
  have lb := hg (w - v) (V.sub_mem hw.1 hv.1)
  rw [sub_sub_sub_cancel_right] at lb
  have best := ((isBest_iff g V w).mp hw).2 v hv.1
  have triangle (a b c : C(K, ℝ)) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
    simpa only [dist_eq_norm] using dist_triangle a b c
  have t := triangle g f v
  rw [norm_sub_rev g f] at t
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ hγ, mul_comm ‖w - v‖]
  linarith [triangle f g w]

end JointExpansions.AN13
