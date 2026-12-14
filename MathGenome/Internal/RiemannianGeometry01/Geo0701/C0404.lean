import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelFunctions
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0404
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

set_option autoImplicit false

open Set Filter
open scoped Topology ContDiff

namespace Geo0701.C0404

private theorem second_derivative_nonneg_at_local_min {f : ℝ → ℝ} {t : ℝ}
    (hmin : IsLocalMin f t) (hc : ContinuousAt f t) : 0 ≤ deriv (deriv f) t := by
  by_contra! hneg
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero hc
  have heq : f =ᶠ[𝓝 t] fun _ => f t := by
    filter_upwards [hmin, hmax] with x h₁ h₂
    exact le_antisymm h₂ h₁
  have hzero : deriv (deriv f) t = 0 := by
    rw [heq.deriv.deriv_eq]
    simp
  exact hneg.ne hzero

private theorem frequency_exists {k L : ℝ} (hL : L ∈ ModelFunctions.comparisonInterval k) :
    ∃ ν : ℝ, 0 < ν ∧ k < ν ^ 2 ∧ ν * L < Real.pi := by
  change 0 < L ∧ (0 < k → L < Real.pi / Real.sqrt k) at hL
  have hbound : Real.sqrt k < Real.pi / L := by
    by_cases hk : 0 < k
    · apply (lt_div_iff₀ hL.1).2
      simpa only [mul_comm] using (lt_div_iff₀ (Real.sqrt_pos.2 hk)).1 (hL.2 hk)
    · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hk)]
      exact div_pos Real.pi_pos hL.1
  obtain ⟨ν, hlow, hhigh⟩ := exists_between hbound
  have hν := (Real.sqrt_nonneg k).trans_lt hlow
  refine ⟨ν, hν, ?_, (lt_div_iff₀ hL.1).1 hhigh⟩
  by_cases hk : 0 ≤ k
  · calc
      k = Real.sqrt k ^ 2 := (Real.sq_sqrt hk).symm
      _ < ν ^ 2 := (pow_lt_pow_left₀ hlow (Real.sqrt_nonneg k) (by decide))
  · exact (lt_of_not_ge hk).trans_le (sq_nonneg ν)

private theorem derivative_cosine_barrier (ν L t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cos (ν * (x - L / 2)))
      (-Real.sin (ν * (t - L / 2)) * ν) t := by
  have h := ((hasDerivAt_id t).sub_const (L / 2)).const_mul ν
  simpa only [id_eq, mul_one] using h.cos

/-- The upper-support comparison on a model interval (C04.04). -/
theorem interval_comparison :
    Specs.Geo0701.C0404.intervalComparisonType := by
  intro k L u w hL hu hw hw0 hwL hw' hw'' hODE hsupport x hx
  have hLpos : 0 < L := hL.1
  obtain ⟨ν, hν, hkν, hνL⟩ := frequency_exists hL
  let φ : ℝ → ℝ := fun t => Real.cos (ν * (t - L / 2))
  have hφpos : ∀ t ∈ Icc 0 L, 0 < φ t := by
    intro t ht
    have hlo := mul_nonneg hν.le ht.1
    have hhi := mul_le_mul_of_nonneg_left ht.2 hν.le
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith only [hlo, hνL], by linarith only [hhi, hνL]⟩
  have hφ' (t : ℝ) := derivative_cosine_barrier ν L t
  have hφ'' (t : ℝ) : HasDerivAt (deriv φ) (-(ν ^ 2) * φ t) t := by
    have h := (((((hasDerivAt_id t).sub_const (L / 2)).const_mul ν).sin).neg).mul_const ν
    have heq : deriv φ = fun x => -Real.sin (ν * (x - L / 2)) * ν :=
      funext fun x => (hφ' x).deriv
    rw [heq]
    convert h using 1 <;> dsimp [φ]
    ring
  have hφneg (t : ℝ) (ht : t ∈ Icc 0 L) : deriv (deriv φ) t + k * φ t < 0 := by
    rw [(hφ'' t).deriv, ← add_mul]
    exact mul_neg_of_neg_of_pos (by linarith only [hkν]) (hφpos t ht)
  -- Divide by the positive barrier so that a negative minimum is interior.
  by_contra! hbad
  let g : ℝ → ℝ := fun t => (u t - w t) / φ t
  have hg : ContinuousOn g (Icc 0 L) :=
    (hu.sub hw).div (fun t _ => (hφ' t).continuousAt.continuousWithinAt)
      (fun t ht => (hφpos t ht).ne')
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx⟩ hg
  let q := g t
  have hq : q < 0 := (hmin hx).trans_lt (div_neg_of_neg_of_pos (sub_neg.2 hbad) (hφpos x hx))
  have ht' : t ∈ Ioo 0 L := by
    constructor
    · exact lt_of_le_of_ne ht.1 (by
        intro he
        have : q = 0 := by simp [q, g, ← he, hw0]
        exact hq.ne this)
    · exact lt_of_le_of_ne ht.2 (by
        intro he
        have : q = 0 := by simp [q, g, he, hwL]
        exact hq.ne this)
  have hcontact : q * φ t = u t - w t := div_mul_cancel₀ _ (hφpos t ht).ne'
  -- The curvature term of the barrier gives a strict gap at contact.
  let δ := q * (deriv (deriv φ) t + k * φ t)
  have hδ : 0 < δ := mul_pos_of_neg_of_neg hq (hφneg t ht)
  obtain ⟨h, V, hV, htV, hh, hht, hupper, hhineq⟩ := hsupport t ht' (δ / 2) (half_pos hδ)
  let F : ℝ → ℝ := fun y => h y - w y - q * φ y
  have hFt : F t = 0 := by
    dsimp [F]
    rw [hht, hcontact, sub_self]
  have hFmin : IsLocalMin F t := by
    have hn : Ioo 0 L ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht'
    filter_upwards [hV.mem_nhds htV, hn] with y hyV hy
    have hy' : y ∈ Icc 0 L := Ioo_subset_Icc_self hy
    have hle : q ≤ (u y - w y) / φ y := hmin hy'
    have hybound := (le_div_iff₀ (hφpos y hy')).1 hle
    rw [hFt]
    dsimp [F]
    linarith only [hybound, hupper y hyV]
  have hhd (y : ℝ) (hy : y ∈ V) : DifferentiableAt ℝ h y :=
    ((hh y hy).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hwd (y : ℝ) (hy : y ∈ Ioo 0 L) : DifferentiableAt ℝ w y :=
    (hw' y hy).differentiableAt (isOpen_Ioo.mem_nhds hy)
  have hFcont : ContinuousAt F t :=
    ((hhd t htV).sub (hwd t ht')).sub ((hφ' t).differentiableAt.const_mul q)
      |>.continuousAt
  have hdiff : deriv F =ᶠ[𝓝 t] fun y => deriv h y - deriv w y - q * deriv φ y := by
    filter_upwards [hV.mem_nhds htV, isOpen_Ioo.mem_nhds ht'] with y hyV hy
    exact (((hhd y hyV).hasDerivAt.sub (hwd y hy).hasDerivAt).sub
      ((hφ' y).const_mul q)).deriv.trans (by rw [(hφ' y).deriv])
  have hhdd : DifferentiableAt ℝ (deriv h) t :=
    (((hh t htV).contDiffAt (hV.mem_nhds htV)).derivWithin
      (m := 1) (by simp)).differentiableAt_one
  have hwdd : DifferentiableAt ℝ (deriv w) t :=
    (hw'' t ht').differentiableAt (isOpen_Ioo.mem_nhds ht')
  have hFdd : deriv (deriv F) t =
      deriv (deriv h) t - deriv (deriv w) t - q * deriv (deriv φ) t := by
    rw [hdiff.deriv_eq]
    exact ((hhdd.hasDerivAt.sub hwdd.hasDerivAt).sub
      ((hφ'' t).const_mul q)).deriv.trans (by rw [(hφ'' t).deriv])
  have hFnonneg := second_derivative_nonneg_at_local_min hFmin hFcont
  have hidentity : deriv (deriv h) t + k * h t =
      deriv (deriv F) t + 1 + δ := by
    rw [hFdd, ← hODE t ht']
    dsimp [δ]
    have he : h t = w t + q * φ t := by
      change h t - w t - q * φ t = 0 at hFt
      linarith only [hFt]
    rw [he]
    ring
  linarith only [hidentity, hFnonneg, hhineq, hδ]

end Geo0701.C0404
