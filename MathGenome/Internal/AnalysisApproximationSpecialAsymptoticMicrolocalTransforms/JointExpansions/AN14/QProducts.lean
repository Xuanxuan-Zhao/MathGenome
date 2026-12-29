import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.QProducts
import Mathlib.Analysis.SpecialFunctions.Log.Summable

namespace JointExpansions.AN14

noncomputable def qProd := Specs.qProd
noncomputable def qProdInf := Specs.qProdInf

theorem qProd_hasProd {Q : ℂ} (hQ : ‖Q‖ < 1) :
    HasProdLocallyUniformlyOn (fun j : ℕ => fun x : ℂ => 1 - x * Q ^ j)
      (fun x => qProdInf x Q) Set.univ := by
  apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
    (f := fun x : ℂ => x) continuousOn_id
  simp only [qProdInf, Specs.qProdInf, sub_eq_add_neg]
  refine Summable.hasProdUniformlyOn_nat_one_add (f := fun j x => -(x * Q ^ j)) hK
    ((summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left R) ?_ ?_
  · exact Filter.Eventually.of_forall fun j x hx => by
      rw [norm_neg, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (hR x hx) (by positivity)
  · intro j
    fun_prop

theorem qProd_converges {Q : ℂ} (hQ : ‖Q‖ < 1) :
    TendstoLocallyUniformlyOn (fun N x => qProd x Q N) (fun x => qProdInf x Q)
      Filter.atTop Set.univ :=
  (qProd_hasProd hQ).tendstoLocallyUniformlyOn_finsetRange

theorem qProdInf_entire {Q : ℂ} (hQ : ‖Q‖ < 1) :
    Differentiable ℂ (fun x => qProdInf x Q) := by
  apply differentiableOn_univ.mp
  refine (qProd_converges hQ).differentiableOn (Filter.Eventually.of_forall ?_) isOpen_univ
  intro N
  unfold qProd Specs.qProd
  fun_prop

theorem qProdInf_ne_zero {x Q : ℂ} (hQ : ‖Q‖ < 1)
    (h : ∀ j : ℕ, 1 - x * Q ^ j ≠ 0) : qProdInf x Q ≠ 0 := by
  simp only [qProdInf, Specs.qProdInf, sub_eq_add_neg] at h ⊢
  refine tprod_one_add_ne_zero_of_summable (f := fun j : ℕ => -(x * Q ^ j)) h ?_
  simpa only [norm_neg, norm_mul, norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_left ‖x‖

theorem qProdInf_shift (x : ℂ) {Q : ℂ} (hQ : ‖Q‖ < 1) :
    qProdInf x Q = (1 - x) * qProdInf (Q * x) Q := by
  have ht : (fun j : ℕ => 1 - x * Q ^ (j + 1)) =
      (fun j : ℕ => 1 - Q * x * Q ^ j) := by
    funext j
    rw [pow_succ', ← mul_assoc, mul_comm x Q]
  unfold qProdInf Specs.qProdInf
  rw [tprod_eq_zero_mul' (f := fun j : ℕ => 1 - x * Q ^ j)]
  · rw [pow_zero, mul_one, ht]
  · rw [ht]
    exact ((qProd_hasProd hQ).hasProd (Set.mem_univ (Q * x))).multipliable

end JointExpansions.AN14
