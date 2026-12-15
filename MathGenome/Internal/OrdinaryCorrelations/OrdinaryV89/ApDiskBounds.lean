import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDiskBounds
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Polynomial.Basic

open Metric Polynomial Set
open scoped Topology

namespace OrdinaryV89.ApDiskBounds

theorem maximumModulus : ApDiskBoundsSpec.maximumModulus := by
  intro f a r hr hf hc
  have hcl := closure_ball a hr.ne'
  have hd : DiffContOnCl ℂ f (ball a r) := ⟨hf, hcl.symm ▸ hc⟩
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    isBounded_ball ⟨a, mem_ball_self hr⟩ hd
  rw [frontier_ball a hr.ne'] at hw
  rw [hcl] at hmax
  exact ⟨w, hw, fun z hz ↦ hmax hz⟩

theorem constantOfLocalMaximum : ApDiskBoundsSpec.constantOfLocalMaximum := by
  intro U f a hU hconn hf ha hmax
  have hd : ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ f z :=
    Filter.mem_of_superset (hU.mem_nhds ha)
      (fun z hz ↦ hf.differentiableAt (hU.mem_nhds hz))
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hconn ha (Complex.eventually_eq_of_isLocalMax_norm hd hmax)

theorem halfPlaneDiskBound : ApDiskBoundsSpec.halfPlaneDiskBound := by
  intro g a r _ hg hRe haRe haIm z hz
  have hden (w : ℂ) (hw : w ∈ ball a r) : g w + g a ≠ 0 := by
    intro he
    have hre := congrArg Complex.re he
    simp only [Complex.add_re, Complex.zero_re] at hre
    linarith [hRe w hw]
  let F : ℂ → ℂ := fun w ↦ (g w - g a) / (g w + g a)
  have hF : DifferentiableOn ℂ F (ball a r) :=
    (hg.sub_const (g a)).div (hg.add_const (g a)) hden
  have hFa : F a = 0 := by simp [F]
  have hmap : MapsTo F (ball a r) (closedBall (F a) 1) := by
    intro w hw
    rw [mem_closedBall, hFa, dist_zero_right]
    have hn : ‖g w - g a‖ ≤ ‖g w + g a‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re,
        Complex.sub_im, Complex.add_im, haIm, sub_zero, add_zero]
      nlinarith [mul_nonneg (hRe w hw) haRe.le]
    exact (norm_div _ _).trans_le ((div_le_one₀ (norm_pos_iff.mpr (hden w hw))).mpr hn)
  refine ⟨hden z hz, ?_⟩
  simpa [F, hFa, dist_eq_norm_sub, div_eq_mul_inv, mul_comm] using
    Complex.dist_le_div_mul_dist_of_mapsTo_ball hF hmap hz

theorem polynomialHasRoot : ApDiskBoundsSpec.polynomialHasRoot := by
  intro P hP
  exact Complex.exists_root (natDegree_pos_iff_degree_pos.mp hP)

private theorem normalizedProductCoeffs (s : Multiset ℂ) :
    let Q : Polynomial ℂ := (s.map fun ρ ↦ 1 - C (1 / ρ) * X).prod
    Q.coeff 0 = 1 ∧ Q.coeff 1 = -(s.map fun ρ ↦ 1 / ρ).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons ρ s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons] at *
    rcases ih with ⟨hzero, hone⟩
    have hfactor₀ : (1 - C (1 / ρ) * X : Polynomial ℂ).coeff 0 = 1 := by
      simp [coeff_sub]
    have hfactor₁ : (1 - C (1 / ρ) * X : Polynomial ℂ).coeff 1 = -(1 / ρ) := by
      simp [coeff_sub, coeff_one]
    rw [mul_coeff_zero, mul_coeff_one, hfactor₀, hfactor₁, hzero, hone]
    simp [add_comm]

theorem normalizedRootFactorization : ApDiskBoundsSpec.normalizedRootFactorization := by
  intro P hP
  have hroot (ρ : ℂ) (hρ : ρ ∈ P.roots) : ρ ≠ 0 := by
    rintro rfl
    have h : P.eval 0 = 0 := isRoot_of_mem_roots hρ
    rw [hP] at h
    exact one_ne_zero h
  have hl : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro h
    simp [h] at hP)
  have hs := IsAlgClosed.splits P
  have hprod (z : ℂ) : P.eval z = (P.roots.map fun ρ ↦ 1 - z / ρ).prod := by
    calc
      P.eval z = P.eval z / P.eval 0 := by simp [hP]
      _ = (P.roots.map fun ρ ↦ z - ρ).prod / (P.roots.map fun ρ ↦ -ρ).prod := by
        rw [hs.eval_eq_prod_roots z, hs.eval_eq_prod_roots 0]
        simp only [zero_sub]
        exact mul_div_mul_left _ _ hl
      _ = (P.roots.map fun ρ ↦ (z - ρ) / (-ρ)).prod := Multiset.prod_map_div.symm
      _ = (P.roots.map fun ρ ↦ 1 - z / ρ).prod := by
        apply congrArg Multiset.prod
        apply Multiset.map_congr rfl
        intro ρ hρ
        field_simp [hroot ρ hρ]
        exact neg_sub _ _
  refine ⟨hroot, hprod, ?_⟩
  have hpoly : P = (P.roots.map fun ρ ↦ 1 - C (1 / ρ) * X).prod := by
    apply Polynomial.funext
    intro z
    rw [hprod z, eval_multiset_prod, Multiset.map_map]
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro ρ _
    simp only [Function.comp_apply, eval_sub, eval_one, eval_mul, eval_C, eval_X,
      div_eq_mul_inv, one_mul]
    rw [mul_comm z]
  calc
    P.coeff 1 = ((P.roots.map fun ρ ↦ 1 - C (1 / ρ) * X).prod).coeff 1 :=
      congrArg (fun Q : Polynomial ℂ ↦ Q.coeff 1) hpoly
    _ = -(P.roots.map fun ρ ↦ 1 / ρ).sum := (normalizedProductCoeffs P.roots).2

end OrdinaryV89.ApDiskBounds
