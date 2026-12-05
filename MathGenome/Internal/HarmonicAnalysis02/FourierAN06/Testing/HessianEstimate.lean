import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.HessianEstimate
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.RieszTransforms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section

open MeasureTheory Filter
open scoped LineDeriv Laplacian FourierTransform

namespace FourierAN06.Testing.HessianEstimate

open Specs.FourierAN06.Testing.HessianEstimate
open P102.Specs.U3 (Euclidean Test)
open P102.Specs.U3.Riesz (F2 symbolAtOrigin symbolValue)
open P102.U2.CZLpData (Exponent Space StrongOperator Agrees)
open Specs.FourierAN06.Testing.RieszTransforms (rieszL2Value)

theorem composed_multiplier : composedMultiplier := by
  intro d hd i j f
  have hi := (RieszTransforms.full_theorem d hd i).1 0 (rieszL2Value j f)
  have hj := (RieszTransforms.full_theorem d hd j).1 0 f
  let : Nonempty (Fin d) := ⟨i⟩
  filter_upwards [hi, hj, volume.ae_ne (0 : Euclidean d)] with ξ hiξ hjξ hξ
  rw [hiξ, hjξ, ← mul_assoc]
  have hnorm : (‖ξ‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hξ
  congr 1
  simp only [symbolAtOrigin, ite_eq_right hξ, symbolValue, Complex.ofReal_div]
  field_simp
  ring_nf
  simp [Complex.I_sq]

private theorem fourier_coordinate_derivative {d : ℕ} (i : Fin d) (u : Test d)
    (ξ : Euclidean d) :
    (𝓕 (∂_{P102.U3.coordinateVector i} u)) ξ =
      (2 * Real.pi * Complex.I) * (ξ i : ℂ) * (𝓕 u) ξ := by
  rw [SchwartzMap.fourier_lineDerivOp_eq]
  have hg : (fun x : Euclidean d => inner ℝ x (P102.U3.coordinateVector i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (P102.U3.coordinateVector i)).hasTemperateGrowth
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hg]
  simp only [P102.U3.coordinateVector, EuclideanSpace.inner_basisFun_real,
    Complex.real_smul, smul_eq_mul, mul_assoc]

private theorem fourier_hessian_entry {d : ℕ} (i j : Fin d) (u : Test d) (ξ : Euclidean d) :
    (𝓕 (hessianEntry i j u)) ξ =
      -(2 * Real.pi : ℂ) ^ 2 * (ξ i : ℂ) * (ξ j : ℂ) * (𝓕 u) ξ := by
  simp only [hessianEntry, fourier_coordinate_derivative]
  calc
    _ = (2 * Real.pi : ℂ) ^ 2 * Complex.I ^ 2 * (ξ i : ℂ) * (ξ j : ℂ) * (𝓕 u) ξ := by ring
    _ = _ := by rw [Complex.I_sq]; ring

private theorem fourier_negative_laplacian {d : ℕ} (u : Test d) (ξ : Euclidean d) :
    (𝓕 (-Δ u)) ξ = (2 * Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 * (𝓕 u) ξ := by
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ)]
  change (𝓕 (-∑ i : Fin d, hessianEntry i i u)) ξ = _
  simp only [FourierTransform.fourier_neg, FourierTransform.fourier_sum, neg_apply, sum_apply]
  simp_rw [fourier_hessian_entry]
  have hnorm : (‖ξ‖ : ℂ) ^ 2 = ∑ i : Fin d, (ξ i : ℂ) ^ 2 := by
    exact_mod_cast EuclideanSpace.real_norm_sq_eq ξ
  rw [hnorm, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem fourierL2_schwartz_ae {d : ℕ} (u : Test d) :
    (F2 d (u.toLp 2) : Euclidean d → ℂ) =ᵐ[volume] (𝓕 u : Test d) := by
  change (𝓕 (u.toLp 2) : Lp ℂ 2 volume) =ᵐ[volume] _
  rw [SchwartzMap.toLp_fourier_eq]
  exact (𝓕 u).coeFn_toLp 2

theorem l2_identity : l2Identity := by
  intro d hd i j u
  apply (F2 d).injective
  apply Lp.ext
  let : Nonempty (Fin d) := ⟨i⟩
  filter_upwards [composed_multiplier d hd i j ((-Δ u).toLp 2),
    fourierL2_schwartz_ae (hessianEntry i j u), fourierL2_schwartz_ae (-Δ u),
    volume.ae_ne (0 : Euclidean d)] with ξ hmul hh hl hξ
  rw [hmul, hh, hl, fourier_hessian_entry, fourier_negative_laplacian]
  have hnorm : (‖ξ‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hξ
  field_simp

set_option maxHeartbeats 600000 in
private theorem lp_identity {d : ℕ} (hd : 1 ≤ d) (p : Exponent)
    (R : Fin d → StrongOperator d p) (hR : ∀ k, Agrees (rieszL2Value k) p (R k))
    (i j : Fin d) (u : Test d) :
    (hessianEntry i j u).toLp p.val = R i (R j ((-Δ u).toLp p.val)) := by
  let f := -Δ u
  let g := rieszL2Value j (f.toLp 2)
  have hj := hR j f (f.memLp p.val) (f.memLp 2)
  have hg₂ : MemLp (g : Euclidean d → ℂ) 2 volume := Lp.memLp g
  have hgp : MemLp (g : Euclidean d → ℂ) p.val volume :=
    (memLp_congr_ae hj).mp (Lp.memLp (R j (f.toLp p.val)))
  have hgp_eq : hgp.toLp g = R j (f.toLp p.val) :=
    Lp.ext (hgp.coeFn_toLp.trans hj.symm)
  have hi := hR i g hgp hg₂
  rw [hgp_eq, Lp.toLp_coeFn g hg₂] at hi
  change (R i (R j ((-Δ u).toLp p.val)) : Euclidean d → ℂ) =ᵐ[volume]
    (rieszL2Value i (rieszL2Value j ((-Δ u).toLp 2)) : Euclidean d → ℂ) at hi
  rw [← l2_identity d hd i j u] at hi
  apply Lp.ext
  exact (((hessianEntry i j u).coeFn_toLp p.val).trans
    ((hessianEntry i j u).coeFn_toLp 2).symm).trans hi.symm

private theorem coordinate_actions {d : ℕ} (hd : 1 ≤ d) (p : Exponent) :
    ∃ R : Fin d → StrongOperator d p, ∀ k, Agrees (rieszL2Value k) p (R k) := by
  have hex (k : Fin d) : ∃ R : StrongOperator d p, Agrees (rieszL2Value k) p R := by
    obtain ⟨_, _, _, _, R, _, _, _, _, _, _, hR, _, _, _⟩ :=
      RieszTransforms.full_theorem d hd k
    exact ⟨R p, hR p⟩
  exact Classical.axiomOfChoice hex

private theorem norm_toLp_neg {d : ℕ} (p : Exponent) (v : Test d) :
    ‖(-v).toLp p.val‖ = ‖v.toLp p.val‖ := by
  change ‖SchwartzMap.toLpCLM ℂ ℂ p.val volume (-v)‖ =
    ‖SchwartzMap.toLpCLM ℂ ℂ p.val volume v‖
  rw [map_neg, norm_neg]

private theorem uniform_composition_bound {d : ℕ} (p : Exponent) (R : Fin d → StrongOperator d p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i j : Fin d) (f : Space d p.val),
      ‖R i (R j f)‖ ≤ C * ‖f‖ := by
  let B : ℝ := ∑ k : Fin d, ‖R k‖
  have hB (k : Fin d) : ‖R k‖ ≤ B :=
    Finset.single_le_sum (fun l _ => norm_nonneg (R l)) (Finset.mem_univ k)
  refine ⟨B ^ 2, sq_nonneg B, fun i j f => ?_⟩
  calc
    ‖R i (R j f)‖ ≤ B * ‖R j f‖ := (R i).le_of_opNorm_le (hB i) _
    _ ≤ B * (B * ‖f‖) :=
      mul_le_mul_of_nonneg_left ((R j).le_of_opNorm_le (hB j) f) ((norm_nonneg (R i)).trans (hB i))
    _ = B ^ 2 * ‖f‖ := by rw [pow_two, mul_assoc]

theorem hessian_estimate : estimate := by
  intro d hd p
  obtain ⟨R, hR⟩ := coordinate_actions hd p
  obtain ⟨C, hC, hbound⟩ := uniform_composition_bound p R
  refine ⟨C, hC, fun i j u => ?_⟩
  have hnorm := congrArg (fun w : Space d p.val => ‖w‖) (lp_identity hd p R hR i j u)
  have h := hbound i j ((-Δ u).toLp p.val)
  rw [norm_toLp_neg p (Δ u)] at h
  exact hnorm.le.trans h

end FourierAN06.Testing.HessianEstimate
