import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C06_DITZIAN_INVERSE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.WeightedDerivative
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.WeightedDifference
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.InverseBlocks

namespace JointExpansions.AN13
open Polynomial

universe u

theorem ditzianInverse : Expected.ditzianInverse.{u} := by
  intro r hr
  obtain ⟨A, hA, hder⟩ := weightedDerivative.{u} r hr
  obtain ⟨B, hB, hdiff⟩ := weightedModulus_polynomial.{u} r hr
  obtain ⟨D, hD, hblocks⟩ := inverseBlocks.{u,u} r hr (B * A) (by positivity)
  refine ⟨D, hD, ?_⟩
  intro 𝕂 inst f n hn
  have ht : 0 < 1 / (n : ℝ) := by positivity
  let V := fun k : ℕ => intervalPoly 𝕂 (-1) 1 k
  have hmono : Monotone V := by
    intro i j hij
    exact Submodule.map_mono (degreeLE_mono (WithBot.coe_le_coe.mpr hij))
  have hfin : ∀ m, FiniteDimensional 𝕂 (V m) := by
    intro m
    unfold V
    rw [intervalPoly_span]
    exact FiniteDimensional.span_of_finite 𝕂 ((Set.finite_Iic m).image _)
  refine hblocks V hmono hfin n hn (fun g => weightedModulus r g (1 / (n : ℝ)))
    (fun x y => weightedModulus_add_le r x y _ ht) ?_
    (fun x => weightedModulus_le r x _ ht) ?_ f
  · rintro _ ⟨P, hP, rfl⟩
    have hp : P.degree ≤ 0 := by simpa using mem_degreeLE.mp hP
    rw [eq_C_of_degree_le_zero hp]
    have hc : intervalRestrict 𝕂 (-1) 1 (Polynomial.C (P.coeff 0)) =
        ContinuousMap.const SymmInterval (P.coeff 0) := by
      ext x
      exact eval_C
    rw [hc]
    exact weightedModulus_const r hr _ _ ht
  · rintro m hm _ ⟨P, hP, rfl⟩
    have hd : ‖weightedPolyDerivative r P‖ ≤
        A * (m : ℝ) ^ r * ‖intervalRestrict 𝕂 (-1) 1 P‖ := by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      have hw : 0 ≤ endpointWeight x := Real.sqrt_nonneg _
      change ‖(endpointWeight x : 𝕂) ^ r * ((derivative^[r] P).eval (x.val : 𝕂))‖ ≤ _
      simpa [norm_mul, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg hw] using hder 𝕂 m hm P (mem_degreeLE.mp hP) x
    refine (hdiff P _ ht).trans ?_
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
    rw [mul_pow]
    ring

end JointExpansions.AN13
