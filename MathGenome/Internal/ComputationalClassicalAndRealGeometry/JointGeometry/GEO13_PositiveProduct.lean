import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PositiveProduct
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SpectralMeasure.PolarDecomposition

namespace JointGeometry.GEO13_PositiveProduct

open Function
open ExpandedFA.SpectralMeasure.PolarDecomposition

private theorem isPositive_mul_of_commute
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A B : H →L[ℝ] H} (hA : A.IsPositive) (hB : B.IsPositive)
    (hAB : Commute A B) : (A * B).IsPositive := by
  let S := Spec.positiveSqrtValue A
  let R := Spec.positiveSqrtValue B
  obtain ⟨hS, hSS⟩ : S.IsPositive ∧ S * S = A := positiveSqrt_properties A hA
  obtain ⟨hR, hRR⟩ : R.IsPositive ∧ R * R = B := positiveSqrt_properties B hB
  have hSR : Commute S R :=
    positiveSqrt_commutes B S (positiveSqrt_commutes A B hAB.symm).symm
  have hstar : star (S * R) = S * R := by
    rw [star_mul, hR.isSelfAdjoint.star_eq, hS.isSelfAdjoint.star_eq, hSR.symm.eq]
  have hsq : (S * R) * (S * R) = A * B := by
    rw [hSR.symm.mul_mul_mul_comm, hSS, hRR]
  have hpos : (star (S * R) * (S * R)).IsPositive :=
    ContinuousLinearMap.isPositive_adjoint_comp_self (S * R)
  rwa [hstar, hsq] at hpos

/-- A finite product of commuting positive contractions is positive. -/
theorem positiveProduct : Specs.JointGeometry.GEO13_PositiveProduct.positiveProductType := by
  intro H _ _ _ ι s T hcomm hpos hnorm
  -- The square root exists for every bounded positive operator.
  clear hnorm
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty]
    exact ContinuousLinearMap.isPositive_one
  | @insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem s i T hcomm hi]
    apply isPositive_mul_of_commute
    · exact hpos i (Finset.mem_insert_self i s)
    · exact ih _ (fun j hj => hpos j (Finset.mem_insert_of_mem hj))
    · apply Finset.noncommProd_commute
      intro j hj
      exact hcomm (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
        (fun hij => hi (hij ▸ hj))

end JointGeometry.GEO13_PositiveProduct
