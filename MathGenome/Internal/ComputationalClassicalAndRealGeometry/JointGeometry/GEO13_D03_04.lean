import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C03_06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_04_Lower
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_04_Restriction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_04

namespace JointGeometry.GEO13

open MvPolynomial

theorem cubePolynomial_mem_quadraticModule :
    Specs.JointGeometry.GEO13.cubePolynomial_mem_quadraticModule := by
  intro n ε hε
  apply putinar cubeGenerator
  · refine ⟨((2 + n : ℕ) : ℝ), Nat.cast_pos.mpr (by omega), ?_⟩
    refine ⟨0, zero_mem_sumOfSquares, fun _ => 1, fun _ => one_mem_sumOfSquares, ?_⟩
    simp [Specs.JointGeometry.GEO13.cubeGenerator, Finset.sum_sub_distrib, map_ofNat]
  · intro x hx
    change ∀ i, 0 ≤ eval x (cubeGenerator i) at hx
    simpa only [Specs.JointGeometry.GEO13.cubePolynomial, map_add, map_mul, eval_C] using
      add_pos_of_nonneg_of_pos (mul_nonneg (hx (Fin.castAdd n (0 : Fin 2)))
        (hx (Fin.castAdd n (1 : Fin 2)))) hε

theorem cubeDegreeLowerBound : Specs.JointGeometry.GEO13.cubeDegreeLowerBound := by
  obtain ⟨c, hc, hSquare⟩ := CubeDegree.squareDegreeLowerBound
  refine ⟨c, hc, ?_⟩
  intro n ε r σ₀ σ hε hεupper h₀ hσ hIdentity hDegree₀ hDegree
  obtain ⟨hFree, hFirst, hSecond, hEq, hBound₀, hBound₁, hBound₂, _⟩ :=
    restrictCubeCertificate n r ε σ₀ σ h₀ hσ hIdentity hDegree₀ hDegree
  have hGenerator (i : Fin 2) : CubeDegree.squareGenerator i = cubeGenerator i := rfl
  apply hSquare ε r _ _ _ hε hεupper
  exact ⟨hFree, hFirst, hSecond, by simpa only [hGenerator, mul_comm] using hEq, hBound₀,
    by simpa only [hGenerator, mul_comm] using hBound₁,
    by simpa only [hGenerator, mul_comm] using hBound₂⟩

theorem cubePolynomial_zero : Specs.JointGeometry.GEO13.cubePolynomial_zero := by
  intro n
  have hPre := cubePolynomial_zero_mem_preordering n
  exact ⟨fun _ hx => eval_nonneg_of_mem_generatedPreordering cubeGenerator hx hPre,
    hPre, cubePolynomial_zero_not_mem_quadraticModule n⟩

end JointGeometry.GEO13
