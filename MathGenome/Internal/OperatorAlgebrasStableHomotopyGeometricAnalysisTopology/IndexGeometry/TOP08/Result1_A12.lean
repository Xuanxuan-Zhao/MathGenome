import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_A12
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.GaussPoisson
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.GaussLimit

open Filter Topology Matrix Complex
namespace IndexGeometry.TOP08

private lemma scaledPoisson {n : ℕ} (A : Gauss.Mat n) (h : (Gauss.realMat A).IsHermitian)
    (he : ∀ x : Fin n → ℤ, Even (x ⬝ᵥ A *ᵥ x)) {t : ℝ} (ht : 0 < t) :
    Gauss.left n t = Gauss.factor h t * Gauss.dual h t := by
  have hf : GaussPoisson.factor A h t = Gauss.factor h t := by
    apply Finset.prod_congr rfl
    intro i _
    have hr : 0 < (GaussPoisson.coeff t (h.eigenvalues i)).re := by
      simpa [GaussPoisson.coeff] using ht
    exact (Complex.inv_cpow _ _ (fun e => (Complex.arg_eq_pi_iff.mp e).1.not_ge hr.le)).trans
      (Complex.cpow_neg _ _).symm
  have hd (y : Fin n → ℤ) : GaussPoisson.dual A h t y =
      Complex.exp (-↑Real.pi * Gauss.spectralQ h
        (fun j => ((t : ℂ) - I * h.eigenvalues j)⁻¹) (Gauss.lattice y)) := by
    unfold GaussPoisson.dual Gauss.spectralQ
    apply congrArg Complex.exp
    apply congrArg (fun z : ℂ => -(Real.pi : ℂ) * z)
    apply Finset.sum_congr rfl
    intro i _
    rw [div_eq_mul_inv, mul_comm]
    rfl
  have hp := (GaussPoisson.identity A h he t ht).2.2
  rw [hf, tsum_congr hd] at hp
  change (Real.sqrt t : ℂ)^n * (∑' x : Fin n → ℤ, GaussPoisson.primal t x) = _
  rw [hp, mul_left_comm]
  rfl

private lemma eight_dvd_of_phase (s : ℤ)
    (h : Complex.exp (↑Real.pi * I * (s : ℂ) / 4) = 1) : (8 : ℤ) ∣ s := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k, ?_⟩
  have hp : (Real.pi : ℂ) * I ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero
  have hs : (s : ℂ) = 8 * (k : ℂ) := by
    apply mul_left_cancel₀ hp
    linear_combination 4 * hk
  exact_mod_cast hs

/-- TOP08-1.A12, in any integral lattice basis. The Gaussian limits
also apply to the rank-zero lattice. -/
theorem evenUnimodularSignature {n : ℕ} (A : Gauss.Mat n) (hs : A.IsSymm)
    (hu : IsUnit A.det) (he : ∀ x : Fin n → ℤ, Even (x ⬝ᵥ A *ᵥ x)) :
    (8 : ℤ) ∣ signature (Gauss.realMat A).toBilin' := by
  have h : (Gauss.realMat A).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (hs.map (Int.castRingHom ℝ))
  have eq : Gauss.left n =ᶠ[𝓝[>] (0 : ℝ)] fun t => Gauss.factor h t * Gauss.dual h t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact scaledPoisson A h he ht
  have lim := (Gauss.factor_limit h hu).mul (Gauss.dual_limit h hu he)
  rw [mul_one] at lim
  exact eight_dvd_of_phase _ (tendsto_nhds_unique lim ((Gauss.left_limit n).congr' eq))

end IndexGeometry.TOP08
