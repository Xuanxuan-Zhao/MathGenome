import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_AUERBACH

namespace JointAnalysis.AN08

open Module

/-- AN08-C05-AUERBACH, Proposition 5.3. -/
theorem auerbachCoordinates : Specs.auerbachCoordinates := by
  intro 𝕜 E _ _ _ _ n _ hn
  let := FiniteDimensional.proper_rclike 𝕜 E
  let e := finBasisOfFinrankEq 𝕜 E hn
  -- A normalized copy of the initial basis witnesses a positive determinant norm.
  let w := fun i => (‖e i‖ : 𝕜)⁻¹
  have hw : ∀ i, IsUnit (w i) := by
    intro i
    simp [w, e.ne_zero i]
  let u := e.isUnitSMul hw
  let S := Set.univ.pi (fun _ : Fin n => Metric.sphere (0 : E) 1)
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_sphere _ _
  have hu : (⇑u) ∈ S := by
    intro i _
    simp only [Metric.mem_sphere, dist_zero_right, u, Basis.isUnitSMul_apply, w]
    exact norm_smul_inv_norm (e.ne_zero i)
  have hc : Continuous (fun v => ‖e.det v‖) := e.continuous_toMatrix.matrix_det.norm
  obtain ⟨v, hv, hmax⟩ := hS.exists_isMaxOn ⟨_, hu⟩ hc.continuousOn
  have hp : 0 < ‖e.det v‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr (e.isUnit_det u).ne_zero) (hmax hu)
  obtain ⟨hli, hspan⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hp))
  let b := Basis.mk hli hspan.ge
  let f : Fin n → E →L[𝕜] 𝕜 := fun i =>
    ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
  have hb (i) : ‖b i‖ = 1 := by
    simpa [b, Basis.coe_mk] using hv i (Set.mem_univ i)
  have hbi (i j) : f i (b j) = if i = j then 1 else 0 := by
    change b.coord i (b j) = _
    simp [Basis.coord_apply, Finsupp.single_apply, eq_comm]
  have hf (i) : ‖f i‖ = 1 := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_of_unit_norm zero_le_one fun y hy => ?_
      have hyS : Function.update v i y ∈ S := by
        intro j hj
        by_cases h : j = i
        · subst j
          simp [hy]
        · rw [Function.update_of_ne h]
          exact hv j hj
      have hdet : e.det v * f i y = e.det (Function.update v i y) :=
        DFunLike.congr_fun (e.det_smul_mk_coord_eq_det_update hli hspan.ge i) y
      apply le_of_mul_le_mul_left _ hp
      rw [mul_one, ← norm_mul, hdet]
      exact hmax hyS
    · simpa [hbi, hb] using (f i).le_opNorm (b i)
  refine ⟨b, f, hbi, fun i => ⟨hb i, hf i⟩, fun a => ⟨?_, ?_⟩⟩
  · refine Finset.sup'_le _ _ fun i _ => ?_
    have heval : f i (∑ j, a j • b j) = a i := by
      simp [map_sum, hbi]
    simpa only [heval, hf, one_mul] using (f i).le_opNorm (∑ j, a j • b j)
  · simpa only [norm_smul, hb, mul_one] using
      norm_sum_le (Finset.univ : Finset (Fin n)) (fun j => a j • b j)

end JointAnalysis.AN08
