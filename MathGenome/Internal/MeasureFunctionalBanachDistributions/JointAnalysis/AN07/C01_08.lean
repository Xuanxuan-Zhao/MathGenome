import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_08

namespace JointAnalysis.AN07.C01_08

theorem hilbert_quotient : Spec.HilbertQuotient := by
  intro 𝕜 H _ _ _ _ M hM
  let : CompleteSpace M := hM.completeSpace_coe
  let e := M.quotientEquivOrthogonal.symm
  have he (z : M.orthogonal) : e z = M.mkQ z.val :=
    M.quotientEquivOrthogonal_symm_eq_mk z.val z.property
  refine ⟨⟨e, he⟩, ⟨inferInstance⟩, Submodule.Quotient.completeSpace M, ?_⟩
  intro q
  obtain ⟨z, rfl⟩ := e.surjective q
  have hz : ‖z.val‖ = ‖e z‖ := (e.norm_map z).symm
  refine ⟨z.val, z.property, (he z).symm, hz, ?_⟩
  intro x hx
  constructor
  · rw [hz, ← hx]
    exact Submodule.Quotient.norm_mk_le M x
  refine ⟨fun h => ?_, fun h => congrArg norm h⟩
  have hu : x - z.val ∈ M := by
    apply M.ker_mkQ.le
    rw [LinearMap.mem_ker, map_sub, hx, he, sub_self]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x - z.val) z.val
    ((M.mem_orthogonal _).mp z.property _ hu)
  rw [sub_add_cancel, h, ← sq, ← sq] at hp
  have hzero : ‖x - z.val‖ ^ 2 = 0 := add_right_cancel (hp.symm.trans (zero_add _).symm)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))

end JointAnalysis.AN07.C01_08
