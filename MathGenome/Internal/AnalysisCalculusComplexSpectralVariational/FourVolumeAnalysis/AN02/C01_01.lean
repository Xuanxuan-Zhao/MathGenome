import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C01_01

open Filter Set Topology

namespace FourVolumeAnalysis.AN02

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def unitBallSup (A : E →L[ℝ] F) : ℝ :=
  sSup {r : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ ‖A v‖ = r}

theorem opNorm_eq_unitBall_sup (A : E →L[ℝ] F) :
    ‖A‖ = unitBallSup A := by
  let R := {r : ℝ | ∃ v : E, ‖v‖ ≤ 1 ∧ ‖A v‖ = r}
  have hz : (0 : ℝ) ∈ R := ⟨0, by simp, by simp⟩
  have hu : ‖A‖ ∈ upperBounds R := by
    rintro _ ⟨v, hv, rfl⟩
    exact (A.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have hb : BddAbove R := ⟨_, hu⟩
  refine le_antisymm (A.opNorm_le_bound' (le_csSup hb hz) ?_) (csSup_le ⟨_, hz⟩ hu)
  intro v hv
  have hunit : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hv]
  have h := le_csSup hb (show ‖A (‖v‖⁻¹ • v)‖ ∈ R from ⟨_, hunit, rfl⟩)
  rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_eq_div] at h
  exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv))).mp h

theorem norm_apply_le (A : E →L[ℝ] F) (v : E) : ‖A v‖ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v

theorem norm_comp_le {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : F →L[ℝ] G) (A : E →L[ℝ] F) : ‖B.comp A‖ ≤ ‖B‖ * ‖A‖ := B.opNorm_comp_le A

theorem remainder_eq (f : E → F) (A : E →L[ℝ] F) (x h : E) :
    D04.remainder f A x h = f (x + h) - f x - A h := rfl

theorem remainder_limitWithin_iff (S : Set E) (f : E → F) (A : E →L[ℝ] F) (x : E) (_hx : x ∈ S) :
    Tendsto (fun h => ‖D04.remainder f A x h‖ / ‖h‖)
      (𝓝[{h | x + h ∈ S} \ {0}] 0) (𝓝 0) ↔ HasFDerivWithinAt f A S x := by
  exact (D04.relativeApproximation_iff_remainder_limit S f A x).symm.trans
    (D04.relativeApproximation_iff_hasFDerivWithinAt S f A x)

theorem remainder_limit_iff (U : Set E) (f : E → F) (A : E →L[ℝ] F) (x : E)
    (_hU : IsOpen U) (_hx : x ∈ U) :
    Tendsto (fun h => ‖D04.remainder f A x h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) ↔
      HasFDerivAt f A x := by
  simpa [Set.sdiff_eq] using remainder_limitWithin_iff univ f A x (mem_univ x)

theorem fderiv_of_remainder_limit (U : Set E) (f : E → F) (A : E →L[ℝ] F) (x : E)
    (_hU : IsOpen U) (_hx : x ∈ U) :
    Tendsto (fun h => ‖D04.remainder f A x h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) →
      fderiv ℝ f x = A := by
  intro h
  exact ((remainder_limit_iff U f A x _hU _hx).mp h).fderiv

theorem hasDirectionalDerivative_iff (f : E → F) (x v : E) (d : F) :
    D04.HasDirectionalDerivative f x v d ↔
      Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x)) (𝓝[≠] 0) (𝓝 d) := Iff.rfl

end FourVolumeAnalysis.AN02
