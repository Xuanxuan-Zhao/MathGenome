import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.ContourData

noncomputable section

namespace JointExpansions.AN15

/-- The oriented improper integral of f(w) dw over Watson's Γ_L exists
and has value z, with half-angle π/2 + β. -/
def HasWatsonIntegral (β L : ℝ) (f : ℂ → ℂ) (z : ℂ) : Prop :=
  Watson.HasIntegral β L f z

/-- Integral over Γ_L, with default zero outside the convergence domain. -/
def watsonIntegral (β L : ℝ) (f : ℂ → ℂ) : ℂ :=
  Watson.integral β L f

variable {β L : ℝ} {f : ℂ → ℂ} {z z' : ℂ}

theorem HasWatsonIntegral.unique (h : HasWatsonIntegral β L f z)
    (h' : HasWatsonIntegral β L f z') : z = z' := by
  obtain ⟨_, _, _, _, _, _, a, b, ha, hb, hz⟩ := h
  obtain ⟨_, _, _, _, _, _, a', b', ha', hb', hz'⟩ := h'
  rw [hz, hz', tendsto_nhds_unique ha ha', tendsto_nhds_unique hb hb']

theorem HasWatsonIntegral.integral_eq (h : HasWatsonIntegral β L f z) :
    watsonIntegral β L f = z := by
  have ex : ∃ w, Watson.HasIntegral β L f w := ⟨z, h⟩
  unfold watsonIntegral Watson.integral
  rw [dif_pos ex]
  exact HasWatsonIntegral.unique ex.choose_spec h

end JointExpansions.AN15
