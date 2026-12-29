import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Greedy

namespace JointExpansions.AN13

noncomputable section

universe u v
variable {𝕂 : Type u} [RCLike 𝕂] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕂 X]

/-- The uniform distance from F to V. At stage j this gives σ_j for V = V_j. -/
def subspaceError (F : Set X) (V : Submodule 𝕂 X) : ℝ :=
  Specs.JointExpansions.AN13.subspaceError F V

variable (𝕂) in
/-- The width uses only finite-dimensional competitors, even when X is infinite-dimensional. -/
def kolmogorovWidth (F : Set X) (n : ℕ) : ℝ :=
  Specs.JointExpansions.AN13.kolmogorovWidth 𝕂 F n

/-- After a zero error the space stays fixed, so its error remains zero and
the remaining entries of the choice sequence are unused. -/
def IsWeakGreedy [CompleteSpace X] (F : Set X) (γ : ℝ)
    (V : ℕ → Submodule 𝕂 X) (f : ℕ → X) : Prop :=
  Specs.JointExpansions.AN13.IsWeakGreedy F γ V f

variable (𝕂) in
theorem kolmogorovWidth_zero (F : Set X) :
    kolmogorovWidth 𝕂 F 0 = ⨆ f : F, ‖(f : X)‖ := by
  let A := {V : Submodule 𝕂 X // FiniteDimensional 𝕂 V ∧ Module.finrank 𝕂 V ≤ 0}
  have : Nonempty A := ⟨⟨⊥, inferInstance, by simp⟩⟩
  unfold kolmogorovWidth Specs.JointExpansions.AN13.kolmogorovWidth
  refine (iInf_congr (g := fun _ : A => ⨆ f : F, ‖(f : X)‖) ?_).trans ciInf_const
  intro V
  have : FiniteDimensional 𝕂 V.val := V.property.1
  have h : V.val = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero V.property.2)
  simp [Specs.JointExpansions.AN13.subspaceError, h, Submodule.bot_coe,
    Metric.infDist_singleton]

end
end JointExpansions.AN13
