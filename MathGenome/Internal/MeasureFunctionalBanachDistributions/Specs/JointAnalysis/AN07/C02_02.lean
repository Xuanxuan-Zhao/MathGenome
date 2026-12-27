import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS

namespace JointAnalysis.AN07.C02_02Spec

/-- AN07-C02-02. The finite supremum in the lattice of seminorms is
the pointwise maximum, with bottom the zero seminorm. -/
def SeminormCriterion : Prop :=
  ∀ {𝕜 E I : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] {p : I → Seminorm 𝕜 E}, WithSeminorms p →
    ∀ q : Seminorm 𝕜 E, Continuous q ↔
      ∃ s : Finset I, ∃ C : ℝ, 0 < C ∧ ∀ x : E, q x ≤ C * (s.sup p) x

/-- Each output seminorm may use its own finite set and positive constant. -/
def LinearMapCriterion : Prop :=
  ∀ {𝕜 E F I J : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
    {p : I → Seminorm 𝕜 E} {q : J → Seminorm 𝕜 F},
    WithSeminorms p → WithSeminorms q → ∀ T : E →ₗ[𝕜] F,
      Continuous T ↔ ∀ j : J, ∃ s : Finset I, ∃ C : ℝ, 0 < C ∧
        ∀ x : E, q j (T x) ≤ C * (s.sup p) x

end JointAnalysis.AN07.C02_02Spec
