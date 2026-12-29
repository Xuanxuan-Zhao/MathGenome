import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.CubicData

noncomputable section
namespace JointExpansions.AN15

/-- The cubic phase of the analytic fold. -/
abbrev cubicPhase (ζ t : ℂ) : ℂ := Specs.JointExpansions.AN15.cubicPhase ζ t

/-- Restriction of the cubic phase to real arguments. -/
abbrev realCubicPhase (ζ t : ℝ) : ℝ := Specs.JointExpansions.AN15.realCubicPhase ζ t

theorem ofReal_realCubicPhase (ζ t : ℝ) :
    (realCubicPhase ζ t : ℂ) = cubicPhase ζ t := by
  simp [realCubicPhase, cubicPhase, Specs.JointExpansions.AN15.realCubicPhase,
    Specs.JointExpansions.AN15.cubicPhase]

/-- The hypotheses on the phase and its chosen root. -/
abbrev foldInput (φ : ℂ × ℂ → ℂ) (c : ℂ) : Prop :=
  Specs.JointExpansions.AN15.foldInput φ c

/-- The local normal form, with forward coordinate t and inverse X. -/
abbrev normalizedFoldChart (φ : ℂ × ℂ → ℂ) (c : ℂ) (A ζ : ℂ → ℂ)
    (t X : ℂ × ℂ → ℂ) : Prop :=
  Specs.JointExpansions.AN15.normalizedFoldChart φ c A ζ t X

/-- On the part of the input disk mapping into the fixed output disk,
the inverse also recovers the original input. -/
theorem normalizedFoldChart.inverse_on_image
    {φ : ℂ × ℂ → ℂ} {c : ℂ} {A ζ : ℂ → ℂ} {t X : ℂ × ℂ → ℂ}
    (h : normalizedFoldChart φ c A ζ t X) :
    ∃ r ρ δ : ℝ, 0 < r ∧ 0 < ρ ∧ 0 < δ ∧
      ∀ s : ℂ, ‖s‖ < δ →
        (∀ u : ℂ, ‖u‖ < ρ → ‖X (u, s)‖ < r ∧ t (X (u, s), s) = u) ∧
        ∀ x : ℂ, ‖x‖ < r → ‖t (x, s)‖ < ρ → X (t (x, s), s) = x := by
  obtain ⟨_, _, _, _, _, r, ρ, δ, hr, hρ, hδ, _, _, _, _, hs⟩ := h
  refine ⟨r, ρ, δ, hr, hρ, hδ, ?_⟩
  intro s hsmall
  obtain ⟨_, hinj, hright⟩ := hs s hsmall
  refine ⟨hright, ?_⟩
  intro x hx ht
  obtain ⟨hmem, heq⟩ := hright (t (x, s)) ht
  exact hinj (by simpa [Metric.mem_ball] using hmem)
    (by simpa [Metric.mem_ball] using hx) heq

end JointExpansions.AN15
