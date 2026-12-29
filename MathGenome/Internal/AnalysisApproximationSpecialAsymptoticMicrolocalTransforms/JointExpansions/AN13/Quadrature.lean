import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Quadrature

noncomputable section
open MeasureTheory
namespace JointExpansions.AN13.Quadrature

abbrev integral := @Spec.integral
abbrev mass := @Spec.mass
abbrev evaluate := @Spec.evaluate
abbrev onInterval := @Spec.onInterval
abbrev exactOn := @Spec.exactOn
abbrev polynomials := Spec.polynomials
abbrev representative := @Spec.representative
abbrev exactOnInterval := @Spec.exactOnInterval

theorem representative_of_mem {a b x : ℝ} (h : a < b) (f : C(Set.Icc a b, ℝ))
    (hx : x ∈ Set.Icc a b) : representative h f x = f ⟨x, hx⟩ :=
  Set.IccExtend_of_mem h.le (⇑f) hx

theorem exactOnInterval_iff {n : ℕ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (q : Rule n) {a b : ℝ} (h : a < b) (V : Set C(Set.Icc a b, ℝ)) :
    exactOnInterval μ q h V ↔ exactOn μ q (representative h '' V) := by
  constructor
  · rintro hex _ ⟨f, hf, rfl⟩
    exact hex f hf
  · intro hex f hf
    exact hex _ ⟨f, hf, rfl⟩

end JointExpansions.AN13.Quadrature
