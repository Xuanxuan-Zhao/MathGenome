import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Darboux

namespace FourVolumes.AN01
open SingleVariableAnalysis

theorem continuousIntegrable (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b)) : RealIntegrable f a b :=
  Riemann.real_continuous_integrable f hab fun x hx =>
    Metric.continuousWithinAt_iff.mp (hc x hx)

theorem integralLinear (n : ℕ) (α : Fin n → ℝ) (f : Fin n → ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) (h : ∀ j, RealIntegrable (f j) a b) :
    ∃ H : RealIntegrable (fun x => ∑ j, α j * f j x) a b,
      realIntegral _ H = ∑ j, α j * realIntegral (f j) (h j) :=
  Riemann.real_finite_linearity n α f hab h

theorem integrableSubinterval (f : ℝ → ℝ) {a b u v : ℝ}
    (h : RealIntegrable f a b) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    RealIntegrable f u v :=
  Riemann.RealIntegrable.subinterval h hau huv hvb

theorem integralSplit (f : ℝ → ℝ) {a b c : ℝ} (h : RealIntegrable f a b)
    (hac : a ≤ c) (hcb : c ≤ b) :
    ∃ (hl : RealIntegrable f a c) (hr : RealIntegrable f c b),
      realIntegral f h = realIntegral f hl + realIntegral f hr := by
  obtain ⟨hs, he⟩ := Riemann.real_split f hac hcb (Riemann.RealIntegrable.bounded h)
  obtain ⟨hl, hr⟩ := hs.mp h
  exact ⟨hl, hr, he h hl hr⟩

theorem integralBound (f : ℝ → ℝ) {a b u v : ℝ} (h : RealIntegrable f a b)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    |realIntegral f (integrableSubinterval f h hau huv hvb)| ≤
      (v - u) * sSup ((fun x => |f x|) '' Set.Icc u v) := by
  obtain ⟨_, h₁, h₂⟩ := Riemann.real_norm_estimate f (integrableSubinterval f h hau huv hvb)
  simpa only [Real.norm_eq_abs] using h₁.trans h₂

theorem integralFiniteChanges (f g : ℝ → ℝ) {a b : ℝ} (hf : RealIntegrable f a b)
    (hs : {x | x ∈ Set.Icc a b ∧ f x ≠ g x}.Finite) :
    ∃ hg : RealIntegrable g a b, realIntegral g hg = realIntegral f hf := by
  have hb := Riemann.RealIntegrable.bounded hf
  have hsub : g '' Set.Icc a b ⊆ (f '' Set.Icc a b) ∪
      (g '' {x | x ∈ Set.Icc a b ∧ f x ≠ g x}) := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases he : f x = g x
    · exact Or.inl ⟨x, hx, he⟩
    · exact Or.inr ⟨x, ⟨hx, he⟩, rfl⟩
  have ht := hs.image g
  have hg : BoundedOnInterval g a b :=
    ⟨(hb.1.union ht.bddBelow).mono hsub, (hb.2.union ht.bddAbove).mono hsub⟩
  exact Riemann.real_finite_changes f g hb hg hs hf

end FourVolumes.AN01
