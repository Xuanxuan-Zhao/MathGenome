import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.Darboux

namespace FourVolumes.AN01
open SingleVariableAnalysis

theorem darbouxCriterion (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf : BoundedOnInterval f a b) :
    RealIntegrable f a b ↔ ∀ ε : ℝ, 0 < ε → ∃ P : Partition a b,
      upperSum f P hf - lowerSum f P hf < ε :=
  Riemann.darboux_criterion f hab hf

theorem fineTaggedValue (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf : BoundedOnInterval f a b) (I : ℝ) (hI : FineTaggedLimit f a b I) :
    ∃ h : RealIntegrable f a b, I = realIntegral f h := by
  obtain ⟨h, heq⟩ := (Riemann.real_tagged_equivalence f hab.le hf I).mpr hI
  exact ⟨h, heq.symm⟩

theorem taggedCriterion (f : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hf : BoundedOnInterval f a b) :
    RealIntegrable f a b ↔ ∃ I : ℝ, FineTaggedLimit f a b I := by
  constructor
  · intro h
    exact ⟨realIntegral f h, (Riemann.real_tagged_equivalence f hab.le hf _).mp ⟨h, rfl⟩⟩
  · rintro ⟨I, hI⟩
    exact (fineTaggedValue f hab hf I hI).choose

end FourVolumes.AN01
