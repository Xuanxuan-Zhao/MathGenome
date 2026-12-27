import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.UniversalClosed
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D04_03
open MeasureTheory

namespace JointAnalysis.AN03.D04_04

open D04_01

theorem exists_analytic_not_borel :
    ∃ D : Set (ℕ → ℕ), analyticSet D ∧
      ¬ analyticSet Dᶜ ∧ ¬ MeasurableSet[borel (ℕ → ℕ)] D := by
  obtain ⟨U, hU, hcode⟩ := UniversalClosed.exists_universal_closed
  -- Identify the code with the input, keeping the witness coordinate free.
  let G := (fun p : (ℕ → ℕ) × (ℕ → ℕ) => (p.1, p)) ⁻¹' U
  have hG : IsClosed G := hU.preimage (continuous_fst.prodMk continuous_id)
  let D := Prod.fst '' G
  have hnot : ¬ analyticSet Dᶜ := by
    rintro ⟨F, hF, heq⟩
    obtain ⟨b, hb⟩ := hcode F hF
    have h : b ∈ D ↔ b ∈ Dᶜ := by
      rw [heq]
      constructor
      · rintro ⟨⟨x, y⟩, hxy, rfl⟩
        exact ⟨(x, y), (hb (x, y)).mp hxy, rfl⟩
      · rintro ⟨⟨x, y⟩, hxy, rfl⟩
        exact ⟨(x, y), (hb (x, y)).mpr hxy, rfl⟩
    exact iff_not_self h
  refine ⟨D, ⟨G, hG, rfl⟩, hnot, fun hD => hnot ?_⟩
  let : MeasurableSpace (ℕ → ℕ) := borel (ℕ → ℕ)
  let : BorelSpace (ℕ → ℕ) := ⟨rfl⟩
  exact D04_03.analytic_of_borel hD.compl

end JointAnalysis.AN03.D04_04
