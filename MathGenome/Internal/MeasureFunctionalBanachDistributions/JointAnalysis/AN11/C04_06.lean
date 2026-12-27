import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BoxPoincare
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.LipschitzDomains

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4 SlabPoincareData SlabPoincareProof
open scoped ENNReal
namespace JointAnalysis.AN11

theorem slabPoincare : Expected.SlabPoincare := by
  intro d 𝕜 _ Ω p _ hp e a b he hΩ u
  by_cases h : (Ω : Set (Space d)).Nonempty
  · obtain ⟨x, hx⟩ := h
    have hd : 1 ≤ d := by
      cases d with
      | zero =>
        have hz : e = 0 := Subsingleton.elim _ _
        simp [hz] at he
      | succ => exact Nat.succ_pos _
    exact (slab_poincare hd Ω p hp e a b he (lt_trans (hΩ x hx).1 (hΩ x hx).2) hΩ u).1
  · have hempty := not_nonempty_iff_eq_empty.mp h
    simp [Lp.norm_def, hempty]

theorem meanPoincare : Expected.MeanPoincare := by
  intro n 𝕜 _ Ω hΩ hconn p _ hp
  obtain ⟨C, hC, h⟩ := P102.Sobolev.MeanZeroPoincare.inequality n
    (P102.Fractional.geometryCoordinates n) Ω
    ((boundedLipschitz_iff_finiteCover _).mpr hΩ) hconn 𝕜 p hp
  refine ⟨C, hC, fun u => ?_⟩
  rw [setAverage_eq, measureReal_def, Lp.norm_def, eLpNorm_congr_ae (sobolevGradient_ae u)]
  exact h u

theorem poincareInequalities : Expected.PoincareInequalities :=
  ⟨slabPoincare, meanPoincare, boxPoincare⟩

end JointAnalysis.AN11
