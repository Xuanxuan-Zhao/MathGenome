import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.TwoBands
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BandMass
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BandEnergy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.TransferData

open LocalUniformity
open OrdinaryV89
open OrdinaryV89.TransferDataSpec hiding TerminalParameters

namespace ShiftLimits.Analytic.TwoBands

theorem twoBands : TwoBandsSpec.twoBandsStatement := by
  intro t ht E hE
  obtain ⟨Ke, Xe, hKe, hXe, energyBound⟩ := BandEnergy.band_energy t ht E hE
  obtain ⟨Xh, _, harmonicBounds⟩ := BandMass.bandMassLower t ht
  obtain ⟨Km, Xm, _, _, integralBounds⟩ := BandMass.bandMass t ht E hE
  let K := max Ke Km
  let X₀ := max (max Xe Xh) (max Xm (Real.exp 1))
  have heK : Ke ≤ K := le_max_left _ _
  have hmK : Km ≤ K := le_max_right _ _
  have heCut : Xe ≤ X₀ := (le_max_left Xe Xh).trans (le_max_left _ _)
  have hhCut : Xh ≤ X₀ := (le_max_right Xe Xh).trans (le_max_left _ _)
  have hmCut : Xm ≤ X₀ := (le_max_left Xm (Real.exp 1)).trans (le_max_right _ _)
  have hlogCut : Real.exp 1 ≤ X₀ := (le_max_right Xm (Real.exp 1)).trans (le_max_right _ _)
  refine ⟨K, X₀, hKe.trans_le heK, hXe.trans heCut, ?_⟩
  intro X hX
  have hexp := hlogCut.trans hX
  have hL : 1 ≤ L X := (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hexp)).2 hexp
  have hLp : 0 < L X := zero_lt_one.trans_le hL
  have hP : 0 < primeMin t X := Real.rpow_pos_of_pos hLp _
  obtain ⟨hm₁, hm₂, hp₁, hp₂⟩ := harmonicBounds X (hhCut.trans hX)
  refine ⟨TransferData.disjoint_bands t X ht hL, hm₁, hm₂, hp₁, hp₂, ?_⟩
  intro Y hYlo hYhi Q _ hQ a ha
  obtain ⟨hjoint, hnormalized⟩ := integralBounds X Y (hmCut.trans hX) hYlo hYhi Q hQ a ha
  refine ⟨hjoint.trans hmK, hnormalized.trans hmK, ?_⟩
  obtain ⟨_, _, sampleBounds⟩ := energyBound X Y (heCut.trans hX) hYlo hYhi Q hQ
  intro J χ v hv hsep
  obtain ⟨hlower, hupper⟩ := sampleBounds a ha J χ v hv hsep
  have hJ := hlower.trans (hupper 0).2
  rw [neg_mul, Real.rpow_neg hP.le, ← div_eq_mul_inv] at hJ
  refine ⟨((div_le_iff₀ (Real.rpow_pos_of_pos hP _)).1 hJ).trans ?_, hlower, ?_⟩
  · exact mul_le_mul_of_nonneg_right heK (Real.rpow_nonneg hP.le _)
  · intro i
    exact ⟨(hupper i).1.trans (mul_le_mul_of_nonneg_right heK (by positivity)),
      (hupper i).2.trans heK⟩

end ShiftLimits.Analytic.TwoBands
