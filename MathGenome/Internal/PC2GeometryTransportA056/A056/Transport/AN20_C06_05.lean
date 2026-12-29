import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_05

open MeasureTheory Set
open scoped ENNReal NNReal

namespace A056.Transport

universe u

namespace Flow

noncomputable def IsEnergy : Expected.energyType.{u} := @A056.Transport.IsEnergy.{u}
noncomputable def descendingSlope : Expected.slopeType.{u} := @A056.Transport.descendingSlope.{u}
noncomputable def intervalSpeed : Expected.intervalSpeedType.{u} := @A056.Transport.intervalSpeed.{u}
noncomputable def StrongUpperGradient : Expected.gradientType.{u} := @A056.Transport.StrongUpperGradient.{u}
noncomputable def dissipation : Expected.dissipationType.{u} := @A056.Transport.dissipation.{u}
noncomputable def MaximalSlope : Expected.maximalSlopeType.{u} := @A056.Transport.MaximalSlope.{u}
noncomputable def EVI : Expected.eviType.{u} := @A056.Transport.EVI.{u}

end Flow

private theorem youngExtended (a b : ℝ≥0∞) :
    a * b ≤ (b ^ 2 + a ^ 2) / 2 := by
  apply (ENNReal.le_div_iff_mul_le (by simp) (by simp)).2
  rw [mul_comm _ 2, ← mul_assoc, add_comm]
  by_cases ha : a = ∞
  · simp [ha]
  by_cases hb : b = ∞
  · simp [hb]
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  exact_mod_cast two_mul_le_add_sq a b

theorem dissipation_eq {Z : Type u} [MetricSpace Z] {F : Z → EReal} {g : Z → ℝ≥0∞}
    {f : ℝ → Z} {D : Set ℝ} (h : MaximalSlope F g f D)
    (s t : ℝ) (hst : s < t) (hD : Icc s t ⊆ D) :
    (F (f t)).toReal + (dissipation g f s t).toReal = (F (f s)).toReal := by
  obtain ⟨hg, hac, hf, hi⟩ := h
  obtain ⟨hfin, hle⟩ := hi s t hst hD
  have hup := hg.2.2 f s t hst (hac s t hst.le hD) (fun r hr => hf r (hD hr))
  have hbound : ENNReal.ofReal |(F (f s)).toReal - (F (f t)).toReal| ≤
      dissipation g f s t := hup.trans (lintegral_mono fun r => youngExtended _ _)
  exact le_antisymm hle (sub_le_iff_le_add'.mp
    ((le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal hfin).mp hbound)))

end A056.Transport
