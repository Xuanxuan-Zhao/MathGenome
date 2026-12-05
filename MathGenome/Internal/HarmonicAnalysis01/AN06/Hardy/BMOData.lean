import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.BMOData

/-! Complex BMO on Euclidean space with Lebesgue measure, modulo a.e. constants. -/

open MeasureTheory
open scoped ENNReal

namespace AN06.Hardy

noncomputable section

open AN06.Fourier (Euclidean)

variable {d : ℕ}

/-- The Lebesgue average on the ball of centre `x` and radius `r`. -/
abbrev ballMean (f : Euclidean d → ℂ) (x : Euclidean d) (r : ℝ) : ℂ :=
  Specs.AN06.Hardy.ballMean f x r

/-- The extended normalized mean oscillation on a ball. -/
abbrev meanOscillation (f : Euclidean d → ℂ) (x : Euclidean d) (r : ℝ) : ℝ≥0∞ :=
  Specs.AN06.Hardy.meanOscillation f x r

/-- The supremum of the oscillations over all positive-radius balls. -/
abbrev bmoENorm (f : Euclidean d → ℂ) : ℝ≥0∞ := Specs.AN06.Hardy.bmoENorm f

/-- Locally integrable functions with finite extended BMO seminorm. -/
abbrev BMOFunction (d : ℕ) := Specs.AN06.Hardy.BMOFunction d

abbrev ModConstants (f g : BMOFunction d) : Prop := Specs.AN06.Hardy.ModConstants f g

/-- BMO representatives modulo a.e. equality up to an additive complex constant. -/
abbrev BMO (d : ℕ) := Specs.AN06.Hardy.BMO d

abbrev classOf (f : BMOFunction d) : BMO d := Specs.AN06.Hardy.classOf f

/-- The real-valued norm on the quotient of the finite-seminorm representatives. -/
abbrev bmoNorm (q : BMO d) : ℝ := Specs.AN06.Hardy.bmoNorm q

theorem meanOscillation_formula (f : Euclidean d → ℂ) (hf : LocallyIntegrable f volume)
    (x : Euclidean d) (r : ℝ) (hr : 0 < r) :
    meanOscillation f x r =
      ENNReal.ofReal ((volume.real (Metric.ball x r))⁻¹ *
        ∫ y in Metric.ball x r, ‖f y - ballMean f x r‖) :=
  ExpandedFA.Hardy.meanOscillation_formula f hf x r hr

theorem classOf_eq_iff (f g : BMOFunction d) :
    classOf f = classOf g ↔ ∃ c : ℂ, ∀ᵐ x ∂volume, f.val x - g.val x = c := by
  rw [ExpandedFA.Hardy.bmo_class_eq_iff f g]
  change (∃ c : ℂ, ∀ᵐ x ∂volume, f.val x = g.val x + c) ↔ _
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.mono fun _ hx => sub_eq_iff_eq_add.mpr (hx.trans (add_comm _ _))⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, hc.mono fun _ hx => (sub_eq_iff_eq_add.mp hx).trans (add_comm _ _)⟩

theorem bmoNorm_classOf (f : BMOFunction d) :
    bmoNorm (classOf f) = (bmoENorm f.val).toReal :=
  ExpandedFA.Hardy.norm_bmo_class f

theorem bmoNorm_eq_sup (f : BMOFunction d) :
    bmoNorm (classOf f) =
      ⨆ p : Euclidean d × {r : ℝ // 0 < r},
        (volume.real (Metric.ball p.1 p.2.val))⁻¹ *
          ∫ y in Metric.ball p.1 p.2.val, ‖f.val y - ballMean f.val p.1 p.2.val‖ := by
  have hsup : bmoENorm f.val =
      ⨆ p : Euclidean d × {r : ℝ // 0 < r}, meanOscillation f.val p.1 p.2.val := by
    change (⨆ x, ⨆ r : ℝ, ⨆ (_ : 0 < r), meanOscillation f.val x r) = _
    rw [iSup_prod]
    simp_rw [iSup_subtype]
  rw [bmoNorm_classOf, hsup, ENNReal.toReal_iSup]
  · congr 1
    funext p
    rw [meanOscillation_formula f.val f.property.1 _ _ p.2.property, ENNReal.toReal_ofReal]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun _ => norm_nonneg _)
  · intro p
    exact ((ExpandedFA.Hardy.meanOscillation_le_bmoENorm f.val p.1 p.2.property).trans_lt
      f.property.2).ne

end

end AN06.Hardy
