import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.MoserProfiles

open Set TopologicalSpace MeasureTheory Filter P102.U4 P102.Sobolev.TrudingerMoser
open scoped ENNReal Topology
namespace NotesR057.P102.U121

/-- R057-P1-02-121. Complex profiles at arbitrary logarithmic time. -/
def ComplexProfileStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    letI : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
    ∀ (Ω : Opens (Space d)) (c : Space d) (R : ℝ),
      0 < R → Metric.closedBall c R ⊆ (Ω : Set (Space d)) →
      ∀ L : ℝ, 0 < L →
        let f := fun x => (moserFunction c R L x : ℂ)
        let μ := volume.restrict (Ω : Set (Space d))
        ∃ u : SobolevZero ℂ Ω 1 d,
          (sobolevUnderlying u.val : Space d → ℂ) =ᵐ[μ] f ∧
          Continuous f ∧
          (∀ x, ‖x - c‖ ≤ R * Real.exp (-L / d) → f x = (moserHeight d L : ℂ)) ∧
          (∀ x, R ≤ ‖x - c‖ → f x = 0) ∧
          (∀ x, R * Real.exp (-L / d) ≤ ‖x - c‖ → ‖x - c‖ ≤ R →
            f x = ((moserHeight d L * d * Real.log (R / ‖x - c‖) / L : ℝ) : ℂ)) ∧
          volume (Metric.ball c (R * Real.exp (-L / d))) =
            ENNReal.ofReal (Real.exp (-L)) * volume (Metric.ball c R) ∧
          eLpNorm (weakGradient u.val) d μ = 1 ∧
          eLpNorm (sobolevUnderlying u.val) ⊤ μ = ENNReal.ofReal (moserHeight d L) ∧
          ∀ α : ℝ, volume (Metric.ball c R) *
            ENNReal.ofReal (Real.exp ((α / sharpCoefficient d - 1) * L)) ≤
              exponentialIntegral Ω α (sobolevUnderlying u.val)

/-- R057-P1-02-121. The same complex sequence for all r and α. -/
def ConcentrationStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    letI : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
    ∀ (Ω : Opens (Space d)),
      (Ω : Set (Space d)).Nonempty → Bornology.IsBounded (Ω : Set (Space d)) →
      ∃ (c : Space d) (R : ℝ) (u : ℕ → SobolevZero ℂ Ω 1 (d : ℝ≥0∞)),
        0 < R ∧ Metric.closedBall c R ⊆ (Ω : Set (Space d)) ∧
        (∀ n : ℕ, Continuous ((fun x => (moserFunction c R ((n : ℝ) + 1) x : ℂ))) ∧
          (sobolevUnderlying (u n).val : Space d → ℂ) =ᵐ[volume.restrict (Ω : Set (Space d))]
            (fun x => (moserFunction c R ((n : ℝ) + 1) x : ℂ)) ∧
          eLpNorm (weakGradient (u n).val) (d : ℝ≥0∞)
            (volume.restrict (Ω : Set (Space d))) = 1) ∧
        (∀ r : ℝ≥0∞, 0 < r → r < ⊤ → ∃ B : ℝ≥0∞, B < ⊤ ∧
          ∀ n, MemLp (sobolevUnderlying (u n).val) r (volume.restrict (Ω : Set (Space d))) ∧
            eLpNorm (sobolevUnderlying (u n).val) r (volume.restrict (Ω : Set (Space d))) ≤ B) ∧
        Tendsto (fun n => eLpNorm (sobolevUnderlying (u n).val) ⊤
          (volume.restrict (Ω : Set (Space d)))) atTop (𝓝 ⊤) ∧
        (∀ α : ℝ, sharpCoefficient d < α →
          Tendsto (fun n => exponentialIntegral Ω α (sobolevUnderlying (u n).val))
            atTop (𝓝 ⊤))

end NotesR057.P102.U121
