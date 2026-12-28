import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Frozen

open MeasureTheory Filter VariationalNotes.Existence.Specs
open scoped Topology
namespace FourVolumeAnalysis.AN17.C01_02Specs

def convexWeakLSC : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (J : X → EReal),
    Convex ℝ {z : X × ℝ | J z.1 ≤ (z.2 : EReal)} →
    LowerSemicontinuous J → @LowerSemicontinuous X EReal (weakTopology X) _ J

def fieldEnergy_comparison : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m d : ℕ} {p : ℝ} (_hp : 1 < p)
    {F : Integrand Ω m d} {g a : Ω → ℝ},
    IsCaratheodory μ F → Integrable g μ →
    (∀ᵐ x ∂μ, ∀ s A, -g x ≤ F x s A) →
    MemLp a (ENNReal.ofReal (p / (p - 1))) μ →
    (∀ᵐ x ∂μ, ∀ s t A, |F x s A - F x t A| ≤ a x * ‖s - t‖) →
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr _hp.le⟩
    ∀ (v u : StateLp μ p m) (B : GradientLp μ p m d),
    let e := (eLpNorm a (ENNReal.ofReal (p / (p - 1))) μ).toReal * ‖v - u‖
    fieldEnergy μ F v B ≤ fieldEnergy μ F u B + (e : EReal) ∧
    fieldEnergy μ F u B ≤ fieldEnergy μ F v B + (e : EReal)

def fieldEnergy_liminf : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m d : ℕ} {p : ℝ} (_hp : 1 < p)
    {F : Integrand Ω m d} {g a : Ω → ℝ},
    IsCaratheodory μ F → Integrable g μ →
    (∀ᵐ x ∂μ, ∀ s A, -g x ≤ F x s A) →
    (∀ᵐ x ∂μ, ∀ s, ConvexOn ℝ Set.univ (F x s)) →
    MemLp a (ENNReal.ofReal (p / (p - 1))) μ →
    (∀ᵐ x ∂μ, ∀ s t A, |F x s A - F x t A| ≤ a x * ‖s - t‖) →
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr _hp.le⟩
    ∀ (v : ℕ → StateLp μ p m) (u : StateLp μ p m)
      (B : ℕ → GradientLp μ p m d) (A : GradientLp μ p m d),
    Tendsto v atTop (𝓝 u) →
    Tendsto B atTop (@nhds _ (weakTopology (GradientLp μ p m d)) A) →
    fieldEnergy μ F u A ≤ liminf (fun n => fieldEnergy μ F (v n) (B n)) atTop

end FourVolumeAnalysis.AN17.C01_02Specs
