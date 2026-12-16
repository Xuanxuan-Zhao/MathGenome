import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.Marks

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Topology RealInnerProductSpace

namespace ShiftLimits.MarkCovarianceSpec

def posSemidefStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (data : MarksSpec.MarkData N d), data.covariance.PosSemidef

def maxTendstoStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (data : MarksSpec.MarkData N d) (v : MarksSpec.MarkVector d),
    Tendsto (fun j => (↑((MarksSpec.primesUpTo (N j)).sup
      (fun p => ‖⟪v, data.marks j p⟫‖₊)) : ℝ)) atTop (𝓝 0)

def secondMomentTendstoStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (data : MarksSpec.MarkData N d) (v : MarksSpec.MarkVector d),
    Tendsto (fun j => ∑ p ∈ MarksSpec.primesUpTo (N j), ⟪v, data.marks j p⟫ ^ 2 / (p : ℝ))
      atTop (𝓝 (v ⬝ᵥ data.covariance *ᵥ v))

def squareDenominatorTendstoStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (data : MarksSpec.MarkData N d) (v : MarksSpec.MarkVector d),
    Tendsto (fun j => ∑ p ∈ MarksSpec.primesUpTo (N j), ⟪v, data.marks j p⟫ ^ 2 / (p : ℝ) ^ 2)
      atTop (𝓝 0)

noncomputable def charFunStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (data : MarksSpec.MarkData N d) (v : MarksSpec.MarkVector d),
    charFun (MarksSpec.markGaussian data.covariance : Measure (MarksSpec.MarkVector d)) v =
      Complex.exp (-(↑(v ⬝ᵥ data.covariance *ᵥ v) : ℂ) / 2)

noncomputable def mapStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (data : MarksSpec.MarkData N d) (v : MarksSpec.MarkVector d),
    (MarksSpec.markGaussian data.covariance : Measure (MarksSpec.MarkVector d)).map
        (fun x => ⟪v, x⟫) =
      gaussianReal 0 (v ⬝ᵥ data.covariance *ᵥ v).toNNReal

noncomputable def mapZeroStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (data : MarksSpec.MarkData N d) (v : MarksSpec.MarkVector d),
    v ⬝ᵥ data.covariance *ᵥ v = 0 →
    (MarksSpec.markGaussian data.covariance : Measure (MarksSpec.MarkVector d)).map
        (fun x => ⟪v, x⟫) =
      Measure.dirac 0

end ShiftLimits.MarkCovarianceSpec
