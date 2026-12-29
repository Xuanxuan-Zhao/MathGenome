import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D02_02
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropy

open MeasureTheory Set
noncomputable section
namespace A056.OT.Spec

def satisfiesMcCann (d : ℕ) (U : ℝ → ℝ) : Prop :=
  ContinuousOn U (Ici 0) ∧ ConvexOn ℝ (Ici 0) U ∧ U 0 = 0 ∧
  (let Ψ := fun s : ℝ => s ^ d * U ((s ^ d)⁻¹)
   ConvexOn ℝ (Ioi 0) Ψ ∧ AntitoneOn Ψ (Ioi 0)) ∧
  ∃ C q : ℝ, (d : ℝ) / (d + 2) < q ∧ q < 1 ∧
    ∀ r : ℝ, 0 ≤ r → max (-U r) 0 ≤ C * (r + r ^ q)

def boltzmannCriterion : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → satisfiesMcCann d (fun r => r * Real.log r)

def entropyDisplacement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    ∀ (μ ν : Pp (E d) 2 (by norm_num)) (γ : unitInterval → Pp (E d) 2 (by norm_num)),
    entropy μ.law ≠ ⊤ → entropy ν.law ≠ ⊤ →
    IsWpGeodesicFrom μ ν γ → KConvexAlong 0 (fun ξ => entropy ξ.law) μ ν γ

def powerCriterion : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {m : ℝ}, m ≠ 1 →
    1 - 1 / (d : ℝ) ≤ m → (d : ℝ) / (d + 2) < m →
    satisfiesMcCann d (fun r => r ^ m / (m - 1))

end A056.OT.Spec
