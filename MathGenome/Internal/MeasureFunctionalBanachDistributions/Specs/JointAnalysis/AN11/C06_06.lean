import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BesselSquare
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_02

noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal
open P102.Specs.U3 (Euclidean WeakTempered)
open P102.U2.CZLpData (Exponent)
open Specs.FourierAN06.Scales
open Specs.JointAnalysis.AN11.Bessel (JValue)
namespace JointAnalysis.AN11.Potential

abbrev Func (d : ℕ) := Euclidean d →ₘ[volume] ℂ

variable {d : ℕ}

/-- Bilinear regular distribution pairing. -/
def Represents (g : Func d) (U : WeakTempered d) : Prop :=
  LocallyIntegrable g volume ∧ ∀ φ : SchwartzMap (Euclidean d) ℂ,
    (∫ x, φ x * g x) = U φ

def method (θ : ℝ) (q : ℝ≥0∞) (K : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  if q = ∞ then ⨆ t ∈ Ioi (0 : ℝ), ENNReal.ofReal t ^ (-θ) * K t
  else (∫⁻ t, (ENNReal.ofReal t ^ (-θ) * K t) ^ q.toReal
    ∂RealCouple.parameterMeasure) ^ (1 / q.toReal)

variable (a : InhomogeneousResolution d) (s : ℝ) (u v : Exponent)

abbrev F (T : WeakTempered d) := inhomogeneousTriebelLizorkinNorm a s u.val 2 T

def Split (T X Y : WeakTempered d) : Prop :=
  X + Y = T ∧ F a s u X < ∞ ∧ F a s v Y < ∞

def cost (T : WeakTempered d) (t : ℝ) : ℝ≥0∞ :=
  sInf {r | ∃ X Y, Split a s u v T X Y ∧
    r = F a s u X + ENNReal.ofReal t * F a s v Y}

def Statement : Prop :=
  ∀ {d : ℕ} (a : InhomogeneousResolution d) (s : ℝ) (u v : Exponent)
    {θ p : ℝ} {q : ℝ≥0∞}, u.val < v.val → 0 < θ → θ < 1 →
    1 / p = (1 - θ) * u.val.toReal⁻¹ + θ * v.val.toReal⁻¹ → 1 ≤ q →
    ∃ D : RealCouple ℂ (Func d) (Lp ℂ 1 (volume : Measure (Euclidean d)))
        (Lp ℂ ∞ (volume : Measure (Euclidean d))),
      Lebesgue.Comparison D (1 - 1/p) p q ∧
      ∃ A B : ℝ≥0, 0 < A ∧ 0 < B ∧ ∀ T : WeakTempered d,
        let N := method θ q (cost a s u v T)
        (( (∃ X Y, Split a s u v T X Y) ∧ N < ∞) ↔
          ∃ g : Func d, Represents g (JValue s T) ∧ Lebesgue.Q p q g < ∞) ∧
        ∀ g : Func d, Represents g (JValue s T) →
          D.size (1 - 1/p) q g ≤ A * N ∧ N ≤ B * D.size (1 - 1/p) q g

end JointAnalysis.AN11.Potential
