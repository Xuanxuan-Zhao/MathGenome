import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RareDivisors
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailLimits
import Mathlib.Data.Nat.GCD.Basic

open Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

namespace ArithmeticShiftLaws.TruncationPrescriptionSpec

noncomputable section

/-- The mixed kernel criterion, or the rare-support criterion with unrestricted inputs. -/
def KernelConditions (N : ℕ → ℕ) (J : ℕ → ℂ) (f : ℕ → ℕ → ℂ) : Prop :=
  (∃ (α : ℝ) (J₀ J₁ : ℕ → ℂ),
    0 < α ∧ α ≤ 1 ∧ J = J₀ + J₁ ∧ RareDivisorsSpec.HasPrefixMomentBound α N f ∧
    Summable (fun d : ℕ => ‖J₀ d‖ ^ α / (d : ℝ)) ∧
    Tendsto (TailCriteriaSpec.rareDivisorDelta (Function.support J₁)) atTop (𝓝 0)) ∨
  Tendsto (TailCriteriaSpec.rareDivisorDelta (Function.support J)) atTop (𝓝 0)

def affineReading (a : ℕ+) (b : ℤ) (c d : ℕ+) (default : ℂ) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  ScaleReadingsSpec.signedScaleReading default c d f (((a : ℕ) : ℤ) * n + b)

/-- The gate for a further division by `r` retains the original gate `d ∣ n`. -/
def liftLabel (c d r : ℕ+) : ℕ+ × ℕ+ :=
  let g := Nat.gcd (c : ℕ) (r : ℕ)
  (⟨(c : ℕ) / g, Nat.div_pos (Nat.gcd_le_left _ c.pos) (Nat.gcd_pos_of_pos_left _ c.pos)⟩,
   ⟨(d : ℕ) * ((r : ℕ) / g),
    Nat.mul_pos d.pos
      (Nat.div_pos (Nat.gcd_le_right _ r.pos) (Nat.gcd_pos_of_pos_left _ c.pos))⟩)

/-- Truncate using only the lifts from the given site's family. -/
def liftTruncation (J : ℕ → ℂ) (c d : ℕ+) (D : ℕ) (v : (ℕ+ × ℕ+) → ℂ) : ℂ :=
  TailLimitsSpec.liftSum J D (fun r => v (liftLabel c d r))

abbrev kernelConditionsType := type_of% @KernelConditions
abbrev affineReadingType := type_of% @affineReading
abbrev liftLabelType := type_of% @liftLabel
abbrev liftTruncationType := type_of% @liftTruncation

def affineTruncationBoundsStatement : Prop :=
  ∀ (N : ℕ → ℕ) (f : ℕ → ℕ → ℂ) (J : ℕ → ℂ) (a : ℕ+) (b : ℤ) (c d : ℕ+)
    (default : ℂ) (hN : CoreSpec.IsCutoffSequence N),
    KernelConditions N J f →
    let ρ : ℕ → ProbabilityMeasure ℕ := fun j => CoreSpec.uniformPrefix (N j) (hN.1 j)
    let Y := fun j => affineReading a b c d default (CoreSpec.dirichletConvolution J (f j))
    let T := fun D j => affineReading a b c d default
      (TailCriteriaSpec.truncatedConvolution J (f j) D)
    TailLimitsSpec.VanishingErrors ρ Y T ∧ TailLimitsSpec.VanishingSubtails ρ T

/-- The finite tests concern the individual lifts and the same marks. The actual
convolutions converge jointly with them, with measurable limits at their own sites. -/
def extendAffineConvolutionLimitsStatement : Prop :=
  ∀ {M S I : Type*} [TopologicalSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    [SecondCountableTopology M] [PseudoMetrizableSpace M] [Countable S] [Countable I]
    (N : ℕ → ℕ) (hN : CoreSpec.IsCutoffSequence N) (f : ℕ → ℕ → ℂ)
    (mark : ℕ → ℕ → M) (a : S → ℕ+) (b : S → ℤ) (defaults : S → (ℕ+ × ℕ+) → ℂ)
    (site : I → S) (c d : I → ℕ+) (outputDefault : I → ℂ) (J : I → ℕ → ℂ)
    (μ : ProbabilityMeasure (M × (S → (ℕ+ × ℕ+) → ℂ))),
    (∀ i, KernelConditions N (J i) f) →
    let ρ : ℕ → ProbabilityMeasure ℕ := fun j => CoreSpec.uniformPrefix (N j) (hN.1 j)
    let B : ℕ → ℕ → M × (S → (ℕ+ × ℕ+) → ℂ) := fun j n =>
      (mark j n, fun s p => affineReading (a s) (b s) p.1 p.2 (defaults s p) (f j) n)
    let Y := fun i j => affineReading (a (site i)) (b (site i)) (c i) (d i)
      (outputDefault i) (CoreSpec.dirichletConvolution (J i) (f j))
    (∀ K : Finset (S × (ℕ+ × ℕ+)),
      let p : (M × (S → (ℕ+ × ℕ+) → ℂ)) → M × (K → ℂ) :=
        fun x => (x.1, fun k => x.2 k.val.1 k.val.2)
      Tendsto (fun j => (ρ j).map (p ∘ B j)) atTop (𝓝 (μ.map p))) →
    ∃ L : I → ((ℕ+ × ℕ+) → ℂ) → ℂ, (∀ i, Measurable (L i)) ∧
      (∀ i, TendstoInMeasure (μ : Measure (M × (S → (ℕ+ × ℕ+) → ℂ)))
        (fun D x => liftTruncation (J i) (c i) (d i) D (x.2 (site i))) atTop
        (fun x => L i (x.2 (site i)))) ∧
      Tendsto (fun j => (ρ j).map (fun n => (B j n, fun i => Y i j n))) atTop
        (𝓝 (μ.map (fun x => (x, fun i => L i (x.2 (site i))))))

end
end ArithmeticShiftLaws.TruncationPrescriptionSpec
