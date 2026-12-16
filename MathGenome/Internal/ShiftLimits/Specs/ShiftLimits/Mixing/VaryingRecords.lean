import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineModel
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineWeak

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ComplexConjugate ENNReal Topology

namespace ShiftLimits.VaryingRecordsSpec

open OrdinaryV89.AffineRecords
open OrdinaryV89.AffineMarginalsSpec (project marginalLaw)
open OrdinaryV89.AffineWeakSpec (cutoff)

noncomputable section

variable {k : ℕ}

/-- Interpret a single row of circle-valued functions as affine-record factors. -/
def factorsOfPhasesType := ∀ {k : ℕ}, 2 ≤ k → (Fin k → Phase) → Factors k

def factorsOfPhases (hk : 2 ≤ k) (v : Fin k → Phase) : Factors k where
  two_le := hk
  seq j := (v j).toArithmeticSequence
  completelyMultiplicative j := by
    constructor
    · simp [Phase.toArithmeticSequence]
    · intro m n hm hn
      simp [Phase.toArithmeticSequence, Phase.map_mul (v j) hm hn, Circle.coe_mul]
  unit j n _ := Circle.norm_coe (v j n)

/-- Sample row `l` on its own prefix, with independent uniform circle phases. -/
def rowLawType := ∀ {k : ℕ},
  (ℕ → Factors k) → (ℕ → ℕ) → ℕ → ℝ → Measure (Record k)

def rowLaw (v : ℕ → Factors k) (N : ℕ → ℕ) (l : ℕ) (t : ℝ) :
    Measure (Record k) :=
  finiteLaw (v l) (N l : ℝ) t

def convergesAtType := ∀ {k : ℕ},
  (ℕ → Factors k) → (ℕ → ℕ) → ℝ → Measure (Record k) → Prop

/-- All bounded continuous real tests at the given cutoff. The same row index
chooses both the factors and the sampling endpoint. -/
def ConvergesAt (v : ℕ → Factors k) (N : ℕ → ℕ) (t : ℝ)
    (μ : Measure (Record k)) : Prop :=
  ∀ f : Record k →ᵇ ℝ,
    Tendsto (fun l => ∫ y, f y ∂rowLaw v N l t) atTop (𝓝 (∫ y, f y ∂μ))

def prefixLimitsType := ∀ {k : ℕ},
  (ℕ → Factors k) → (ℕ → ℕ) → (ℝ → ProbabilityMeasure (Record k)) → Prop

/-- Conditions on a single sequence of rows and its simultaneous prefix limits.
To use a subsequence, compose both `v` and `N` with the same index map. -/
structure PrefixLimits (v : ℕ → Factors k) (N : ℕ → ℕ)
    (M : ℝ → ProbabilityMeasure (Record k)) : Prop where
  converges : ∀ t : ℝ, 0 < t → ConvergesAt v N t (M t : Measure (Record k))
  marginal : ∀ t : ℝ, 0 < t →
    (M t : Measure (Record k)).map project = marginalLaw k t
  positive_time : ∀ t : ℝ, 0 < t →
    ∀ᵐ y ∂(M t : Measure (Record k)), y ∈ positiveTime
  null_frontier : ∀ t : ℝ, 0 < t → ∀ s : ℝ,
    (M t : Measure (Record k)) (frontier (cutoff s)) = 0
  restrict_eq : ∀ s t : ℝ, 0 < s → s ≤ t →
    (M t : Measure (Record k)).restrict (cutoff s) =
      ENNReal.ofReal (s / t) • (M s : Measure (Record k))
  restricted_convergence : ∀ s t : ℝ, 0 < s → s ≤ t → ∀ f : Record k →ᵇ ℝ,
    Tendsto (fun l => ∫ y in cutoff s, f y ∂rowLaw v N l t) atTop
      (𝓝 (∫ y in cutoff s, f y ∂(M t : Measure (Record k))))

def prefixLimitsValue : prefixLimitsType := @PrefixLimits

def oneFactorsType := ∀ (k : ℕ), 2 ≤ k → Factors k

/-- Factors for the limiting action, in which each slope phase is one. -/
def oneFactors (k : ℕ) (hk : 2 ≤ k) : Factors k :=
  factorsOfPhases hk (fun _ => 1)

def modelType := ∀ (k : ℕ), 2 ≤ k → Type

abbrev Model (k : ℕ) (hk : 2 ≤ k) :=
  OrdinaryV89.AffineModelSpec.Model (oneFactors k hk)

def realizesType := ∀ {k : ℕ} {hk : 2 ≤ k},
  Model k hk → (ℕ → Factors k) → (ℕ → ℕ) → Prop

/-- Varying-row realization on the positive-time affine model. -/
def Realizes {hk : 2 ≤ k} (A : Model k hk) (v : ℕ → Factors k)
    (N : ℕ → ℕ) : Prop :=
  (∀ l, 0 < N l) ∧ Tendsto N atTop atTop ∧
    ∀ t : OrdinaryV89.CodingModelSpec.Cutoff,
      ConvergesAt v N t.val (OrdinaryV89.AffineModelSpec.compactLaw A t)

def sampleReadingStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (v : Fin k → Phase) (N : ℝ) (n : ℕ)
    (ζ : Phases k) (j : Fin k) (a : ℕ+) (b : ℤ),
    ((sample (factorsOfPhases hk v) N n ζ).2.2.2 j a b : ℂ) =
      (ζ j : ℂ) * conj (v j a : ℂ) * (v j).zeroExtend ((a : ℕ) * (n : ℤ) + b)

def oneFactorsPhaseStatement : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (j : Fin k) (c : ℕ+),
    phase (oneFactors k hk) j c = 1

end

end ShiftLimits.VaryingRecordsSpec
