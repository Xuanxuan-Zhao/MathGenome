import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ResidueBasics
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace ComplexShiftLimits.PoissonPrimesSpec

open ResidueSpec

noncomputable section

/-- No two distinct shifts in the window can receive the same hit from (p). -/
def Separated (H : Finset ℤ) (p : Nat.Primes) : Prop :=
  ∀ h ∈ H, ∀ k ∈ H, h ≠ k → (h - k).natAbs < p.val

def firstHitCount (B : Finset Nat.Primes) (h : ℤ) (z : ProfiniteInt) : ℕ :=
  ∑ p ∈ B, letI : NeZero p.val := ⟨p.property.ne_zero⟩
    if residue p.val (translate h z) = 0 then 1 else 0

def countMoment {ι : Type} [Fintype ι] (H : Finset ℤ)
    (B : ι → Finset Nat.Primes) (w : ι → H → ℂ) : ℂ :=
  ∫ z, ∏ i, ∏ h : H, w i h ^ firstHitCount (B i) h.val z ∂residueHaar

def primeBlockStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (H : Finset ℤ) (B₀ : ℕ) (b : ι → ℝ≥0),
    ∃ B : ℕ → ι → Finset Nat.Primes,
      (∀ n, Pairwise (fun i j => Disjoint (B n i) (B n j))) ∧
      (∀ n i p, p ∈ B n i → max B₀ n < p.val ∧ Separated H p) ∧
      (∀ i, Tendsto (fun n => ∑ p ∈ B n i, (p.val : ℝ)⁻¹) atTop (𝓝 (b i : ℝ)))

def generatingProductStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (H : Finset ℤ) (B : ι → Finset Nat.Primes),
    Pairwise (fun i j => Disjoint (B i) (B j)) →
    (∀ i p, p ∈ B i → Separated H p) →
    ∀ w : ι → H → ℂ, (∀ i h, ‖w i h‖ = 1) →
      countMoment H B w =
        ∏ i, ∏ p ∈ B i, (1 + (p.val : ℂ)⁻¹ * ∑ h : H, (w i h - 1))

def higherValuationBoundStatement : Prop :=
  ∀ (H : Finset ℤ) (B : Finset Nat.Primes),
    residueHaar {z | ∃ p ∈ B, ∃ h ∈ H,
      (2 : WithTop ℤ) ≤ extendedValuation p (translate h z)} ≤
      (H.card : ℝ≥0∞) * ∑ p ∈ B, ((p.val : ℝ≥0∞) ^ 2)⁻¹

/-- Counts in a finite Euclidean space, with the usual inclusion of the count lattice. -/
def countVector {ι : Type} [Fintype ι] (H : Finset ℤ)
    (B : ι → Finset Nat.Primes) (z : ProfiniteInt) : EuclideanSpace ℝ (ι × H) :=
  WithLp.toLp 2 (fun ih => (firstHitCount (B ih.1) ih.2.val z : ℝ))

/-- Independent Poisson counts at all group-site pairs. -/
def poissonVector {ι : Type} [Fintype ι] (H : Finset ℤ) (b : ι → ℝ≥0) :
    ProbabilityMeasure (EuclideanSpace ℝ (ι × H)) :=
  let f : (ι × H → ℕ) → EuclideanSpace ℝ (ι × H) :=
    fun x => WithLp.toLp 2 (fun ih => (x ih : ℝ))
  let μ := Measure.pi (fun ih : ι × H => poissonMeasure (b ih.1))
  ⟨μ.map f, (Measure.isProbabilityMeasure_map_iff (Measurable.of_discrete : Measurable f).aemeasurable).2 inferInstance⟩

def poissonLimitStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] (H : Finset ℤ) (B : ℕ → ι → Finset Nat.Primes)
    (b : ι → ℝ≥0),
    (∀ n, Pairwise (fun i j => Disjoint (B n i) (B n j))) →
    (∀ n i p, p ∈ B n i → Separated H p) →
    (∀ K : ℕ, ∀ᶠ n in atTop, ∀ i p, p ∈ B n i → K < p.val) →
    (∀ i, Tendsto (fun n => ∑ p ∈ B n i, (p.val : ℝ)⁻¹) atTop (𝓝 (b i : ℝ))) →
    ∃ μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (ι × H)),
      (∀ n, (μ n : Measure _) = residueHaar.map (countVector H (B n))) ∧
      Tendsto μ atTop (𝓝 (poissonVector H b))

end

end ComplexShiftLimits.PoissonPrimesSpec
