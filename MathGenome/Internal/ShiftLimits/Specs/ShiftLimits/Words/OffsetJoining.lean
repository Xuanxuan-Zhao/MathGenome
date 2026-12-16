import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.Grouping
import Mathlib.Topology.Order.LiminfLimsup

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace ShiftLimits.OffsetJoiningSpec

open ProcessSpec EntropySpec ArcSpec GroupingSpec

noncomputable section

/-- The position of site zero is uniform in each tiling. The tilings are mutually
independent and independent of the input path. -/
def offsetExtension (μ : ProcessLaw Circle) (m : ℕ → ℕ+) :
    ProbabilityMeasure (Path Circle × (∀ j, Fin (m j : ℕ))) := by
  letI (j : ℕ) : NeZero (m j : ℕ) := ⟨(m j).ne_zero⟩
  exact ⟨(μ : Measure (Path Circle)).prod
    (Measure.infinitePi fun j => uniformOn (univ : Set (Fin (m j : ℕ)))), inferInstance⟩

def blockPosition (m : ℕ+) (r : Fin (m : ℕ)) (i : ℤ) : Fin (m : ℕ) :=
  ⟨((i + (r.val : ℤ)) % ((m : ℕ) : ℤ)).toNat, by
    have hm : (0 : ℤ) < (m : ℕ) := by exact_mod_cast m.pos
    have hn := Int.emod_nonneg (i + (r.val : ℤ)) hm.ne'
    have hl := Int.emod_lt_of_pos (i + (r.val : ℤ)) hm
    omega⟩

/-- Apply the same rule on each consecutive block, including blocks at negative sites. -/
def offsetPhase (m : ℕ+) (c : WordGrouping (m : ℕ)) (x : Path Circle)
    (r : Fin (m : ℕ)) (i : ℤ) : Circle :=
  let p := blockPosition m r i
  c.val (fun t => x (i - (p.val : ℤ) + (t.val : ℤ))) p

def offsetJointLaw (μ : ProcessLaw Circle) (m : ℕ → ℕ+)
    (c : ∀ j, WordGrouping (m j : ℕ)) : ProcessLaw (Circle × (ℕ → Circle)) :=
  (offsetExtension μ m).map
    (fun ω i => (ω.1 i, fun j => offsetPhase (m j) (c j) ω.1 (ω.2 j) i))

def offsetPhaseLaw (μ : ProcessLaw Circle) (m : ℕ → ℕ+)
    (c : ∀ j, WordGrouping (m j : ℕ)) (j : ℕ) : ProcessLaw Circle :=
  (offsetExtension μ m).map (fun ω => offsetPhase (m j) (c j) ω.1 (ω.2 j))

def offsetResidualLaw (μ : ProcessLaw Circle) (m : ℕ → ℕ+)
    (c : ∀ j, WordGrouping (m j : ℕ)) (j : ℕ) : ProbabilityMeasure Circle :=
  (offsetExtension μ m).map
    (fun ω => ω.1 0 * (offsetPhase (m j) (c j) ω.1 (ω.2 j) 0)⁻¹)

def offsetJoiningStatement : Prop :=
  ∀ (μ : ProcessLaw Circle), Stationary μ →
    ∀ (m : ℕ → ℕ+) (c : ∀ j, WordGrouping (m j : ℕ)),
      Stationary (offsetJointLaw μ m c) ∧ firstProcessMarginal (offsetJointLaw μ m c) = μ ∧
      ∀ j : ℕ, letI : NeZero (m j : ℕ) := ⟨(m j).ne_zero⟩
        (offsetJointLaw μ m c).map (fun x i => (x i).2 j) = offsetPhaseLaw μ m c j ∧
        processEntropy (offsetPhaseLaw μ m c j) ≤
          ENNReal.ofReal (groupingClassEntropy (groupingJointLaw (wordLaw (m j : ℕ) μ) (c j)) /
            ((m j : ℕ) : ℝ)) ∧
        offsetResidualLaw μ m c j = pooledResidual (groupingJointLaw (wordLaw (m j : ℕ) μ) (c j))

def offsetJoiningOfGapStatement : Prop :=
  ∀ (α coefficient : ℝ), IsArcLength α → 1 < coefficient →
    ∀ (μ : ProcessLaw Circle), Stationary μ →
      liminf (fun n : ℕ+ => letI : NeZero (n : ℕ) := ⟨n.ne_zero⟩
        groupingGap α coefficient (wordLaw (n : ℕ) μ) / ((n : ℕ) : ℝ)) atTop = 0 →
      ∃ (m : ℕ → ℕ+) (c : ∀ j, WordGrouping (m j : ℕ)) (ν : ProbabilityMeasure Circle),
        StrictMono m ∧ Tendsto m atTop atTop ∧
        Tendsto (fun j => letI : NeZero (m j : ℕ) := ⟨(m j).ne_zero⟩
          (groupingCost α coefficient (groupingJointLaw (wordLaw (m j : ℕ) μ) (c j)) -
            arcBlockEntropy α μ (m j : ℕ)) / ((m j : ℕ) : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun j => groupingClassEntropy (groupingJointLaw (wordLaw (m j : ℕ) μ) (c j)) /
          ((m j : ℕ) : ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun j => processEntropy (offsetPhaseLaw μ m c j)) atTop (𝓝 0) ∧
        Tendsto (fun j => arcEntropy α (offsetResidualLaw μ m c j)) atTop
          (𝓝 (arcEntropyRate α μ)) ∧
        WeakConverges atTop (offsetResidualLaw μ m c) ν ∧
        arcEntropy α ν = arcEntropyRate α μ

end

end ShiftLimits.OffsetJoiningSpec
