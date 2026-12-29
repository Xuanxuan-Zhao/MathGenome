import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace A056
universe u

/-- Locally finite counting measures, allowing multiplicities. The subtype inherits the evaluation σ-algebra from Measure. -/
abbrev PointConfig : ℕ → Type :=
  fun d => {μ : Measure (E d) // ∀ W : Set (E d), MeasurableSet W →
    Bornology.IsBounded W → ∃ (n : ℕ) (x : Fin n → E d),
      μ.restrict W = ∑ i, Measure.dirac (x i)}

def GPoissonDataSpec.PointConfigType := ℕ → Type
def GPoissonDataSpec.PointConfigValue : GPoissonDataSpec.PointConfigType := @PointConfig

/-- Natural count for bounded Borel sets. -/
def pointCount : ∀ {d : ℕ}, PointConfig d → Set (E d) → ℕ :=
  fun {_} ξ A => ⌊(ξ.val A).toReal⌋₊

def GPoissonDataSpec.pointCountType := ∀ {d : ℕ}, PointConfig d → Set (E d) → ℕ
def GPoissonDataSpec.pointCountValue : GPoissonDataSpec.pointCountType := @pointCount

def IsHomogeneousPoisson : ∀ {d : ℕ}, ∀ {Ω : Type u} [MeasurableSpace Ω], Measure Ω → ℝ≥0 → (Ω → PointConfig d) → Prop :=
  fun {d _} [_] P γ η =>
    1 ≤ d ∧ IsProbabilityMeasure P ∧ Measurable η ∧
    (∀ A : Set (E d), MeasurableSet A → Bornology.IsBounded A →
      HasLaw (fun w => pointCount (η w) A)
        (poissonMeasure (γ * (euclideanVolume d A).toNNReal)) P) ∧
    (∀ (n : ℕ) (A : Fin n → Set (E d)), (∀ i, MeasurableSet (A i)) →
      (∀ i, Bornology.IsBounded (A i)) → Pairwise (Function.onFun Disjoint A) →
      iIndepFun (fun i w => pointCount (η w) (A i)) P)

def GPoissonDataSpec.IsHomogeneousPoissonType := ∀ {d : ℕ}, ∀ {Ω : Type u} [MeasurableSpace Ω], Measure Ω → ℝ≥0 → (Ω → PointConfig d) → Prop
def GPoissonDataSpec.IsHomogeneousPoissonValue : GPoissonDataSpec.IsHomogeneousPoissonType := @IsHomogeneousPoisson

def pointSites : ∀ {d : ℕ}, PointConfig d → Set (E d) :=
  fun {_} ξ => {x | ξ.val {x} ≠ 0}

def GPoissonDataSpec.pointSitesType := ∀ {d : ℕ}, PointConfig d → Set (E d)
def GPoissonDataSpec.pointSitesValue : GPoissonDataSpec.pointSitesType := @pointSites

def geometricGraph : ∀ {d : ℕ}, (S : Set (E d)) → ℝ≥0 → SimpleGraph S :=
  fun {_} _ r => {
    Adj := fun x y => x ≠ y ∧ dist x.val y.val ≤ (r : ℝ)
    symm := ⟨fun x y h => ⟨Ne.symm h.1, by rw [dist_comm]; exact h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

def GPoissonDataSpec.geometricGraphType := ∀ {d : ℕ}, (S : Set (E d)) → ℝ≥0 → SimpleGraph S
def GPoissonDataSpec.geometricGraphValue : GPoissonDataSpec.geometricGraphType := @geometricGraph

/-- Number of unordered edges on a finite set of sites. -/
def geometricEdgeCount : ∀ {d : ℕ}, Set (E d) → ℝ≥0 → ℕ :=
  fun {_} S r => (geometricGraph S r).edgeSet.ncard

def GPoissonDataSpec.geometricEdgeCountType := ∀ {d : ℕ}, Set (E d) → ℝ≥0 → ℕ
def GPoissonDataSpec.geometricEdgeCountValue : GPoissonDataSpec.geometricEdgeCountType := @geometricEdgeCount

def sampleEdgeCount : ∀ {d N : ℕ}, (Fin N → E d) → ℝ≥0 → ℕ :=
  fun {_ _} X r => geometricEdgeCount (Set.range X) r

def GPoissonDataSpec.sampleEdgeCountType := ∀ {d N : ℕ}, (Fin N → E d) → ℝ≥0 → ℕ
def GPoissonDataSpec.sampleEdgeCountValue : GPoissonDataSpec.sampleEdgeCountType := @sampleEdgeCount

/-- Edge count in a bounded window. -/
def windowEdgeCount : ∀ {d : ℕ}, PointConfig d → Set (E d) → ℝ≥0 → ℕ :=
  fun {_} ξ W r => geometricEdgeCount (W ∩ pointSites ξ) r

def GPoissonDataSpec.windowEdgeCountType := ∀ {d : ℕ}, PointConfig d → Set (E d) → ℝ≥0 → ℕ
def GPoissonDataSpec.windowEdgeCountValue : GPoissonDataSpec.windowEdgeCountType := @windowEdgeCount

def booleanCoverage : ∀ {d : ℕ}, PointConfig d → ℝ≥0 → Set (E d) :=
  fun {_} ξ r => ⋃ x ∈ pointSites ξ, Metric.closedBall x (r : ℝ)

def GPoissonDataSpec.booleanCoverageType := ∀ {d : ℕ}, PointConfig d → ℝ≥0 → Set (E d)
def GPoissonDataSpec.booleanCoverageValue : GPoissonDataSpec.booleanCoverageType := @booleanCoverage

end A056
