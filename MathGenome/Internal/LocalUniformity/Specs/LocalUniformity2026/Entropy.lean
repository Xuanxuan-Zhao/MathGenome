import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Filter Set
open scoped ENat

namespace LocalUniformity

section Metric
variable {Y : Type*} [MetricSpace Y]

/-- The maximum distance at times `0 ≤ j < J`. The empty maximum is zero. -/
def orbitDistance (T : Y → Y) (J : ℕ) (x y : Y) : ℝ :=
  ↑((Finset.range J).sup fun j => nndist ((T^[j]) x) ((T^[j]) y))

def orbitBall (T : Y → Y) (J : ℕ) (δ : ℝ) (x : Y) : Set Y :=
  {y | orbitDistance T J x y < δ}

/-- Minimum number of open orbit balls that cover the full space. -/
noncomputable def orbitBallCoverNumber (T : Y → Y) (δ : ℝ) (J : ℕ) : ℕ∞ :=
  ⨅ (s : Finset Y) (_ : (univ : Set Y) ⊆ ⋃ x ∈ s, orbitBall T J δ x), (s.card : ℕ∞)

end Metric

variable {Y : Type*}

/-- The members of the join of `A` pulled back at times `0 ≤ j < J`. -/
def joinedCover (T : Y → Y) (A : Finset (Set Y)) (J : ℕ) : Set (Set Y) :=
  Set.range fun w : Fin J → {U : Set Y // U ∈ A} =>
    ⋂ j : Fin J, (T^[j.val]) ⁻¹' (w j).val

/-- Minimum cardinality of a subcover drawn from the joined cover. -/
noncomputable def joinedCoverNumber (T : Y → Y) (A : Finset (Set Y)) (J : ℕ) : ℕ∞ :=
  ⨅ (s : Finset (Set Y)) (_ : (↑s : Set (Set Y)) ⊆ joinedCover T A J ∧
    (univ : Set Y) ⊆ ⋃₀ (↑s : Set (Set Y))), (s.card : ℕ∞)

/-- For the positive finite cover numbers in this application, this is `exp(o(J))`. -/
def SubexponentialCoverGrowth (N : ℕ → ℕ∞) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop, (N J).toENNReal ≤ ENNReal.ofReal (Real.exp (ε * J))

def HasZeroOpenCoverEntropy [TopologicalSpace Y] (T : Y → Y) : Prop :=
  ∀ A : Finset (Set Y), (∀ U ∈ A, IsOpen U) → (univ : Set Y) ⊆ ⋃₀ (↑A : Set (Set Y)) →
    SubexponentialCoverGrowth (joinedCoverNumber T A)

def HasZeroOrbitBallEntropy [MetricSpace Y] (T : Y → Y) : Prop :=
  ∀ δ : ℝ, 0 < δ → SubexponentialCoverGrowth (orbitBallCoverNumber T δ)

namespace EntropySpec

def orbitDistanceType := ∀ {Y : Type*} [MetricSpace Y], (Y → Y) → ℕ → Y → Y → ℝ
def orbitBallType := ∀ {Y : Type*} [MetricSpace Y], (Y → Y) → ℕ → ℝ → Y → Set Y
def orbitBallCoverNumberType := ∀ {Y : Type*} [MetricSpace Y], (Y → Y) → ℝ → ℕ → ℕ∞
def joinedCoverType := ∀ {Y : Type*}, (Y → Y) → Finset (Set Y) → ℕ → Set (Set Y)
def joinedCoverNumberType := ∀ {Y : Type*}, (Y → Y) → Finset (Set Y) → ℕ → ℕ∞
def subexponentialCoverGrowthType := (ℕ → ℕ∞) → Prop
def hasZeroOpenCoverEntropyType := ∀ {Y : Type*} [TopologicalSpace Y], (Y → Y) → Prop
def hasZeroOrbitBallEntropyType := ∀ {Y : Type*} [MetricSpace Y], (Y → Y) → Prop

def memOrbitBallStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] (T : Y → Y) (J : ℕ) {δ : ℝ}, 0 < δ →
    ∀ x y : Y, y ∈ orbitBall T J δ x ↔ ∀ j < J, dist ((T^[j]) y) ((T^[j]) x) < δ

def orbitBallMinimumStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] [CompactSpace Y] (T : Y → Y) (δ : ℝ), 0 < δ →
    ∀ J : ℕ, ∃ s : Finset Y, (univ : Set Y) ⊆ ⋃ x ∈ s, orbitBall T J δ x ∧
      (s.card : ℕ∞) = orbitBallCoverNumber T δ J

def joinedCoverMinimumStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] [CompactSpace Y] (T : Y → Y) (A : Finset (Set Y)),
    (∀ U ∈ A, IsOpen U) → (univ : Set Y) ⊆ ⋃₀ (↑A : Set (Set Y)) → ∀ J : ℕ,
      ∃ s : Finset (Set Y), (↑s : Set (Set Y)) ⊆ joinedCover T A J ∧
        (univ : Set Y) ⊆ ⋃₀ (↑s : Set (Set Y)) ∧ (s.card : ℕ∞) = joinedCoverNumber T A J

def orbitBallIffOpenCoverStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (T : Y → Y), Continuous T →
    (HasZeroOrbitBallEntropy T ↔ HasZeroOpenCoverEntropy T)

def orbitBallIffCoverEntropyStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y] (T : Y → Y), Continuous T →
    (HasZeroOrbitBallEntropy T ↔ Dynamics.coverEntropy T univ = 0)

end EntropySpec
end LocalUniformity
