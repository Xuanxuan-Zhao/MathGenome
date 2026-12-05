import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.ConicalSquareDefinition
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.WhitneyPartition
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.Balls

/-! The level sets, Whitney pieces and estimates used in AN06-C06-09. -/

noncomputable section

open Set MeasureTheory
open scoped ENNReal
open ExpandedFA.PartIV.HardyWhitney (DyadicCube)

namespace Specs.FourierAN06.Hardy.TentDecomposition

open ConicalSquareDefinition (UpperHalfSpace conicalSquare scaleMeasure)
open _root_.FourierAN06.Hardy.Whitney (Point halfOpenCube closedDilate)

/-- The positive dyadic height at level (k). -/
def height (k : ℤ) : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ k)

def levelSet {d : ℕ} (F : UpperHalfSpace d → ℂ) (k : ℤ) : Set (Point d) :=
  {x | height k < conicalSquare F x}

def densityOpen {d : ℕ} (O : Set (Point d)) : Set (Point d) :=
  {x | (1 / 2 : ℝ≥0∞) <
    Specs.AN06.Maximal.uncenteredBallMaximal (O.indicator fun _ => (1 : ℝ)) x}

/-- The tent defined by the extended Euclidean distance to the complement of the base. -/
def tent {d : ℕ} (V : Set (Point d)) : Set (UpperHalfSpace d) :=
  {z | ENNReal.ofReal z.2.val ≤ Metric.infEDist z.1 Vᶜ}

def layer {d : ℕ} (F : UpperHalfSpace d → ℂ) (k : ℤ) : Set (UpperHalfSpace d) :=
  tent (densityOpen (levelSet F k)) \ tent (densityOpen (levelSet F (k + 1)))

def piece {d : ℕ} (F : UpperHalfSpace d → ℂ) (k : ℤ) (I : DyadicCube d) :
    Set (UpperHalfSpace d) :=
  layer F k ∩ Prod.fst ⁻¹' halfOpenCube I

def conicalMass {d : ℕ} (p : ℝ) (F : UpperHalfSpace d → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, conicalSquare F x ^ p ∂volume

/-- The squared energy of the restriction of (F), with measure (dy,dt/t). -/
def energy {d : ℕ} (F : UpperHalfSpace d → ℂ) (P : Set (UpperHalfSpace d)) : ℝ≥0∞ :=
  ∫⁻ z in P, ‖F z‖ₑ ^ (2 : ℕ) ∂((volume : Measure (Point d)).prod (scaleMeasure 1))

def HeightType := ℤ → ℝ≥0∞
def LevelSetType := ∀ {d : ℕ}, (UpperHalfSpace d → ℂ) → ℤ → Set (Point d)
def DensityOpenType := ∀ {d : ℕ}, Set (Point d) → Set (Point d)
def TentType := ∀ {d : ℕ}, Set (Point d) → Set (UpperHalfSpace d)
def LayerType := ∀ {d : ℕ}, (UpperHalfSpace d → ℂ) → ℤ → Set (UpperHalfSpace d)
def PieceType := ∀ {d : ℕ}, (UpperHalfSpace d → ℂ) → ℤ → DyadicCube d → Set (UpperHalfSpace d)
def ConicalMassType := ∀ {d : ℕ}, ℝ → (UpperHalfSpace d → ℂ) → ℝ≥0∞
def EnergyType := ∀ {d : ℕ}, (UpperHalfSpace d → ℂ) → Set (UpperHalfSpace d) → ℝ≥0∞

def TentBallCriterion : Prop :=
  ∀ {d : ℕ} {V : Set (Point d)} (z : UpperHalfSpace d),
    z ∈ tent V ↔ Metric.ball z.1 z.2.val ⊆ V

def DensityOpenEstimates : Prop :=
  ∀ (d : ℕ), 0 < d →
    ∃ A : ℝ≥0∞, 0 < A ∧ A < ⊤ ∧
      (∀ O : Set (Point d), IsOpen (densityOpen O)) ∧
      Monotone (densityOpen (d := d)) ∧
      (∀ O : Set (Point d), MeasurableSet O → volume O < ⊤ →
        volume (densityOpen O) ≤ A * volume O)

/-- The local square-energy comparison on a portion of a layer with a prescribed footprint. -/
def LayerEnergy : Prop :=
  ∀ (d : ℕ), 0 < d → ∃ A : ℝ≥0∞, 0 < A ∧ A < ⊤ ∧
    ∀ (F : UpperHalfSpace d → ℂ), Measurable F → ∀ {p : ℝ}, 0 < p →
      conicalMass p F < ⊤ → ∀ (k : ℤ) (P : Set (UpperHalfSpace d)) (D : Set (Point d)),
        MeasurableSet P → MeasurableSet D → P ⊆ layer F k →
        (∀ z ∈ P, Metric.ball z.1 z.2.val ⊆ D) →
        energy F P ≤ A * (height k ^ (2 : ℕ)) * volume D

/-- The dyadic superlevel packing estimate before Whitney subdivision. -/
def LevelPacking : Prop :=
  ∀ p : ℝ, 0 < p → ∃ B : ℝ≥0∞, 0 < B ∧ B < ⊤ ∧
    ∀ {d : ℕ} (F : UpperHalfSpace d → ℂ), Measurable F →
      (∑' k : ℤ, (height k ^ p) * volume (levelSet F k)) ≤ B * conicalMass p F

/-- The actual indexed Whitney pieces at the levels of one datum. -/
structure Decomposition {d : ℕ} (F : UpperHalfSpace d → ℂ) (p L : ℝ)
    (A B : ℝ≥0∞) (cubes : ℤ → Set (DyadicCube d)) : Prop where
  open_bases : ∀ k, IsOpen (densityOpen (levelSet F k))
  nested_bases : Antitone fun k => densityOpen (levelSet F k)
  volume_bases : ∀ k, volume (densityOpen (levelSet F k)) ≤ A * volume (levelSet F k)
  countable : ∀ k, (cubes k).Countable
  cover_bases : ∀ k, (⋃ I : cubes k, halfOpenCube I.val) = densityOpen (levelSet F k)
  disjoint_cubes : ∀ k, (cubes k).Pairwise fun I J => Disjoint (halfOpenCube I) (halfOpenCube J)
  measurable_cubes : ∀ (k : ℤ) (I : cubes k), MeasurableSet (halfOpenCube I.val)
  cover_layers : ∀ k, (⋃ I : cubes k, piece F k I.val) = layer F k
  measurable_pieces : ∀ (i : Σ k, cubes k), MeasurableSet (piece F i.1 i.2.val)
  disjoint_pieces : Pairwise fun i j : Σ k, cubes k =>
    Disjoint (piece F i.1 i.2.val) (piece F j.1 j.2.val)
  cover_nonzero : ∀ z, F z ≠ 0 → ∃ (k : ℤ) (I : cubes k), z ∈ piece F k I.val
  footprint : ∀ (k : ℤ) (I : cubes k) z, z ∈ piece F k I.val →
    Metric.ball z.1 z.2.val ⊆ closedDilate I.val L
  energy_bound : ∀ (k : ℤ) (I : cubes k),
    energy F (piece F k I.val) ≤ A * (height k ^ (2 : ℕ)) * volume (halfOpenCube I.val)
  coefficient_bound :
    (∑' k : ℤ, ∑' I : cubes k, (height k ^ p) * volume (halfOpenCube I.val)) ≤
      B * conicalMass p F

def ExistsDecomposition : Prop :=
  ∀ (d : ℕ), 0 < d →
    ∃ (L : ℝ) (A : ℝ≥0∞), 1 ≤ L ∧ 0 < A ∧ A < ⊤ ∧
      ∀ p : ℝ, 0 < p → p ≤ 1 →
        ∃ B : ℝ≥0∞, 0 < B ∧ B < ⊤ ∧
          ∀ (F : UpperHalfSpace d → ℂ), Continuous F → conicalMass p F < ⊤ →
            ∃ cubes : ℤ → Set (DyadicCube d), Decomposition F p L A B cubes

end Specs.FourierAN06.Hardy.TentDecomposition
