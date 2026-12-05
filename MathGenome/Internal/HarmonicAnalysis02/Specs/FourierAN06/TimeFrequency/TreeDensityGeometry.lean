import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles

/-! The spatial partition and the two estimates used in the tree pairing bound. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

noncomputable section

/-- The dyadic parent, also for intervals with negative index. -/
def dyadicParent (J : DyadicInterval) : DyadicInterval := (J.1 + 1, J.2 / 2)

/-- The concentric triple of a half-open interval. -/
def tripleInterval (J : DyadicInterval) : Set ℝ :=
  Ico (J.lower - J.length) (J.upper + J.length)

def TreeIntervalAdmissible (T : Finset Tile) (J : DyadicInterval) : Prop :=
  ∀ P ∈ T, ¬ P.time.carrier ⊆ tripleInterval J

/-- The intervals maximal among the dyadic intervals whose triples contain no tile time. -/
def TreePartitionInterval (T : Finset Tile) (J : DyadicInterval) : Prop :=
  TreeIntervalAdmissible T J ∧
    ∀ K : DyadicInterval, J.carrier ⊆ K.carrier → TreeIntervalAdmissible T K → K = J

/-- The selector set on one partition interval for the large tiles. -/
def largeTileSet (T : Finset Tile) (F : Set ℝ) (N : ℝ → ℝ) (J : DyadicInterval) : Set ℝ :=
  F ∩ J.carrier ∩ N ⁻¹' (⋃ P ∈ T, ⋃ (_ : 4 * J.length ≤ P.length), P.frequency.right.carrier)

/-- The distance between the two half-open intervals, expressed via their endpoint gaps. -/
def intervalDistance (I J : DyadicInterval) : ℝ :=
  max 0 (max (I.lower - J.upper) (J.lower - I.upper))

def smallTileWeight (J : DyadicInterval) (P : Tile) : ℝ :=
  P.length * (1 + intervalDistance J P.time / P.length) ^ (-10 : ℤ)

def DyadicParentType := type_of% dyadicParent
def TripleIntervalType := type_of% tripleInterval
def TreeIntervalAdmissibleType := type_of% TreeIntervalAdmissible
def TreePartitionIntervalType := type_of% TreePartitionInterval
def LargeTileSetType := type_of% largeTileSet
def IntervalDistanceType := type_of% intervalDistance
def SmallTileWeightType := type_of% smallTileWeight

def TreePartitionParent : Prop :=
  ∀ (T : Finset Tile) (J : DyadicInterval),
    TreePartitionInterval T J ↔
      TreeIntervalAdmissible T J ∧
        ∃ R ∈ T, R.time.carrier ⊆ tripleInterval (dyadicParent J)

def TreePartition : Prop :=
  ∀ (T : Finset Tile), T.Nonempty →
    ∀ x : ℝ, ∃! J : DyadicInterval, TreePartitionInterval T J ∧ x ∈ J.carrier

def LargeTileWitness : Prop :=
  ∀ (T : Finset Tile) (Q : Tile) (J : DyadicInterval),
    IsTree T Q → TreePartitionInterval T J →
    ∃ R ∈ T, ∃ L : Tile, R.time.carrier ⊆ tripleInterval (dyadicParent J) ∧
      L.length = 4 * J.length ∧ R ≤ L ∧
      (∀ P ∈ T, 4 * J.length ≤ P.length → P.frequency.right.carrier ⊆ L.frequency.carrier) ∧
      (∀ x ∈ J.carrier, |x - L.time.center| ≤ 8 * J.length)

def LargeTileDensity : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (T : Finset Tile) (Q : Tile) (F : Set ℝ) (N : ℝ → ℝ) (J : DyadicInterval),
      IsTree T Q → MeasurableSet F → volume F < ∞ → Measurable N →
      TreePartitionInterval T J →
      volume (largeTileSet T F N J) ≤ ENNReal.ofReal (C * density T F N * J.length)

def LargeTileLocalization : Prop :=
  ∀ (T : Finset Tile) (Q : Tile) (J : DyadicInterval),
    IsTree T Q → TreePartitionInterval T J →
    (∃ P ∈ T, 4 * J.length ≤ P.length) → J.carrier ⊆ tripleInterval Q.time

def SmallTileSummation : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (T : Finset Tile) (Q : Tile), IsTree T Q →
      (∑' J : {J : DyadicInterval // TreePartitionInterval T J},
        ∑ P ∈ T.filter (fun P => P.length ≤ 2 * J.1.length),
          ENNReal.ofReal (smallTileWeight J.1 P)) ≤ ENNReal.ofReal (C * Q.length)

end

end Specs.FourierAN06.TimeFrequency
