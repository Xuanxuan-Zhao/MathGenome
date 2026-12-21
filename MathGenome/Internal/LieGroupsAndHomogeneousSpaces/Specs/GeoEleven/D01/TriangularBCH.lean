import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.UnitriangularLog
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.NilpotentProduct
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.BCHMatrixCoefficients
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.EmbeddedLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.MatrixGL

open scoped ContDiff Manifold Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
open Set
open Specs.GeoEleven.UnitriangularLog

noncomputable section

namespace Specs.GeoEleven.TriangularBCH

attribute [local instance 100] LieRing.ofAssociativeRing

/-- All brackets of length greater than the matrix size vanish. -/
def nilpotenceType : Prop :=
  ∀ (n : ℕ) (u : LieSubalgebra ℝ (Mat n)),
    (∀ X ∈ u, X ∈ strictUpperValue n) →
    LieModule.lowerCentralSeries ℝ u u n = ⊥

/-- The universal terminating BCH law agrees with multiplication of exponentials. -/
def exp_mul_expType : Prop :=
  ∀ (n : ℕ) (u : LieSubalgebra ℝ (Mat n)),
    (∀ X ∈ u, X ∈ strictUpperValue n) →
    ∀ X Y : u,
      NormedSpace.exp (X : Mat n) * NormedSpace.exp (Y : Mat n) =
        NormedSpace.exp ((Specs.GeoEleven.C02.NilpotentProduct.product n X Y : u) : Mat n)

local instance {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
    [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by simp)

set_option backward.isDefEq.respectTransparency false in
/-- In the inherited topology, the exponential image is a closed embedded Lie
subgroup with global logarithm coordinates. Its inclusion differential at one,
read in matrix coordinates, identifies its Lie algebra with the given subalgebra. -/
def subgroupType : Prop :=
  ∀ (n : ℕ) (u : LieSubalgebra ℝ (Mat n)),
    (∀ X ∈ u, X ∈ strictUpperValue n) →
    ∃ (H : Subgroup (Mat n)ˣ), Exists fun (c : ChartedSpace ↥u ↥H) =>
      letI : ChartedSpace ↥u ↥H := c
      Exists fun (lg : LieGroup 𝓘(ℝ, ↥u) ∞ H) =>
        letI : LieGroup 𝓘(ℝ, ↥u) ∞ ↥H := lg
        IsClosed (H : Set (Mat n)ˣ) ∧
        Set.range (fun h : H => ((h : (Mat n)ˣ) : Mat n)) =
          Set.range (fun X : u => NormedSpace.exp (X : Mat n)) ∧
        _root_.GeoEleven.SmoothEmbedding 𝓘(ℝ, ↥u) 𝓘(ℝ, Mat n) (H.subtype : H → (Mat n)ˣ) ∧
        ∃ e : Diffeomorph 𝓘(ℝ, ↥u) 𝓘(ℝ, ↥u) ↥u ↥H ∞,
          (∀ X : u, ((e X : (Mat n)ˣ) : Mat n) = NormedSpace.exp (X : Mat n)) ∧
          (∀ h : H, (e.symm h : Mat n) = logValue ((h : (Mat n)ˣ) : Mat n)) ∧
          ∃ l : _root_.GroupLieAlgebra 𝓘(ℝ, ↥u) H ≃ₗ⁅ℝ⁆ u,
            ∀ v, (l v : Mat n) =
              mfderiv 𝓘(ℝ, ↥u) 𝓘(ℝ, Mat n)
                (fun h : H => ((h : (Mat n)ˣ) : Mat n)) 1 v

end Specs.GeoEleven.TriangularBCH
