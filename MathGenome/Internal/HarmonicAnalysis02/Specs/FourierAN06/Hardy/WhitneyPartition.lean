import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartIV.HardyWhitney
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Dyadic

/-! The partition assertions of Lemma 14.1 of Fourier and Harmonic Analysis. -/

open Set TopologicalSpace MeasureTheory
open ExpandedFA.PartIV.HardyWhitney (DyadicCube)

namespace FourierAN06.Hardy.Whitney

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The open sets of finite positive Lebesgue measure. -/
def EligibleOpen (d : ℕ) :=
  {U : Opens (Point d) // 0 < volume (U : Set (Point d)) ∧ volume (U : Set (Point d)) < ⊤}

/-- The cube at the given level and integer corner of the standard dyadic grid,
including its lower faces and excluding its upper faces. -/
noncomputable def halfOpenCube {d : ℕ} (Q : DyadicCube d) : Set (Point d) :=
  Specs.AN06.Geometry.dyadicBoxValue
    ((Specs.AN06.Geometry.standardDyadicGridValue d).cube (Q.level, Q.corner))

/-- Closed concentric dilation by a side-length factor. Taking the inverse
image of a sup-norm cube gives the axis-parallel cube in Euclidean space. -/
noncomputable def closedDilate {d : ℕ} (Q : DyadicCube d) (factor : ℝ) : Set (Point d) :=
  WithLp.ofLp ⁻¹' Q.dilate factor

noncomputable abbrev star {d : ℕ} (Q : DyadicCube d) : Set (Point d) :=
  closedDilate Q (9 / 8)

structure Partition (d : ℕ) where
  cubes : Set (DyadicCube d)
  weight : cubes → Point d → ℝ

/-- Coordinate words describe all multi-index derivatives, with their order
given by the length of the word. Boundary distances use the Euclidean metric. -/
structure PartitionEstimates {d : ℕ} (U : Opens (Point d)) (W : Partition d)
    (c C b : ℝ) (A : ℕ → ℝ) (N : ℕ) : Prop where
  countable : Countable W.cubes
  cover : (⋃ Q : W.cubes, halfOpenCube Q.val) = U
  disjoint : W.cubes.Pairwise fun Q R => Disjoint (halfOpenCube Q) (halfOpenCube R)
  measurable : ∀ Q : W.cubes, MeasurableSet (halfOpenCube Q.val)
  volume_cube : ∀ Q : W.cubes, volume (halfOpenCube Q.val) = (ENNReal.ofReal Q.val.side) ^ d
  compact_inside : ∀ Q : W.cubes, IsCompact (star Q.val) ∧ star Q.val ⊆ U
  locally_finite : LocallyFinite (fun Q : W.cubes => (Subtype.val : U → Point d) ⁻¹' star Q.val)
  overlap : ∀ x, {Q : W.cubes | x ∈ star Q.val}.Finite ∧ {Q : W.cubes | x ∈ star Q.val}.ncard ≤ N
  distance : ∀ (Q : W.cubes) (x : Point d), x ∈ star Q.val →
    c * Q.val.side ≤ Metric.infDist x (U : Set (Point d))ᶜ ∧
      Metric.infDist x (U : Set (Point d))ᶜ ≤ C * Q.val.side
  smooth : ∀ Q : W.cubes, ContDiff ℝ (⊤ : ℕ∞) (W.weight Q)
  support : ∀ Q : W.cubes, HasCompactSupport (W.weight Q) ∧ tsupport (W.weight Q) ⊆ star Q.val
  nonnegative : ∀ (Q : W.cubes) x, 0 ≤ W.weight Q x
  unity : ∀ x ∈ U, HasSum (fun Q : W.cubes => W.weight Q x) 1
  positive_on_cube : ∀ (Q : W.cubes) (x : Point d), x ∈ halfOpenCube Q.val → b ≤ W.weight Q x
  derivatives : ∀ (Q : W.cubes) (k : ℕ) (a : Fin k → Fin d) (x : Point d),
    ‖iteratedFDeriv ℝ k (W.weight Q) x
      (fun j => WithLp.toLp 2 (ExpandedFA.Distributions.coordinateVector (a j)))‖ ≤
      A k * Q.val.side ^ (-(k : ℤ))

structure NestedEstimates {d : ℕ} (coarse fine : Partition d) (C : ℝ) (N : ℕ) : Prop where
  side_le : ∀ (R : fine.cubes) (Q : coarse.cubes),
    (star R.val ∩ star Q.val).Nonempty → R.val.side ≤ C * Q.val.side
  overlaps : ∀ R : fine.cubes,
    {Q : coarse.cubes | (star R.val ∩ star Q.val).Nonempty}.Finite ∧
      {Q : coarse.cubes | (star R.val ∩ star Q.val).Nonempty}.ncard ≤ N

end FourierAN06.Hardy.Whitney

namespace Specs.FourierAN06.Hardy.Whitney

open _root_.FourierAN06.Hardy.Whitney

/-- A single choice of partitions works for all eligible open sets and all
nested pairs. The overlap, distance and lower-weight constants depend only
on dimension, and the derivative constants may also depend on order. -/
def partitionType : Prop :=
  ∀ (d : ℕ), 0 < d →
    ∃ (c C b : ℝ) (A : ℕ → ℝ) (N : ℕ),
      0 < c ∧ 0 < C ∧ 0 < b ∧ (∀ k, 0 < A k) ∧ 0 < N ∧
      ∃ W : EligibleOpen d → Partition d,
        (∀ U, PartitionEstimates U.val (W U) c C b A N) ∧
        (∀ (U V : EligibleOpen d), (V.val : Set (Point d)) ⊆ U.val →
          NestedEstimates (W U) (W V) C N)

end Specs.FourierAN06.Hardy.Whitney
