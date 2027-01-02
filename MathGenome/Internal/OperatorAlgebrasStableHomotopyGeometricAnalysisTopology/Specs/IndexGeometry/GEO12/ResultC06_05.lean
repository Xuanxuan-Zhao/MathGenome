import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SliceRegularity

open Set
namespace IndexGeometry.GEO12.Parabolic.C06_05
open Sobolev Systems

/-- In the differential case there is no analytic premise on a slice term.
In the other case one Hölder exponent and its whole scale suffice. -/
def SliceCondition {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (Q : QuasilinearData E) (F : Slice E) : Prop :=
  F = 0 ∨ ∃ α : ℝ, FullSliceHypotheses G Q α F

/-- Allow the initial time to be the time of a restart. -/
def shortTime : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (Q : QuasilinearData E) (F : Slice E),
    QuasilinearSystem G Q → SliceCondition G Q F →
    ∀ (s : ℝ) (z : Field E), E.SectionOn univ z → admissible G Q s z →
      ∃ b : ℝ, s < b ∧ ∃ v : Path E, v s = z ∧ SmoothSolution G Q F (Icc s b) v

/-- Agreement on every common interval, without the contraction ball restriction. -/
def uniqueness : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (Q : QuasilinearData E) (F : Slice E),
    QuasilinearSystem G Q → SliceCondition G Q F →
    ∀ (I : Set ℝ) (s : ℝ), I.OrdConnected → IsLeast I s →
    ∀ v w : Path E, SmoothSolution G Q F I v → SmoothSolution G Q F I w →
      v s = w s → EqOn v w I

/-- The jet and derivative assumptions are only needed on a terminal tail.
The extension solves the same equation smoothly through the joining time. -/
def continuation : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (Q : QuasilinearData E) (F : Slice E),
    QuasilinearSystem G Q → SliceCondition G Q F →
    ∀ (s T : ℝ), s < T → ∀ v : Path E, SmoothSolution G Q F (Ico s T) v →
    (∃ a ∈ Ico s T, CompactJets G Q (Ico a T) v ∧ SpatialBounds (Ico a T) v) →
      ∃ b : ℝ, T < b ∧ ∃ w : Path E, SmoothSolution G Q F (Icc s b) w ∧
        EqOn w v (Ico s T) ∧ SpatialLimit T v (w T)

end IndexGeometry.GEO12.Parabolic.C06_05
