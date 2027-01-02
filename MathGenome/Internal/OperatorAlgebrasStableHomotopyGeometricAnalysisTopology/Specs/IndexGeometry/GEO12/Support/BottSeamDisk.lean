import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantExcision

noncomputable section
namespace IndexGeometry.GEO12.Support.BottGridExcision
open Equivariant.Relative Set Psi.Summand
open scoped _root_.Manifold ContDiff Topology
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 400000

namespace Filling
open Equivariant Filter

variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U}
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}

structure Disk (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T) where
  C : Set U
  compact : IsCompact C
  stable : ∀ g : G, ∀ x ∈ C, g • x ∈ C
  s : ℝ → ℝ → D.Symb T
  joint : ContinuousSeam ∅ s
  iso : ∀ t ∈ Icc (0:ℝ) 1, ∀ x r ξ, Edge C x r ξ → Function.Bijective (s t r x ξ)
  rays : ∀ t ∈ Icc (0:ℝ) 1, ∀ x r ξ, Edge ∅ x r ξ →
    ∀ c : ℝ, 0 < c → s t r x (c • ξ) = s t r x ξ
  center : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ξ, s t 0 x ξ = s t 0 x 0
  invariant : ∀ t ∈ Icc (0:ℝ) 1, ∀ g x r ξ, Edge ∅ x r ξ →
    symbolOrbit a b (s t r) g x ξ = s t r x ξ

def Tracks (F : Disk a b) (p q : Seam a b) : Prop :=
  p.K ⊆ F.C ∧ q.K ⊆ F.C ∧
    ∀ x r ξ, Edge F.C x r ξ → F.s 0 r x ξ = p.s r x ξ ∧ F.s 1 r x ξ = q.s r x ξ

namespace Spec
open Excision

def path_disk : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U}
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [BoundarylessManifold U.model U] [LocallyCompactSpace U]
    {p q : Seam a b} (hp : Path p q), ∃ F : Disk a b, Tracks F p q

def compatible_disk : Prop :=
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {I : ModelWithCorners ℝ L H} {U : Manifold}
  [MulAction G U] [ContMDiffSMul I U.model ∞ G U]
  {D T : Psi.Summand U}
  {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
    {M : Manifold} [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    {S R : Psi.Summand M} {c : SummandAction (G := G) I S} {e : SummandAction (G := G) I R}
    {p : Seam a b} {q : Seam c e} {i : D01_02.Inclusion U M}
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [BoundarylessManifold M.model M] [LocallyCompactSpace M]
    (E : Extension i p q) (hi : ∀ (g : G) x, i.f (g • x) = g • i.f x),
    ∃ (F : Disk a b) (H : Disk c e), F.C ⊆ E.W ∧ H.C = i.f '' F.C ∧
      Tracks F p p ∧ Tracks H q q ∧
      ∀ t x, x ∈ E.W → ∀ r ξ, Edge ∅ x r ξ → ∀ v (w : LinearMap.ker (E.back x)),
        H.s t r (i.f x) (push i x ξ) (E.src.f x v + w.val) =
          E.dst.f x (F.s t r x ξ v) + E.extra x w.val

end Spec
end Filling
end IndexGeometry.GEO12.Support.BottGridExcision
