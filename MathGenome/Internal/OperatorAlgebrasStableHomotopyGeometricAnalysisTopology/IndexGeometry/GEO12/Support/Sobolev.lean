import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev

noncomputable section
namespace IndexGeometry.GEO12.Support.Sobolev

abbrev Distribution := @_root_.IndexGeometry.GEO12.Sobolev.Distribution
abbrev Partition := @_root_.IndexGeometry.GEO12.Sobolev.Partition
abbrev DensityMeasure := @_root_.IndexGeometry.GEO12.Sobolev.DensityMeasure
abbrev H := @_root_.IndexGeometry.GEO12.Sobolev.H
abbrev hNorm := @_root_.IndexGeometry.GEO12.Sobolev.hNorm
abbrev W := @_root_.IndexGeometry.GEO12.Sobolev.W
abbrev wNorm := @_root_.IndexGeometry.GEO12.Sobolev.wNorm
abbrev WZero := @_root_.IndexGeometry.GEO12.Sobolev.WZero
abbrev HZero := @_root_.IndexGeometry.GEO12.Sobolev.HZero
abbrev WLoc := @_root_.IndexGeometry.GEO12.Sobolev.WLoc
abbrev HLoc := @_root_.IndexGeometry.GEO12.Sobolev.HLoc
abbrev L2 := @_root_.IndexGeometry.GEO12.Sobolev.L2
abbrev l2Pair := @_root_.IndexGeometry.GEO12.Sobolev.l2Pair
abbrev Holder := @_root_.IndexGeometry.GEO12.Sobolev.Holder
abbrev holderNorm := @_root_.IndexGeometry.GEO12.Sobolev.holderNorm

end IndexGeometry.GEO12.Support.Sobolev

namespace IndexGeometry.GEO12.Sobolev
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  {d : PositiveDensity M} {U : Set M}

/-- A Fourier component depends only on the cutoff on the distribution's domain. -/
theorem transform_congr {P Q : Partition E U} (u : Distribution E d U)
    {j : Fin P.count} {k : Fin Q.count}
    (hc : P.center j = Q.center k) (he : Set.EqOn (P.cut j) (Q.cut k) U)
    (i : Fin E.rank) (ξ : X M) :
    transform P u j i ξ = transform Q u k i ξ := by
  have h : U.indicator (P.cut j) = U.indicator (Q.cut k) := by
    funext x
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx, he hx]
    · simp only [Set.indicator_of_notMem hx]
  unfold transform
  rw [hc, h]

end IndexGeometry.GEO12.Sobolev
