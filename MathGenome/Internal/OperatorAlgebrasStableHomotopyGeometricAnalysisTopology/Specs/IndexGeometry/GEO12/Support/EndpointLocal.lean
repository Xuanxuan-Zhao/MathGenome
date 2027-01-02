import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SliceRegularity

open Set
namespace IndexGeometry.GEO12.Parabolic.C06_05
open Sobolev Systems
namespace ExpectedLocal

def local_time_step : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (Q : QuasilinearData E) {s a T : ℝ}, s < T → a ∈ Ico s T →
    QuasilinearSystem G Q → ∀ v : Path E, SmoothPath (Ico s T) v →
    (∀ t ∈ Ico s T, admissible G Q t (v t)) → CompactJets G Q (Ico a T) v →
    ∀ n : ℕ,
      (∀ j ≤ n, SpatialBounds (Ico a T) ((timeDerivative (Ico s T))^[j] v)) →
      ∀ f : Path E, SmoothPath (Ico s T) f →
      (∀ j ≤ n, SpatialBounds (Ico a T) ((timeDerivative (Ico s T))^[j] f)) →
      EqOn (timeDerivative (Ico s T) v)
        (fun t x => quasiAt G Q x t (v t) x + f t x) (Ico s T) →
      SpatialBounds (Ico a T) ((timeDerivative (Ico s T))^[n+1] v)

def jet_time_continuous : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (Q : QuasilinearData E) {s T : ℝ}, s < T →
    QuasilinearSystem G Q → ∀ u : Path E, SmoothPath (Icc s T) u →
    ∀ x, ContinuousOn (fun t => jet G.conn x t (u t) x) (Icc s T)

def quasi_time_continuous : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (Q : QuasilinearData E) {s T : ℝ}, s < T →
    QuasilinearSystem G Q → ∀ u : Path E, SmoothPath (Icc s T) u →
    (∀ t ∈ Icc s T, admissible G Q t (u t)) →
    ∀ x, ContinuousOn (fun t => E.coord x x (quasiAt G Q x t (u t) x)) (Icc s T)

end ExpectedLocal
end IndexGeometry.GEO12.Parabolic.C06_05
