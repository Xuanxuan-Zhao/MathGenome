import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0210
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open P202.GeodesicData P202.CriticalityData
open Geo0701Specs.InjectivityRadius Specs.Geo0701.ConjugateRadius
open Geo0701.Specs.ClosedGeodesics
open scoped ENNReal
namespace Specs.IndexGeometry.GEO12.ShortGeodesic

abbrev Slots (n : ℕ) := Fin n × Fin n × Fin n × Fin n

/-- The lowered tensor in orthonormal coordinates, with squared Hilbert-Schmidt
norm at most one. The array is specified by its multilinear expansion. -/
def RmBound {n : ℕ} {M : Type} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (R : CurvatureTensor S) : Prop :=
  ∀ p : M, ∃ (e : TangentSpace S p ≃ₗ[ℝ] (Fin n → ℝ)) (A : Slots n → ℝ),
    (∀ x, ∑ i, (e x i)^2 = pairing g p x x) ∧
    (∀ x y z w, pairing g p (R.val p x y z) w =
      ∑ i : Slots n, A i * (e x i.1 * e y i.2.1 * e z i.2.2.1 * e w i.2.2.2)) ∧
    ∑ i, (A i)^2 ≤ 1

def conjugate : Prop :=
  ∀ {n : ℕ} {M : Type} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F),
    RmBound g R → ENNReal.ofReal Real.pi ≤ conjValue S g C hC R hR F hF

def zeroDim : Prop :=
  ∀ {M : Type} [TopologicalSpace M] (S : SmoothManifold 0 .euclidean M)
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ F : CurveFamily (Phase S), IsMaximalFamily S C F → injValue g F = ⊤

/-- A closed manifold presented as the finite disjoint union of its closed
connected components. The family may be empty. -/
def realization : Prop :=
  ∀ {n : ℕ} {ι : Type} [Finite ι] (M : ι → Type) [∀ a, TopologicalSpace (M a)]
    [∀ a, ConnectedSpace (M a)] [∀ a, CompactSpace (M a)]
    (S : ∀ a, SmoothManifold n .euclidean (M a)) (g : ∀ a, RiemannianMetric (S a))
    (C : ∀ a, Connection (tangentBundle (S a))) (R : ∀ a, CurvatureTensor (S a))
    (F : ∀ a, CurveFamily (Phase (S a))),
    (∀ a, IsLeviCivita (g a) (C a)) → (∀ a, RepresentsCurvature (C a) (R a)) →
    (∀ a, IsMaximalFamily (S a) (C a) (F a)) → (∀ a, RmBound (g a) (R a)) →
    let i := ⨅ a, injValue (g a) (F a)
    i < ENNReal.ofReal Real.pi →
    0 < n ∧ 0 < i ∧ ∃ a, injValue (g a) (F a) = i ∧
      ∃ (P : ℝ) (q : ℝ → Phase (S a)), isUnitClosedGeodesic (g a) (C a) P q ∧
        SmoothCurveOn (S a) (fun t => (q t).1) Set.univ ∧
        ENNReal.ofReal (closedGeodesicLength (g a) P q) = 2 * i
end Specs.IndexGeometry.GEO12.ShortGeodesic
