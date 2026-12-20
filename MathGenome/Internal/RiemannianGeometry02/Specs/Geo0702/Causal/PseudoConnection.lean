import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Conventions
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoKoszul
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0105

set_option autoImplicit false

namespace Specs.Geo0702.Causal.PseudoConnection

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData
open _root_.P202.ConnectionData _root_.P202.GeodesicData
open _root_.P202.LeviCivitaData (IsTorsionFree coordinateVector christoffel)
open _root_.Geo0701.PseudoMetricData.Specs (PseudoMetric IsLeviCivita)
open _root_.Geo0701.PseudoKoszul.Specs (koszulRHS)
open _root_.Geo0702.BundleData (IndefiniteMetric IsMetricCompatible)
open Specs.Geo0702.Causal.Conventions (HasSignature)

universe u

noncomputable section

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- The Gram matrix of the actual coordinate vectors on a chart source. -/
def metricMatrix (g : PseudoMetric S) (c : TangentIndex S) (p : M) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => g.form p (coordinateVector c i p) (coordinateVector c j p)

abbrev MetricMatrixType := type_of% (@metricMatrix)

/-- A metric of the indicated signature has the same pairing in the bundle interface. -/
def BundleMetricType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (index : ℕ),
    HasSignature g index ↔
      ∃ h : IndefiniteMetric (tangentBundle S) index, h.toPseudoMetric.val = g

def CompatibilityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)),
    IsLeviCivita g C ↔ IsTorsionFree C ∧ IsMetricCompatible C g.form

def ExistsUniqueType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S),
    ∃! C : Connection (tangentBundle S), IsLeviCivita g C

def KoszulType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (X Y Z : Field S) (p : M),
      2 * g.form p ((C.cov X Y).val p) (Z.val p) = koszulRHS g X Y Z p

def MetricMatrixDetType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (c : TangentIndex S) (p : (tangentBundle S).baseSet c),
    (metricMatrix g c p.val).det ≠ 0

def ChristoffelType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (c : TangentIndex S) (p : (tangentBundle S).baseSet c) (k i j : Fin n),
      christoffel C c p k i j = (1 / 2 : ℝ) * ∑ l : Fin n,
        (metricMatrix g c p.val)⁻¹ k l *
          (scalarDerivative S (fun q => metricMatrix g c q j l) p.val
              (coordinateVector c i p.val) +
           scalarDerivative S (fun q => metricMatrix g c q i l) p.val
              (coordinateVector c j p.val) -
           scalarDerivative S (fun q => metricMatrix g c q i j) p.val
              (coordinateVector c l p.val))

/-- The chart velocity is the derivative of position, and its derivative is
the Christoffel acceleration. This applies to every tangent connection. -/
def GeodesicEquationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (I : Set ℝ) (q : ℝ → Phase S),
    IsGeodesicOn S C I q →
    ∀ (t : ℝ), t ∈ I → ∀ (c : TangentIndex S)
      (hp : (q t).1 ∈ (tangentBundle S).baseSet c),
      HasDerivAt (fun s => (c.val (q s).1).val) (chartVelocity S c q t) t ∧
      HasDerivAt (chartVelocity S c q)
        (fun k => -∑ i : Fin n, ∑ j : Fin n,
          christoffel C c ⟨(q t).1, hp⟩ k i j *
            chartVelocity S c q t i * chartVelocity S c q t j) t

abbrev SprayType := _root_.Specs.Geo0701.C0105.spray_existsType.{u}

end

end Specs.Geo0702.Causal.PseudoConnection
