import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakLaplacian
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LipschitzSobolev
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LocalScalarCalculus

/-! The weak gradient of a locally Lipschitz scalar function in GEO-07,
C05.01 and C05.04. -/

open Set TopologicalSpace MeasureTheory
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.BundleOperationsData P202.MetricData
open Geo0701.WeakLaplacianSpec
open scoped ENNReal

namespace Geo0701.WeakGradientFieldSpec

universe u

/-- Existence with a.e. identification of the metric-dual components with the
ordinary partial derivatives in every chart. -/
def exists_weak_gradientType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (U : Opens M) (f : M → ℝ),
    1 ≤ n → locallyLipschitz g U f →
    ∃ G : (p : M) → TangentSpace S p,
      isWeakGradient g U f G ∧
      ∀ c : TangentIndex S,
        let q := (chart c).symm
        ∀ᵐ x ∂P201Specs.domainMeasure (chartDomain c U),
          ∀ i : Fin n,
            pairing g (q x) (G (q x)) (P202.LeviCivitaData.coordinateVector c i (q x)) =
              fderiv ℝ (f ∘ q) x (P201Specs.coordinate n i)

/-- Weak gradients are unique almost everywhere for Riemannian volume on the domain. -/
def ae_uniqueType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (U : Opens M) (f : M → ℝ)
    (G H : (p : M) → TangentSpace S p),
    letI : MeasurableSpace M := borel M
    isWeakGradient g U f G → isWeakGradient g U f H →
    ∀ᵐ p ∂(P202.CutNullData.volume g).restrict U, G p = H p

/-- Contravariant and metric-dual components of any weak gradient of a locally
Lipschitz function are in L² and essentially bounded on every relatively compact
open subdomain of a coordinate domain. -/
def component_boundsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (U : Opens M) (f : M → ℝ)
    (G : (p : M) → TangentSpace S p),
    1 ≤ n → locallyLipschitz g U f → isWeakGradient g U f G →
    ∀ (c : TangentIndex S) (V : P201Specs.Domain n),
      P201Specs.InteriorH2.RelativelyCompactIn V (chartDomain c U) → ∀ i : Fin n,
      let q := (chart c).symm
      let component := fun x =>
        (((P202.ConnectionData.tangentBundle S).trivialization c) ⟨q x, G (q x)⟩).2 i
      let covComponent := fun x =>
        pairing g (q x) (G (q x)) (P202.LeviCivitaData.coordinateVector c i (q x))
      let μ := P201Specs.domainMeasure V
      MemLp component 2 μ ∧ MemLp component ∞ μ ∧
        MemLp covComponent 2 μ ∧ MemLp covComponent ∞ μ

/-- On each smooth open portion the weak gradient agrees almost everywhere
with the intrinsic gradient of the smooth germ. -/
def ae_eq_classicalType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (U : Opens M) (f : M → ℝ)
    (G : (p : M) → TangentSpace S p),
    letI : MeasurableSpace M := borel M
    1 ≤ n → locallyLipschitz g U f → isWeakGradient g U f G →
    ∀ (V : Opens M), V ≤ U →
      (∀ p ∈ V, _root_.Specs.Geo0701.LocalScalarCalculus.SmoothAt (S := S) f p) →
      ∀ᵐ p ∂(P202.CutNullData.volume g).restrict V,
        G p = _root_.Specs.Geo0701.LocalScalar.gradientValue g f p

end Geo0701.WeakGradientFieldSpec
