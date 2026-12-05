import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.MaximalSmoothFlow
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.IntrinsicBoundary

namespace Specs.Geo06.FlowBoxesAndFlowout

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.FiniteRegularityData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.VectorFieldData
open Specs.Geo06.FiniteRegularityTangent (IsSmoothFiberComparison)
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily flowDomain)
open Specs.Geo06.ManifoldMapClasses (IsContDiffEmbeddingValue)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue)
open Set Filter
open scoped Topology

universe u v w

/-- A (C^r) coordinate representative on an ambient open neighborhood. -/
def CoordinateGerm {P : Type u} {E : Type v} {G : Type w}
    [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (r : ℕ∞) (c : P → E) (f : P → G) (p : P) : Prop :=
  ∃ U : Set E, IsOpen U ∧ c p ∈ U ∧
    ∃ g : E → G, ContDiffOn ℝ r g U ∧ (fun q => g (c q)) =ᶠ[𝓝 p] f

/-- Transversality uses the range of the actual differential of the embedding
and the actual field value, identified in the same intrinsic smooth fiber. -/
def Transverse {k : ℕ} {a b : ModelKind} {H : Type u} {M : Type v}
    [TopologicalSpace H] [TopologicalSpace M]
    (A : Set (ModelChart k a H)) (S : SmoothManifold (k+1) b M)
    {B : TangentBundleStructure S} (X : SmoothField B) (i : H → M) : Prop :=
  ∀ q, ∃ (P : FiberModel A q) (Q : FiberModel S.smoothStructure.val (i q)),
    letI := P.group; letI := P.module; letI := Q.group; letI := Q.module
    ∃ (L : CoordinateTangent A q →ₗ[ℝ] CoordinateTangent S.smoothStructure.val (i q))
      (K : CoordinateTangent S.smoothStructure.val (i q) ≃ₗ[ℝ] TangentSpace S (i q)),
      IsCoordinateDifferential i q P Q L ∧ IsSmoothFiberComparison S (i q) Q K ∧
      ∀ w : TangentSpace S (i q), ∃ t : ℝ, ∃ v : CoordinateTangent A q,
        t • X.val (i q) + K (L v) = w

/-- Both smoothness tests are joint tests, with time as the first coordinate.
The derivative along the time line is the pushforward of the unit time
vector, tested in every ambient chart. -/
def IsFlowout {k : ℕ} {a b : ModelKind} {H : Type u} {M : Type v}
    [TopologicalSpace H] [TopologicalSpace M]
    (r : ℕ∞) (A : Set (ModelChart k a H)) (S : SmoothManifold (k+1) b M)
    {B : TangentBundleStructure S} (X : SmoothField B) (i : H → M) (F : CurveFamily M)
    (V : Set (ℝ × H)) (W : Set M) (h : V ≃ₜ W) : Prop :=
  (∀ q, (0,q) ∈ V) ∧
  V ⊆ (fun z : ℝ × H => (z.1, i z.2)) ⁻¹' flowDomain F ∧
  (∀ z : V, (h z).val = F.curve (i z.val.2) z.val.1) ∧
  range i ⊆ W ∧
  (∀ z : V, ∀ e ∈ A, ∀ d ∈ S.smoothStructure.val,
    z.val.2 ∈ e.source → (h z).val ∈ d.source →
    CoordinateGerm r (fun w : V => (w.val.1,(e w.val.2).val))
      (fun w => (d (h w).val).val) z) ∧
  (∀ p : W, ∀ d ∈ S.smoothStructure.val, ∀ e ∈ A,
    p.val ∈ d.source → (h.symm p).val.2 ∈ e.source →
    CoordinateGerm r (fun q : W => (d q.val).val)
      (fun q => ((h.symm q).val.1,(e (h.symm q).val.2).val)) p) ∧
  ∀ z : V, ∀ (d : ModelChart (k+1) b M)
    (hd : d ∈ S.smoothStructure.val) (hp : F.curve (i z.val.2) z.val.1 ∈ d.source),
    HasDerivAt (by
      classical
      exact fun t => (d (if ht : (t,z.val.2) ∈ V then (h ⟨_,ht⟩).val else (h z).val)).val)
      (B.fiberCoordinates.equiv d hd (F.curve (i z.val.2) z.val.1) hp
        (X.val (F.curve (i z.val.2) z.val.1))) z.val.1

def hypersurface_flowoutType : Prop :=
  ∀ {k : ℕ} {a b : ModelKind} {H M : Type u}
    [TopologicalSpace H] [TopologicalSpace M] (r : ℕ∞), 1 ≤ r →
    ∀ (A : Set (ModelChart k a H)), IsContDiffAtlas r A →
    mixedIntrinsicBoundaryValue ((fun e => ⟨a,e⟩) '' A) = ∅ →
    ∀ (S : SmoothManifold (k+1) b M), intrinsicBoundary S = ∅ →
    ∀ (B : TangentBundleStructure S) (X : SmoothField B) (F : CurveFamily M),
    IsMaximalFamily X F → ∀ i : H → M,
    IsContDiffEmbeddingValue A S.smoothStructure.val i r → Transverse A S X i →
    ∃ (V : Set (ℝ × H)) (W : Set M), IsOpen V ∧ IsOpen W ∧
      ∃ h : V ≃ₜ W, IsFlowout r A S X i F V W h

/-- The chart is centered at the given point. The derivative along the
maximal integral curve based at each point of the chart is ((1,0)). -/
def IsFlowBox {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (F : CurveFamily M) (p : M)
    (h : OpenPartialHomeomorph M (ℝ × Euclidean k)) : Prop :=
  p ∈ h.source ∧ h p = (0,0) ∧
  (∀ q ∈ h.source, ∀ d ∈ S.smoothStructure.val, q ∈ d.source →
    CoordinateGerm ⊤ (fun y => (d y).val) h q) ∧
  (∀ z ∈ h.target, ∀ d ∈ S.smoothStructure.val, h.symm z ∈ d.source →
    CoordinateGerm ⊤ id (fun w => (d (h.symm w)).val) z) ∧
  ∀ q ∈ h.source, HasDerivAt (fun t => h (F.curve q t)) (1,0) 0

def flow_boxType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M), intrinsicBoundary S = ∅ →
    ∀ (B : TangentBundleStructure S) (X : SmoothField B) (F : CurveFamily M),
    IsMaximalFamily X F → ∀ p : M, X.val p ≠ 0 → 0 < n ∧
      ∃ h : OpenPartialHomeomorph M (ℝ × Euclidean (n-1)), IsFlowBox S F p h

end Specs.Geo06.FlowBoxesAndFlowout
