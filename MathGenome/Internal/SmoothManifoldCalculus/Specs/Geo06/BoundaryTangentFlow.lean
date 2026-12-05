import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundaryVelocityCones
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.MaximalSmoothFlow

/-! The two-sided tangential flow clause of GEO-06 D01.01. -/
namespace Specs.Geo06.BoundaryTangentFlow

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.VectorFieldData
  _root_.SmoothManifolds.BoundaryData
open Specs.Geo06.MaximalSmoothFlow
open Specs.Geo06.BoundaryVelocityCones (IsBoundaryStructureValue)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.ManifoldModels (MixedModelChartValue)
open Specs.Geo06.SmoothAtlases (IsMixedContDiffAtlas ModelTransitionContDiff chartToHalfSpace)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue mixedManifoldInteriorValue)
open Specs.Geo06.TangentDerivations (CompatibleChartAt)
open Specs.Geo06.ManifoldMaps (mixedManifoldContDiffAtValue mixedOpenSubsetAtlasValue)
open Set Filter
open scoped Topology

universe u

/-- The tangent hyperplane in the ordinary model. In dimension zero there is no
normal coordinate; for a Euclidean model the boundary condition is vacuous. -/
def FaceTangent : (n : ℕ) → ModelKind → Euclidean n → Prop
  | 0, _, _ => True
  | n + 1, .halfSpace, v => v (Fin.last n) = 0
  | _ + 1, .euclidean, _ => True

/-- Intrinsic tangency, tested in every boundary chart. The boundary tangent
identification upstream identifies this kernel with the inclusion differential's
image, so this is exactly membership in `T_p ∂M`, not an inward inequality. -/
def IsTangentToBoundary {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {B : TangentBundleStructure S}
    (X : SmoothField B) : Prop :=
  ∀ p ∈ intrinsicBoundary S, ∀ (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val),
    ∀ hp : p ∈ e.source, FaceTangent n a (B.fiberCoordinates.equiv e he p hp (X.val p))

/-- Coordinate tangency is membership in the image of the differential of the
inclusion, with the boundary carrying its induced smooth structure. -/
def tangent_iff_boundary_rangeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold (n + 1) .halfSpace M) (B : TangentBundleStructure S)
    (T : SmoothManifold n .euclidean (intrinsicBoundary S))
    (_hT : IsBoundaryStructureValue S T) (h : IsSmoothMap T S Subtype.val)
    (X : SmoothField B), IsTangentToBoundary X ↔
      ∀ p : intrinsicBoundary S,
        X.val p.val ∈ LinearMap.range (differentialValue T S Subtype.val h p)

def maximal_family_existsType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (X : SmoothField B), IsTangentToBoundary X →
      ∃ F : CurveFamily M, IsMaximalFamily X F

/-- Only recorded domains and on-domain values are unique. -/
def maximal_family_uniqueType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (X : SmoothField B), IsTangentToBoundary X →
    ∀ (F G : CurveFamily M), IsMaximalFamily X F → IsMaximalFamily X G →
    ∀ p, (F.interval p).carrier = (G.interval p).carrier ∧
      EqOn (F.curve p) (G.curve p) (F.interval p).carrier

def domain_open_smoothType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (X : SmoothField B), IsTangentToBoundary X →
    ∀ F : CurveFamily M, IsMaximalFamily X F →
      IsOpen (flowDomain F) ∧ ∀ z ∈ flowDomain F, FlowSmoothAt S F z

def lifespan_flow_lawType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (X : SmoothField B), IsTangentToBoundary X →
    ∀ F : CurveFamily M, IsMaximalFamily X F →
    ∀ (p : M) (s : ℝ), s ∈ (F.interval p).carrier →
      (F.interval (F.curve p s)).carrier = {t | s + t ∈ (F.interval p).carrier} ∧
      ∀ t : ℝ, s + t ∈ (F.interval p).carrier →
        F.curve (F.curve p s) t = F.curve p (s + t)

/-- Both forward and reverse preservation are asserted at every admissible
time. Thus neither an interior point nor a boundary point can change stratum. -/
def preserves_boundary_interiorType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (X : SmoothField B), IsTangentToBoundary X →
    ∀ F : CurveFamily M, IsMaximalFamily X F →
    ∀ (p : M) (t : ℝ), t ∈ (F.interval p).carrier →
      (F.curve p t ∈ intrinsicBoundary S ↔ p ∈ intrinsicBoundary S) ∧
      (F.curve p t ∈ manifoldInterior S ↔ p ∈ manifoldInterior S)

def time_diffeomorphType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (X : SmoothField B), IsTangentToBoundary X →
    ∀ F : CurveFamily M, IsMaximalFamily X F →
    ∀ s : ℝ, ∃ (hs : IsOpen (timeDomain F s)) (hneg : IsOpen (timeDomain F (-s))),
      ∃ h : Diffeomorph
        (openSubsetAtlas S.smoothStructure.val (timeDomain F s) hs)
        (openSubsetAtlas S.smoothStructure.val (timeDomain F (-s)) hneg),
        (∀ p : timeDomain F s, (h.toEquiv p).val = F.curve p.val s) ∧
        (∀ q : timeDomain F (-s), (h.toEquiv.symm q).val = F.curve q.val (-s))

/-- The joint flow passes the product coordinate test in the original charts
of an ordinary atlas, including pairs with different model kinds. -/
def MixedFlowSmoothAt {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (MixedModelChartValue n M)) (F : CurveFamily M) (z : ℝ × M) : Prop :=
  ContinuousAt (flow F) z ∧
  ∀ e ∈ A, ∀ d ∈ A, z.2 ∈ e.2.source → flow F z ∈ d.2.source →
    ∃ U : Set (ℝ × Euclidean n), IsOpen U ∧ (z.1, (e.2 z.2).val) ∈ U ∧
      ∃ G : ℝ × Euclidean n → Euclidean n, ContDiffOn ℝ (⊤ : ℕ∞) G U ∧
        (fun w : ℝ × M => G (w.1, (e.2 w.2).val)) =ᶠ[𝓝 z]
          (fun w => (d.2 (flow F w)).val)

/-- A time map and its inverse, smooth in the restrictions of the original
mixed charts to the two actual open time domains. -/
def MixedTimeDiffeomorph {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (MixedModelChartValue n M)) (F : CurveFamily M) (s : ℝ) : Prop :=
  ∃ (hs : IsOpen (timeDomain F s)) (hneg : IsOpen (timeDomain F (-s)))
    (e : timeDomain F s ≃ timeDomain F (-s)),
    (∀ p, (e p).val = F.curve p.val s) ∧
    (∀ q, (e.symm q).val = F.curve q.val (-s)) ∧
    (∀ p, mixedManifoldContDiffAtValue (⊤ : ℕ∞)
      (mixedOpenSubsetAtlasValue A (timeDomain F s) hs)
      (mixedOpenSubsetAtlasValue A (timeDomain F (-s)) hneg) e p) ∧
    (∀ q, mixedManifoldContDiffAtValue (⊤ : ℕ∞)
      (mixedOpenSubsetAtlasValue A (timeDomain F (-s)) hneg)
      (mixedOpenSubsetAtlasValue A (timeDomain F s) hs) e.symm q)

/-- Apply the tangential flow theorem to an ordinary atlas of either model
kind in each chart. The uniform structure represents the same atlas on the
same point type. Both original strata and the original product charts are
used in the conclusion, on the actual maximal flow domain. -/
def mixed_atlas_flowType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    (A : Set (MixedModelChartValue n M)), IsMixedContDiffAtlas (⊤ : ℕ∞) A →
    ∃ (T : OpenPartialHomeomorph (ModelSpace n .euclidean) (ModelSpace n .halfSpace))
      (S : SmoothManifold n .halfSpace M),
      T.source = univ ∧ ModelTransitionContDiff (⊤ : ℕ∞) T ∧
      S.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (chartToHalfSpace T '' A) ∧
      intrinsicBoundary S = mixedIntrinsicBoundaryValue A ∧
      (∀ c ∈ A, ∀ p ∈ c.2.source, CompatibleChartAt S p c.2) ∧
      ∀ (B : TangentBundleStructure S) (X : SmoothField B), IsTangentToBoundary X →
        ∃ F : CurveFamily M, IsMaximalFamily X F ∧ IsOpen (flowDomain F) ∧
          (∀ z ∈ flowDomain F, MixedFlowSmoothAt A F z) ∧
          (∀ (p : M) (t : ℝ), t ∈ (F.interval p).carrier →
            (F.curve p t ∈ mixedIntrinsicBoundaryValue A ↔ p ∈ mixedIntrinsicBoundaryValue A) ∧
            (F.curve p t ∈ mixedManifoldInteriorValue A ↔ p ∈ mixedManifoldInteriorValue A)) ∧
          ∀ s : ℝ, MixedTimeDiffeomorph A F s

end Specs.Geo06.BoundaryTangentFlow
