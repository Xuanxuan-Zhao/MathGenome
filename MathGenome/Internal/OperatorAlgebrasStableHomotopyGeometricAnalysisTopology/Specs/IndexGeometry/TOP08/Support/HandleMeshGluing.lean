import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleProtected
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandlePrismMesh
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Refine

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open Set Topology Structures JointTopology HandleData Subdivision
open scoped unitInterval
variable {X : Type} [TopologicalSpace X]
  {d k q m : ℕ} {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
  (E : T.Enlargement)

def floorMap (x : ↥E.outside) := T.cyl (x.val,0)

theorem floor_emb : IsEmbedding (floorMap E) :=
  T.cylinder.comp ((isEmbedding_graph continuous_const).comp IsEmbedding.subtypeVal)

def floorCoord : ↥E.outside ≃ₜ ↥(range (floorMap E)) := (floor_emb E).toHomeomorph

def exteriorProduct : ProductRegion X where
  base := range (floorMap E)
  map z := T.cyl (((floorCoord E).symm z.1).val,z.2)
  emb := T.cylinder.comp ((IsEmbedding.subtypeVal.comp
    (floorCoord E).symm.isEmbedding).prodMap IsEmbedding.id)
  zero x := congrArg Subtype.val ((floorCoord E).apply_symm_apply x)

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open JointTopology HandleData SmoothManifolds.ModelData SmoothManifolds.CornerData
open Set Filter Topology Structures
open scoped ContDiff unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

structure Describes (P : Plots X) (A : Set (Patch X E)) : Prop where
  cover : ∀ x, ∃ a ∈ A, x ∈ a.dom
  chart : ∀ a ∈ A, IsOpen a.dom ∧ IsEmbedding (a.dom.domRestrict a.coord)
  test : ∀ a ∈ A, ∀ d (s : Set (Euclidean d)) (f : s → X) (z : s), f z ∈ a.dom →
    ContinuousAt f z → (P s f z ↔ ambient a.coord s f z)


def cornerSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n} (W : CornerManifold n X),
    Describes (tests (cornerAtlas W)) (cornerAtlas W)

def closedChartsSpec : Prop :=
  ∀ {d} (W : Body.{0} d),
    Describes (tests (patches W.smooth.smoothStructure.val)) (patches W.smooth.smoothStructure.val)

variable {V : Type}
/-- Smooth simplex data for a parametrization, before gluing or changing
the codomain. -/
def RegularFaces (A : Set (Patch X E)) (K : Structures.Complex V) (h : ↥(realization K) → X) :=
  ∀ s ∈ K.faces, ∀ a ∈ A, ∀ x : ↥(realization K), x.val ∈ faceSet s → h x ∈ a.dom →
    ∃ U : Set (↥s → ℝ), IsOpen U ∧ (fun i : ↥s => x.val i.val) ∈ U ∧
      ∃ g : (↥s → ℝ) → E, ContDiffOn ℝ ∞ g U ∧
        InjOn (fderiv ℝ g ((fun i : ↥s => x.val i.val))) {w | ∑ i, w i = 0} ∧
        ∀ y : ↥(realization K), y.val ∈ faceSet s → (fun i : ↥s => y.val i.val) ∈ U →
          h y ∈ a.dom ∧ g ((fun i : ↥s => y.val i.val)) = a.coord (h y)

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open JointTopology HandleData Set Topology Structures
open scoped unitInterval
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {d k q m : ℕ} {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}
  {P : Simplices X} {T : Trace A S k q m} {R : ProductRegion X}

/-- A product comparison made inside a local mesh, prior to gluing. -/
def LocalProduct (H : Simplices Y) (j : Y → X) (S : Set X) (R : ProductRegion X) :=
  ∃ (B : Simplices ↥R.base) (G : CylinderMesh B) (f : ↥R.base × I → Y),
    B.carries {x | x.val ∈ S} ∧ j ∘ f = R.map ∧ H.Fits G.toSimplices f

def LocalTrace (A : Atlas X (d+1)) (S : Set X) (T : Trace A S k q m)
    (H : Simplices Y) (j : Y → X) :=
  (∀ B, B = T.low ∨ B = T.high →
    ∃ R : ProductRegion X, IsEnd A S B T.region R ∧ LocalProduct H j S R) ∧
  ∃ E : T.Enlargement, LocalProduct H j S (exteriorProduct E)

def LocalStrip (S : Set X) (R : ProductRegion X) (H : Simplices Y) (j : Y → X) :=
  ∃ V : ProductRegion X, V.base = R.base ∧ V.top = R.top ∧ range V.map = range R.map ∧
    V.vertical S = S ∩ range R.map ∧ LocalProduct H j S V

end IndexGeometry.TOP08.HandleBlockGeometry.Protected

namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
open Set Topology Structures Refinement Classical JointTopology HandleData
variable {X : Type} [TopologicalSpace X]

structure Piece (X : Type) [TopologicalSpace X] where
  Y : Type
  [top : TopologicalSpace Y]
  H : Simplices Y
  j : Y → X
  emb : IsEmbedding j

attribute [instance] Piece.top

namespace Piece
variable (P : Piece X)

abbrev labels : Finset P.H.V := P.H.finite.toFinset.biUnion id

def code : X → (↥P.labels → ℝ) × ℝ :=
  Function.extend P.j (fun y => ((fun i : ↥P.labels => (P.H.h.symm y).val i.val),0)) 0

end Piece

def CutMatch (P Q : Piece X) (U : Set X) : Prop :=
  ∃ j : ((↥P.labels → ℝ) × ℝ) → ((↥Q.labels → ℝ) × ℝ),
    Refinement.Piecewise (P.code '' U) j ∧ EqOn (j ∘ P.code) Q.code U

variable {d k q m : ℕ}
def StripMesh (A : Atlas X (d+1)) (S : Set X) (R : ProductRegion X) (P : Piece X) :=
  range P.j = range R.map ∧ RegularFaces A P.H.K (P.j ∘ P.H.h) ∧ LocalStrip S R P.H P.j

def TraceMesh (A : Atlas X (d+1)) (S : Set X) (T : Trace A S k q m) (P : Piece X) :=
  range P.j = T.region ∧ RegularFaces A P.H.K (P.j ∘ P.H.h) ∧ LocalTrace A S T P.H P.j


def vacantSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d k q : ℕ} {A : Atlas X (d+1)} {S : Set X},
    Describes (tests A) A → ∀ {T : Trace A S k q 0}, AttachmentCharts T →
      ∃ P : Piece X, TraceMesh A S T P

def assembleCutsSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [T2Space X] {d : ℕ}
    {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}
    [CompactSpace X] (D : Schedule A L U S c)
    {B : Piece X} {T R : Fin (d+2) → Piece X},
    StripMesh A S D.initial B →
    (∀ i, TraceMesh A S (D.trace i) (T i)) →
    (∀ i, StripMesh A S (D.after i) (R i)) →
    CutMatch B (T 0) D.initial.top →
    (∀ i : Fin (d+1), CutMatch (R i.castSucc) (T i.succ) (D.after i.castSucc).top) →
    (∀ i, CutMatch (T i) (R i) (D.trace i).high) →
    Nonempty (AssemblyData D)

end IndexGeometry.TOP08.HandleBlockGeometry.Protected.Gluing
