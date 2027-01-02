import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_2
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_A4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_A5

noncomputable section
open Set IndexGeometry.GEO12 IndexGeometry.TOP05.CollarSpec SmoothManifolds.CollarData
open IndexGeometry.TOP08.Structures IndexGeometry.TOP08.Assembly IndexGeometry.TOP08.Links

namespace Specs.IndexGeometry.TOP08.Triangulations

def simplex (n : ℕ) : Complex (Fin n) where
  faces := univ
  empty := trivial
  down := fun _ _ => trivial
  finiteStar _ := toFinite _

variable {V W : Type} {M B : Manifold} {K : Complex V} {L : Complex W}

/-- The link of a boundary vertex is a ball with the boundary sublink
as its entire boundary. For n = 1 its boundary is empty. -/
def CombinatorialPair (h : Triangulation K M) : Prop :=
  RegularTri M K h ∧ ∃ S : Complex V, S.faces ⊆ K.faces ∧
    (∀ x : ↥(realization K), x.val ∈ realization S ↔ h x ∈ M.model.boundary M) ∧
    ∀ v (hv : {v} ∈ K.faces),
      ({v} ∉ S.faces → Nonempty (PLHomeomorphism (link K v hv) (sphereBoundary M.dim))) ∧
      ∀ hs : {v} ∈ S.faces, 0 < M.dim ∧
        ∃ e : PLHomeomorphism (link K v hv) (simplex M.dim),
          ∀ x : ↥(realization (link K v hv)),
            x.val ∈ realization (link S v hs) ↔ ∃ i, (e.val x).val i = 0

def closed : Prop :=
  ∀ M : Manifold, Closed M →
    ∃ (V : Type) (K : Complex V) (h : Triangulation K M),
      RegularTri M K h ∧ SphericalLinks K M.dim

def compact : Prop :=
  ∀ M : Manifold, CompactSpace M →
    ∃ (V : Type) (K : Complex V) (h : Triangulation K M), CombinatorialPair h

def strip (a : Face B M) (b : Triangulation K B) (c : Collar M)
    (h : Triangulation L M) : Prop :=
  ∃ r ∈ Ioo (0:ℝ) 1, ∃ C : Complex W, C.faces ⊆ L.faces ∧
    (∀ x : ↥(realization L), x.val ∈ realization C ↔
      ∃ y : B, ∃ t : CollarTime, t.val ≤ r ∧ h x = atTime c (a.incl y) t) ∧
    ∀ s ∈ C.faces, ∃ q ∈ K.faces, ∃ p : (W → ℝ) →ᵃ[ℝ] ((V → ℝ) × ℝ),
      ∀ x : ↥(realization L), x.val ∈ faceSet s →
        ∃ y : ↥(realization K), y.val ∈ faceSet q ∧ ∃ t : CollarTime,
          t.val ≤ r ∧ p x.val = (y.val,t.val) ∧ h x = atTime c (a.incl (b y)) t

def relative : Prop :=
  ∀ (M : Manifold) [CompactSpace M] (B : Manifold), Closed B →
  ∀ a : Face B M, Function.Surjective a.incl →
  ∀ (V : Type) (K : Complex V) (b : Triangulation K B), RegularTri B K b →
  ∀ c : Collar M, ∃ (W : Type) (L : Complex W) (h : Triangulation L M),
    CombinatorialPair h ∧ strip a b c h

def uniqueness : Prop :=
  ∀ (M : Manifold), Closed M →
  ∀ (V W : Type) (K : Complex V) (L : Complex W)
    (f : Triangulation K M) (g : Triangulation L M),
    RegularTri M K f → RegularTri M L g → Nonempty (PLHomeomorphism K L)

def comparison : Prop := Specs.IndexGeometry.TOP08.Comparison.comparison
end Specs.IndexGeometry.TOP08.Triangulations
