import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Manifolds
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Order.Filter.Germ.Basic

noncomputable section
open scoped Manifold ContDiff Topology
open IndexGeometry.GEO12

namespace IndexGeometry.TOP08.Geometry

abbrev Space := Manifold
abbrev ClosedSpace := GEO12.Closed
abbrev SmoothMap := GEO12.Smooth
abbrev Diffeo (M N : Space) := Diffeomorph M.model N.model M N ∞
abbrev Maps (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] := C(X, Y)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

abbrev PairMap (A : Set X) (D : Set Y) :=
  {f : C(X, Y) // Set.MapsTo f A D}

/-- Every time slice respects the pair. The stationary set may be
empty, the distinguished subspace, or a separately specified subset. -/
abbrev PairHomotopy {A : Set X} {D : Set Y} (f g : PairMap A D) (fixed : Set X) :=
  ContinuousMap.HomotopyWith f.val g.val
    (fun h => Set.MapsTo h A D ∧ Set.EqOn h f.val fixed)

variable (B M : Space)

/-- A parametrized open part of the boundary. Use range equality for
the entire boundary, or several such markings for distinct ends. -/
structure BoundaryMarking where
  dim : M.dim = B.dim + 1
  noBoundary : B.model.boundary B = ∅
  incl : B → M
  embedding : GEO12.Embedding B M incl
  face : ∃ U : Set M, IsOpen U ∧ Set.range incl = U ∩ M.model.boundary M

/-- Tangent vectors are represented in the preferred chart at the point.
The model half-space uses the nonnegative last coordinate. -/
def Outward (x : M) (v : Tangent M x) : Prop :=
  x ∈ M.model.boundary M ∧ ∃ i : Fin M.dim, i.val + 1 = M.dim ∧
    (@id (Fin M.dim → ℝ) v) i < 0

variable {B M}

/-- Prepend an outward vector to a pushed-forward boundary frame.
Comparison of signs also works for a signed point at an interval end. -/
def BoundaryOrientation (j : BoundaryMarking B M) (ambient : GEO12.Orientation M)
    (induced : GEO12.Orientation B) : Prop :=
  ∀ (x : B) (b : Frame B x) (v : Tangent M (j.incl x)), Outward M (j.incl x) v →
    ∃ a : Frame M (j.incl x),
      a (Fin.cast j.dim.symm 0) = v ∧
      (∀ i : Fin B.dim, a (Fin.cast j.dim.symm i.succ) =
        mfderiv B.model M.model j.incl x (b i)) ∧
      ambient.sign (j.incl x) a = induced.sign x b

/-- A smooth product chart up to t = 0. Values of the forward map
outside the strip play no role. The inverse is defined on the open
image, so the empty boundary is allowed even on a nonempty manifold. -/
structure CollarChart (j : BoundaryMarking B M) where
  width : ℝ
  positive : 0 < width
  enter : B × ℝ → M
  zero : ∀ x, enter (x, 0) = j.incl x
  smooth : ContMDiffOn (B.model.prod 𝓘(ℝ, ℝ)) M.model ∞ enter
    {p | p.2 ∈ Set.Ico 0 width}
  patch : TopologicalSpace.Opens M
  into : ∀ p, p.2 ∈ Set.Ico 0 width → enter p ∈ patch
  inside : ∀ p, p.2 ∈ Set.Ioo 0 width → enter p ∈ M.model.interior M
  coord : patch → B × ℝ
  inverseSmooth : ContMDiff M.model (B.model.prod 𝓘(ℝ, ℝ)) ∞ coord
  bounds : ∀ y, (coord y).2 ∈ Set.Ico 0 width
  left : ∀ p h, coord ⟨enter p, into p h⟩ = p
  right : ∀ y, enter (coord y) = y.val

/-- Retain the actual product parameter. Two charts agree as germs
when they agree on a one-sided neighborhood at every point of the seam. -/
def collarGerm {j : BoundaryMarking B M} (c : CollarChart j) :=
  fun x : B => (c.enter : Filter.Germ
    (𝓝[{p : B × ℝ | 0 ≤ p.2}] (x, 0)) M)

abbrev Collar (j : BoundaryMarking B M) := ↥(Set.range (collarGerm (j := j)))

end IndexGeometry.TOP08.Geometry

namespace Specs.IndexGeometry.TOP08
open _root_.IndexGeometry.TOP08.Geometry
universe u v

abbrev SpaceType := Type 1
abbrev ClosedSpaceType := Space → Prop
abbrev SmoothMapType := (M N : Space) → (M → N) → Prop
abbrev DiffeoType := Space → Space → Type
abbrev MapsType := (X : Type u) → (Y : Type v) → [TopologicalSpace X] →
  [TopologicalSpace Y] → Type (max u v)
abbrev PairMapType := {X : Type u} → {Y : Type v} → [TopologicalSpace X] →
  [TopologicalSpace Y] → Set X → Set Y → Type (max u v)
abbrev PairHomotopyType := {X : Type u} → {Y : Type v} → [TopologicalSpace X] →
  [TopologicalSpace Y] → {A : Set X} → {D : Set Y} →
  PairMap A D → PairMap A D → Set X → Type (max u v)
abbrev BoundaryMarkingType := Space → Space → Type
abbrev OutwardType := (M : Space) → (x : M) → Tangent M x → Prop
abbrev BoundaryOrientationType := {B M : Space} → BoundaryMarking B M →
  _root_.IndexGeometry.GEO12.Orientation M → _root_.IndexGeometry.GEO12.Orientation B → Prop
abbrev CollarChartType := {B M : Space} → BoundaryMarking B M → Type
abbrev collarGermType := {B M : Space} → {j : BoundaryMarking B M} → CollarChart j →
  (x : B) → Filter.Germ (𝓝[{p : B × ℝ | 0 ≤ p.2}] (x, 0)) M
abbrev CollarType := {B M : Space} → BoundaryMarking B M → Type

def BoundaryMarkingValue := BoundaryMarking
def CollarChartValue := @CollarChart

end Specs.IndexGeometry.TOP08
