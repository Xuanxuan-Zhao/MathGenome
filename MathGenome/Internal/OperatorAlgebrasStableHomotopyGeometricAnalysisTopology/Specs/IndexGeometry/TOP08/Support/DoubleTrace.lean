import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Intersections
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
namespace IndexGeometry.TOP08.DoubleTraceSpec
open GEO12 Geometry IntersectionSpec Quadratic P202Specs.Topology
open JointTopology.Homotopy.HCover.Spec Set Filter
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Use the track (t,x) ↦ (t,u_t(x)) for a movie. In the other application
use the given map of the punctured sphere. P and B mark the source and
target boundaries (the target marking may cover just the relevant ends). -/
structure Data where
  X : Space
  M : Space
  P : Space
  B : Space
  j : BoundaryMarking P X
  l : BoundaryMarking B M
  full : range j.incl = X.model.boundary X
  dim : P.dim + P.dim = B.dim
  large : 3 ≤ P.dim
  odd : Odd P.dim
  compact : CompactSpace X
  sx : GEO12.Orientation X
  sm : GEO12.Orientation M
  sp : GEO12.Orientation P
  sb : GEO12.Orientation B
  sourceOri : BoundaryOrientation j sx sp
  targetOri : BoundaryOrientation l sm sb
  b : M
  lift : C(X,Total b)
  f : X → M
  covers : ∀ x, down (lift x) = f x
  smooth : GEO12.Smooth X M f
  inside : MapsTo f (X.model.interior X) (M.model.interior M)
  g : P → B
  edge : ∀ x, f (j.incl x) = l.incl (g x)
  immersion : GEO12.Immersion P B g
  neat : ∀ x v, Outward X x v → Outward M (f x) (mfderiv X.model M.model f x v)

variable (d : Data)
abbrev D (x : d.X) : E d.X.dim →L[ℝ] E d.M.dim :=
  mfderiv d.X.model d.M.model d.f x
abbrev DG (x : d.P) : E d.P.dim →L[ℝ] E d.B.dim :=
  mfderiv d.P.model d.B.model d.g x
def drops : Set d.X := {x | ¬ Function.Injective (D d x)}
def doubles : Set (d.X × d.X) := {p | p.1 ≠ p.2 ∧ d.f p.1 = d.f p.2}
def ends : Set (d.P × d.P) := {p | p.1 ≠ p.2 ∧ d.g p.1 = d.g p.2}
def weight (p : d.P × d.P) : ℤ :=
  chartSign d.sp p.1 * chartSign d.sp p.2 * chartSign d.sb (d.g p.1) *
    sign (block d.dim (DG d p.1) (DG d p.2)).det
def label (p : d.P × d.P) (a : Pi1 d.M d.b) : Prop :=
  prepend a (d.lift (d.j.incl p.2)) = d.lift (d.j.incl p.1)

def Generic : Prop :=
  (∀ p ∈ ends d, (block d.dim (DG d p.1) (DG d p.2)).det ≠ 0) ∧
  (∀ p ∈ doubles d, ∀ w, ∃ u v, D d p.1 u - D d p.2 v = w) ∧
  (∀ x ∈ drops d, Module.finrank ℝ (LinearMap.ker (D d x).toLinearMap) = 1 ∧
    Function.Surjective (JetSpec.rankD (P := fun _ : Fin 1 => d.X) (M := d.M)
      (b := false) (fun _ p => d.f p.2) 0 0 x))

/-- Extension as a continuous fibrewise linear injection over the same map. -/
def Extends : Prop :=
  ∃ A : ∀ x : d.X, Tangent d.X x →L[ℝ] Tangent d.M (d.f x),
    (∀ x, Function.Injective (A x)) ∧
    Continuous (fun z : TangentBundle d.X.model d.X =>
      (⟨d.f z.1, A z.1 z.2⟩ : TangentBundle d.M.model d.M)) ∧
    ∀ x ∈ d.X.model.boundary d.X, A x = mfderiv d.X.model d.M.model d.f x

/-- The quotient by swapping the two points, with its quotient topology. -/
def unordered (X : Type) : Setoid (X × X) :=
  Setoid.ker (fun p => ({p.1,p.2} : Set X))
abbrev Pair (X : Type) := Quotient (unordered X)
abbrev pair {X : Type} (p : X × X) : Pair X := Quotient.mk _ p
def trace : Set (Pair d.X) := closure (pair '' doubles d)
def terminals : Set (Pair d.X) :=
  (fun x => pair (x,x)) '' drops d ∪
  (fun p => pair (d.j.incl p.1,d.j.incl p.2)) '' ends d

/-- Local charts in the unordered space, with a continuous ordering up to
each endpoint. At a diagonal endpoint the ordering stays on one lift. -/
def Chart (z : Pair d.X) : Prop :=
  ∃ a : ℝ → d.X × d.X, pair (a 0) = z ∧
    let S := if z ∈ terminals d then Ici (0 : ℝ) else univ
    ∃ U ∈ 𝓝[S] (0 : ℝ), ContinuousOn a U ∧
      Topology.IsEmbedding (fun t : U => pair (a t)) ∧
      (pair ∘ a) '' U ∈ 𝓝[trace d] z ∧ (pair ∘ a) '' U ⊆ trace d ∧
      (∀ t ∈ U, t ≠ 0 → a t ∈ doubles d) ∧
      ((a 0).1 = (a 0).2 → ∀ t ∈ U, d.lift (a t).1 = d.lift (a t).2)

def compactification : Prop :=
  ∀ d : Data, Generic d → (drops d).Finite ∧ (ends d).Finite ∧
    IsCompact (trace d) ∧ trace d = pair '' doubles d ∪ (fun x => pair (x,x)) '' drops d ∧
    ∀ z ∈ trace d, Chart d z

def parity : Prop :=
  ∀ d : Data, Generic d → Extends d → Even (drops d).ncard

abbrev Count := Q (Pi1 d.M d.b) d.P.dim
def term (a : Pi1 d.M d.b) (z : ℤ) : Count d :=
  project d.P.dim (MonoidAlgebra.single a z)
def Represents (r : Finset (d.P × d.P)) (a : d.P × d.P → Pi1 d.M d.b) :=
  (∀ p ∈ r, p ∈ ends d ∧ label d p (a p)) ∧
  ∀ p ∈ ends d, p ∈ r ↔ p.swap ∉ r
def total (r : Finset (d.P × d.P)) (a : d.P × d.P → Pi1 d.M d.b) : Count d :=
  ∑ p ∈ r, term d (a p) (weight d p)

def reversal : Prop :=
  ∀ d : Data, Generic d → ∀ p ∈ ends d, ∀ a, label d p a →
    label d p.swap a⁻¹ ∧ weight d p.swap = -weight d p ∧
    term d a⁻¹ (weight d p.swap) = term d a (weight d p)

def boundary : Prop :=
  ∀ d : Data, Generic d → (∃ r a, Represents d r a) ∧
    ∀ r a, Represents d r a →
      total d r a + (drops d).ncard • term d 1 1 = 0 ∧
      (Extends d → total d r a = 0)

/-- In adapted coordinates the direction v is the last source axis.
The centre x includes time in the movie case. -/
def dividedDifference : Prop :=
  ∀ (n : ℕ) (A : E n → E n) (U : Set (E n)) (c v : E n),
    IsOpen U → c ∈ U → ContDiffOn ℝ ∞ A U →
    let L := fun x => fderiv ℝ A x v
    L c = 0 → Function.Bijective (fderiv ℝ L c) →
    ∃ (F : E n × ℝ → E n) (γ : ℝ → E n),
      ContDiffAt ℝ ∞ F (c,0) ∧ ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = c ∧
      (∀ᶠ x in 𝓝 c, F (x,0) = L x) ∧
      ∀ᶠ p in 𝓝 (c,(0 : ℝ)),
        (2*p.2) • F p = A (p.1 + p.2 • v) - A (p.1 - p.2 • v) ∧
        (F p = 0 ↔ p.1 = γ p.2)

end IndexGeometry.TOP08.DoubleTraceSpec
