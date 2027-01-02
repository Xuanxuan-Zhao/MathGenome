import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result5_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DualCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Collars

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.TOP05.CollarSpec
open P202Specs.SingularChains Set
namespace IndexGeometry.TOP08.CapSpec
open Geometry DualCells
set_option maxHeartbeats 1200000

abbrev Base := StandardSphere 4
abbrev V := EuclideanSpace ℝ (Fin 4)
abbrev W := EuclideanSpace ℝ (Fin 8)
abbrev Ball := ↥(Metric.closedBall (0 : V) 1)

/-- A metric four-plane bundle in orthonormal disk coordinates. The changes
on overlaps are restrictions of linear isometries. -/
structure DiskBundle where
  A : Space
  compact : CompactSpace A
  dim : A.dim = 8
  π : C(A, Base)
  smooth : ContMDiff A.model 𝓘(ℝ,V) ∞ π
  zero : C(Base,A)
  section_eq : ∀ x, π (zero x) = x
  U : Base → Set Base
  opened : ∀ x, IsOpen (U x)
  covers : ∀ x, x ∈ U x
  coord : Base → A → V
  param : Base → Base × V → A
  read : ∀ a, ContMDiffOn A.model 𝓘(ℝ,V) ∞ (coord a) (π ⁻¹' U a)
  write : ∀ a, ContMDiffOn (𝓘(ℝ,V).prod 𝓘(ℝ,V)) A.model ∞ (param a)
    (U a ×ˢ Metric.closedBall 0 1)
  left : ∀ a y, π y ∈ U a → coord a y ∈ Metric.closedBall 0 1 ∧
    param a (π y,coord a y) = y
  right : ∀ a x, x ∈ U a → ∀ v ∈ Metric.closedBall (0 : V) 1,
    π (param a (x,v)) = x ∧ coord a (param a (x,v)) = v
  origin : ∀ a x, x ∈ U a → param a (x,0) = zero x
  changes : ∀ a b x, x ∈ U a ∩ U b → ∃ g : V ≃ₗᵢ[ℝ] V,
    ∀ v ∈ Metric.closedBall (0 : V) 1, coord a (param b (x,v)) = g v
  sphere : ∀ a y, π y ∈ U a → (y ∈ Boundary A ↔ ‖coord a y‖ = 1)
  fibre : ∀ x : Base, C(Ball,A)
  fibre_eq : ∀ x v, fibre x v = param x (x,v.val)

structure Attachment (E : DiskBundle) where
  M : Space
  homotopy : IsHomotopySphere 7 M
  a : Face M E.A
  fullA : Function.Surjective a.incl
  φ : Diffeomorph M.model 𝓘(ℝ,EuclideanSpace ℝ (Fin 7)) M (StandardSphere 7) ∞
  B : Space
  compact : CompactSpace B
  chart : B → W
  standard : ContMDiff B.model 𝓘(ℝ,W) ∞ chart ∧ Topology.IsEmbedding chart ∧
    (∀ x, Function.Injective (mfderiv B.model 𝓘(ℝ,W) chart x)) ∧
    range chart = Metric.closedBall 0 1
  b : Face M B
  fullB : Function.Surjective b.incl
  attach : ∀ x, chart (b.incl x).val = (φ x).val

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
abbrev C4 (X : Type) [TopologicalSpace X] (R : Type) [AddCommGroup R] :=
  ZChain X 4 →ₗ[ℤ] R
variable {R : Type} [AddCommGroup R]
def closed (u : C4 X R) := ∀ w : ZChain X 5, u (boundary ℤ ℤ (TopCat.of X) 4 w) = 0
def exact4 (u : C4 X R) := ∃ v : ZChain X 3 →ₗ[ℤ] R,
  ∀ w, u w = v (boundary ℤ ℤ (TopCat.of X) 3 w)
abbrev push (f : C(X,Y)) : ZChain X 4 →ₗ[ℤ] ZChain Y 4 :=
  ((chainMap ℤ ℤ (TopCat.ofHom f)).f 4).hom
abbrev pull (f : C(X,Y)) (u : C4 Y R) := u.comp (push f)
def Iso4 (f : C(X,Y)) (K : Type) [AddCommGroup K] :=
  (∀ u : C4 Y K, closed u → (exact4 (pull f u) ↔ exact4 u)) ∧
  (∀ v : C4 X K, closed v → ∃ u : C4 Y K, closed u ∧ exact4 (pull f u - v))
def away (D : Set X) (u : C4 X ℤ) :=
  ∀ w : ZChain X 4, supported Dᶜ w → u w = 0

/-- The orientation is given by its integral Thom class. Evaluation on a
relative fibre cycle is one, hence its restriction is primitive. -/
def Thom (E : DiskBundle) (u : C4 E.A ℤ) :=
  closed u ∧ away (range E.zero) u ∧ ∀ x, ∃ w : ZChain Ball 4,
    relCycle {v : Ball | v.val ≠ 0} w ∧ pull (E.fibre x) u w = 1

def cap4 (u : C4 X ℤ) (c : ZChain X 8) : ZChain X 4 :=
  c.sum fun s m => Finsupp.single (back (p:=4) (q:=4) rfl s)
    (m * u (Finsupp.single (front (p:=4) (q:=4) rfl s) 1))
def pairing {K : Type} [CommRing K] (c : ZChain X 8) (u v : C4 X K) : K :=
  c.sum fun s m => (m : K) * (u (Finsupp.single (front (p:=4) (q:=4) rfl s) 1) *
    v (Finsupp.single (back (p:=4) (q:=4) rfl s) 1))
def realify (z : C4 X ℤ) : C4 X ℝ := (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap.comp z

structure Gluing {E : DiskBundle} (d : Attachment E) where
  X : Space
  dim : X.dim = 8
  compact : ClosedSpace X
  j : C(E.A,X)
  k : C(d.B,X)
  left : Embedding E.A X j
  right : Embedding d.B X k
  cover : range j ∪ range k = univ
  seam : ∀ x y, j x = k y ↔ ∃ z, (d.a.incl z).val = x ∧ (d.b.incl z).val = y

/-- The cap identity fixes the ambient orientation relative to the Thom
orientation and the chosen base fundamental cycle. -/
def Invariants {E : DiskBundle} {d : Attachment E} (G : Gluing d)
    (u : C4 E.A ℤ) (s : ZChain Base 4) :=
  let i := G.j.comp E.zero
  Iso4 G.j ℤ ∧ Iso4 i ℤ ∧
  ∃ (c : ZChain G.X 8) (z : C4 G.X ℤ),
    fundamental ∅ c ∧ closed z ∧ away (range i) z ∧
    (∃ v : ZChain E.A 3 →ₗ[ℤ] ℤ,
      (∀ w, supported (range E.zero)ᶜ w → v w = 0) ∧
      ∀ w, (pull G.j z - u) w = v (boundary ℤ ℤ (TopCat.of E.A) 3 w)) ∧
    exact4 (pull i z - pull E.zero u) ∧
    (∃ w : ZChain G.X 5, cap4 z c - push i s = boundary ℤ ℤ (TopCat.of G.X) 4 w) ∧
    (∀ a : C4 G.X ℤ, closed a → ∃! m : ℤ, exact4 (a - m • z)) ∧
    pairing c z z = 1 ∧ closed (realify z) ∧
    (∀ a : C4 G.X ℝ, closed a → ∃! r : ℝ, exact4 (a - r • realify z)) ∧
    ∀ a b : C4 G.X ℝ, closed a → closed b → ∀ r t : ℝ,
      exact4 (a - r • realify z) → exact4 (b - t • realify z) → pairing c a b = r*t

def statement : Prop :=
  ∀ (E : DiskBundle) (d : Attachment E) (s : ZChain Base 4), fundamental ∅ s →
    ∀ u : C4 E.A ℤ, Thom E u → pull E.zero u s = 1 →
    ∃ G : Gluing d, Invariants G u s
end IndexGeometry.TOP08.CapSpec
