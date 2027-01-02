import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_1
import Mathlib.AlgebraicTopology.SingularHomology.Basic

noncomputable section
namespace IndexGeometry.TOP08.StructureSetSpec
open CategoryTheory AlgebraicTopology Geometry

abbrev H (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

/-- For connected closed manifolds an orientation is a choice of integral
fundamental class, i.e. a generator of infinite cyclic top homology. -/
structure Oriented (n : ℕ) where
  space : Space
  dimension : space.dim = n
  closed : ClosedSpace space
  connected : ConnectedSpace space
  fundamental : (H n).obj (TopCat.of space)
  generator : Function.Bijective (fun k : ℤ => k • fundamental)

structure Target where
  n : ℕ
  large : 5 ≤ n
  manifold : Oriented n

def positive {n : ℕ} (M N : Oriented n) (f : C(M.space,N.space)) : Prop :=
  (H n).map (TopCat.ofHom f) M.fundamental = N.fundamental

def compatibleSimple (M N : Space) (f : C(M,N)) : Prop :=
  ∃ (P : SimpleSpec.SmoothPair M ∅) (Q : SimpleSpec.SmoothPair N ∅),
    SimpleSpec.smoothSimple P Q f

structure Marking (X : Target) where
  source : Oriented X.n
  f : C(source.space,X.manifold.space)
  oriented : positive source X.manifold f
  simple : compatibleSimple source.space X.manifold.space f

def underlying {M N : Space} (u : Diffeo M N) : C(M,N) := ⟨u,u.continuous⟩

def related {X : Target} (a b : Marking X) : Prop :=
  ∃ u : Diffeo a.source.space b.source.space,
    positive a.source b.source (underlying u) ∧
    (b.f.comp (underlying u)).Homotopic a.f

def classes (X : Target) := Quot (related (X := X))

def project {X : Target} (a : Marking X) : classes X := Quot.mk _ a

def identitySimple (X : Target) :=
  compatibleSimple X.manifold.space X.manifold.space (ContinuousMap.id _)

theorem idPositive {n : ℕ} (M : Oriented n) : positive M M (ContinuousMap.id _) := by
  change (H n).map (𝟙 (TopCat.of M.space)) M.fundamental = _
  rw [(H n).map_id]
  rfl

def point (X : Target) (h : identitySimple X) : classes X :=
  project ⟨X.manifold, ContinuousMap.id _, idPositive _, h⟩

abbrev MarkingType := Target → Type 1
def markingValue : MarkingType := Marking
abbrev RelationType := ∀ {X : Target}, Marking X → Marking X → Prop
abbrev ClassesType := Target → Type 1
abbrev ProjectType := ∀ {X : Target}, Marking X → classes X
abbrev PointType := ∀ X : Target, identitySimple X → classes X
def hasIdentity : Prop := ∀ X : Target, identitySimple X
def equality : Prop := ∀ {X : Target} (a b : Marking X), project a = project b ↔ related a b

end IndexGeometry.TOP08.StructureSetSpec
