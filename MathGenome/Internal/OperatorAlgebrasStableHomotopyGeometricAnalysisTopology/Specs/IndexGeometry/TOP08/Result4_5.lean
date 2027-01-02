import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DualCells
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Metrizable.ContinuousMap

noncomputable section
namespace IndexGeometry.TOP08.Marking
open GEO12 NormalMapSpec PDSpec ContinuousMap unitInterval

/-- The compact-open homotopy fibre of precomposition over the identity. -/
abbrev Choices {M X : Type} [TopologicalSpace M] [TopologicalSpace X] (f : C(M,X)) :=
  {p : C(X,M) × C(I,C(M,M)) // p.2 0 = p.1.comp f ∧ p.2 1 = .id M}

def contraction : Prop :=
  ∀ (M X : Manifold), Closed M → Closed X → ∀ e : M ≃ₕ X,
    ContractibleSpace (Choices e.toFun)

structure Base (n : ℕ) where
  m : Manifold
  dim : m.dim = n
  closed : GEO12.Closed m
  connected : ConnectedSpace m
  z : Absolute (space m) n
  generator : ∃ c : cycles (X := space m) ∅ n,
    cls c = z ∧ DualCells.fundamental ∅ c.val

variable {n : ℕ}

structure Mark (X : Base n) where
  src : Base n
  f : C(src.m,X.m)
  equiv : ∃ e : src.m ≃ₕ X.m, e.toFun = f
  degree : degreeOne (X := space src.m) (Y := space X.m) (TopCat.ofHom f) src.z X.z

variable {X : Base n}
abbrev Data (X : Base n) := ClosedMap (space X.m) n X.z
abbrev Classes (X : Base n) := PairClasses (X := space X.m) ∅ n X.z

def represents (a : Mark X) (r : Data X) : Prop :=
  r.rep.M = a.src.m ∧ HEq r.rep.f a.f ∧
    (bd r.rep.M = ∅) ∧ HEq r.rep.z a.src.z

def related (a b : Mark X) : Prop :=
  ∃ d : b.src.m ≃ₜ a.src.m, Smooth b.src.m a.src.m d ∧ Smooth a.src.m b.src.m d.symm ∧
    degreeOne (X := space b.src.m) (Y := space a.src.m)
      (TopCat.ofHom (⟨d,d.continuous⟩ : C(b.src.m,a.src.m))) b.src.z a.src.z ∧
    Homotopic (a.f.comp (⟨d,d.continuous⟩ : C(b.src.m,a.src.m))) b.f

def normalInvariant : Prop :=
  ∀ (n : ℕ) (X : Base n), ∃ N : Mark X → Classes X,
    (∀ a : Mark X, ∃ r, represents a r) ∧
    (∀ a r, represents a r → Quotient.mk (bordismSetoid
      (@PairBordism n (space X.m) ∅ X.z)) r = N a) ∧
    ∀ a b, related a b → N a = N b
end IndexGeometry.TOP08.Marking
