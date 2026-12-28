import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BEdgeDifference
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BObLoops
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.HurewiczOne

noncomputable section
namespace JointTopology.Bundles.Loop.Obstruction
open P202.Cellular P202Specs.SingularChains Top03Specs.LocalSingular Difference
set_option backward.isDefEq.respectTransparency false
universe u
variable {X E : Type u} [TopologicalSpace X] [TopologicalSpace E]
  {D : X → Type} [∀ x, TopologicalSpace (D x)] {inc : ∀ x, D x → E}

abbrev δ (L : LocalSystems.integral.{0,u} X) (n : ℕ) :=
  (LocalSystems.coboundary (X := TopCat.of X) L n).toAddMonoidHom

/-- Singular cocycles modulo differences that are singular coboundaries. -/
abbrev H2 (L : LocalSystems.integral.{0,u} X) :=
  (AddMonoidHom.ker (δ L 2)) ⧸
    (AddMonoidHom.range (δ L 1)).comap (AddMonoidHom.ker (δ L 2)).subtype

/-- A cone on the positive circuit, with its vertex at the center. -/
def Filling (a : Simplex (TopCat.of (Disk 2)) 2) : Prop :=
  vertex a 0 = center 2 ∧
  face 0 a = P202Specs.HurewiczOne.pathSimplex (X := TopCat.of (Disk 2)) rim ∧
  face 1 a = face 2 a

variable [CWStructure X]

def evaluate {L : LocalSystems.integral.{0,u} X} (z : AddMonoidHom.ker (δ L 2))
    (c : Cell X 2) (a : Simplex (TopCat.of (Disk 2)) 2) :
    Coeff L (characteristic X 2 c (center 2)) :=
  lifted L ⟦(radius (vertex a 0)).map (characteristic X 2 c).continuous⟧
    (z.val ((simplexEquiv (TopCat.of X) 2).symm ((characteristic X 2 c).comp (simplexEquiv (TopCat.of (Disk 2)) 2 a))))

def Represents {L : LocalSystems.integral.{0,u} X} (w : Cells L 2) (h : H2 L) : Prop :=
  ∃ z : AddMonoidHom.ker (δ L 2), QuotientAddGroup.mk z = h ∧
    (∀ a : Simplex (TopCat.of X) 2, (∀ y, realize a y ∈ skeletonLT X 2) → z.val a = 0) ∧
    ∀ c a, Filling a → evaluate z c a = w c

def ClassResult (inc : ∀ x, D x → E) : Prop :=
  (∃ a, Filling a) ∧ Nonempty (Section inc 1) ∧
  (∀ n (f : C(Disk n,X)), Nonempty (Chart inc f)) ∧
  ∃ (M : Coefficients inc) (h : H2 M.L),
    (∀ s : Section inc 1, ∃ w : Cells M.L 2, (∀ c T, w c = value M s c T) ∧
      ∀ k, Represents w k ↔ k = h) ∧
    (h = 0 ↔ Nonempty (Section inc 2)) ∧
    (h = 0 → ∀ s : Section inc 1, ∃ t, Agree s t ∧ extendsToTwo t)

def sphereType : Prop := ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
  (V : VBundle ℝ X) (m : V.Metric), Simple (UnitFiber V m) → ClassResult (unitInc V m)

def framesType : Prop := ∀ {X : Type u} [TopologicalSpace X] [CWStructure X]
  (V : VBundle ℝ X) (m : V.Metric) (k : ℕ), Simple (FrameFiber V m k) → ClassResult (frameInc V m k)
end JointTopology.Bundles.Loop.Obstruction
