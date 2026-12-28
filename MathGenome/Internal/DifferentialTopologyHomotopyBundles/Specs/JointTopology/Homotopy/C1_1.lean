import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi
import Mathlib.Topology.Compactification.OnePoint.Sphere

noncomputable section
universe u v w
namespace JointTopology.Homotopy.C1_1.Spec
open P202Specs.Topology Topology

def representatives : Prop :=
  (∀ (r : ℕ) (X : Type u) [TopologicalSpace X] (x : X),
    Function.Surjective (cubeClass : CubeMap (r + 1) x → HPi.Spec.positivePi r X x)) ∧
  ExpectedHigher.classEquality.{u}

def operations : Prop :=
  ExpectedHigher.groupConvention.{u} ∧
  (∀ (r : ℕ) (X : Type u) [TopologicalSpace X] (x : X)
    (a b : HPi.Spec.positivePi (r + 1) X x), a * b = b * a)

def maps : Prop :=
  ExpectedHigher.inducedFormula.{u,v} ∧ ExpectedHigher.functoriality.{u,v,w} ∧
  ExpectedHigher.basedHomotopy.{u,v}

def lowDegrees : Prop :=
  ExpectedHigher.piOneFormula.{u} ∧ ExpectedHigher.components.{u,v}

abbrev Sphere (n : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The quotient presentation and the resulting bijection on homotopy classes,
expressed by surjectivity and the exact equality criterion for representatives. -/
def spheres : Prop :=
  ∀ r : ℕ, ∃ (p : Sphere (r + 1)) (q : C(UnitCube (r + 1), Sphere (r + 1))),
    IsQuotientMap q ∧
    (∀ t, q t = p ↔ t ∈ CubeBoundary (r + 1)) ∧
    (∀ s t, q s = q t → s = t ∨ q s = p) ∧
    ∀ (X : Type u) [TopologicalSpace X] (x : X),
      ∃ F : PointedMap _ X p x → HPi.Spec.positivePi r X x,
        (∀ f, ∃ a : CubeMap (r + 1) x, a.val = f.map.comp q ∧ F f = cubeClass a) ∧
        Function.Surjective F ∧
        ∀ f g, F f = F g ↔ Nonempty (f.BasedHomotopy g)

end JointTopology.Homotopy.C1_1.Spec
