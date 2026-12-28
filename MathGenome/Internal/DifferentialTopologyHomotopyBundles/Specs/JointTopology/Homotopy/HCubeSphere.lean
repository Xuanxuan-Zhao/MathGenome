import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW

noncomputable section
universe u
namespace JointTopology.Homotopy.HCubeSphere.Spec
open P202Specs.Topology Topology Set
open scoped unitInterval OnePoint

def disk : Prop :=
  ∀ n : ℕ, ∃ d : UnitCube n ≃ₜ P202.Cellular.Disk n,
    ∀ t, (d t).val ∈ P202.Cellular.Sphere n ↔ t ∈ CubeBoundary n

/-- Orient the punctured sphere by the chart inverse to a ↦ e (↑a),
with the standard coordinates in Fin order. The quotient identifies this
parametrization with increasing coordinates in the same order on the cube. -/
def oriented : Prop :=
  ∀ r : ℕ, ∃ (e : OnePoint (Fin (r+1) → ℝ) ≃ₜ C1_1.Spec.Sphere (r+1))
    (j : ℝ ≃o Ioo (0 : I) 1)
    (q : C(UnitCube (r+1), C1_1.Spec.Sphere (r+1))),
    IsQuotientMap q ∧
    (∀ t, q t = e ∞ ↔ t ∈ CubeBoundary (r+1)) ∧
    (∀ s t, q s = q t → s = t ∨ q s = e ∞) ∧
    (∀ a : Fin (r+1) → ℝ, q (fun i => (j (a i)).val) = e (↑a)) ∧
    IsQuotientMap (fun z : I × UnitCube (r+1) => (z.1, q z.2))

/-- Pullback represents every class and identifies exactly based homotopic maps. -/
def descent : Prop :=
  ∀ (r : ℕ) (p : C1_1.Spec.Sphere (r+1))
    (q : C(UnitCube (r+1), C1_1.Spec.Sphere (r+1))),
    IsQuotientMap q →
    (∀ t, q t = p ↔ t ∈ CubeBoundary (r+1)) →
    (∀ s t, q s = q t → s = t ∨ q s = p) →
    ∀ (X : Type u) [TopologicalSpace X] (x : X),
      ∃ F : PointedMap _ X p x → CubeMap (r+1) x,
        (∀ f, (F f).val = f.map.comp q) ∧ Function.Surjective F ∧
        Function.Surjective (fun f => cubeClass (F f)) ∧
        ∀ f g, (cubeClass (F f) = cubeClass (F g) ↔ Nonempty (f.BasedHomotopy g)) ∧
          (Nonempty (CubeHomotopy (F f) (F g)) ↔ Nonempty (f.BasedHomotopy g))

end JointTopology.Homotopy.HCubeSphere.Spec
