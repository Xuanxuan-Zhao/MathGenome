import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_5

open scoped unitInterval
universe u v
namespace JointTopology.Homotopy.HPrism.Spec

abbrev Cube (m : ℕ) := Fin m → I
abbrev Prism (m : ℕ) := Cube m × I

/-- Ordinary products and subspaces of these finite cubes are metrizable,
so their topologies already agree with compact generation. -/
def faces (m : ℕ) : Set (Prism m) :=
  {z | z.2 = 0 ∨ ∃ i, z.1 i = 0 ∨ z.1 i = 1}

def prismHomeomorphType : Prop :=
  ∀ m : ℕ, ∃ e : Prism m ≃ₜ Prism m, ∀ z, e z ∈ faces m ↔ z.2 = 0

def prismRetractionType : Prop :=
  ∀ m : ℕ, ∃ r : C(Prism m, ↥(faces m)), ∀ z : faces m, r z.val = z

def relativeDiskLiftType : Prop :=
  ∀ {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
    [HCG.Spec.Generated E] [HCG.Spec.Generated B] (p : C(E,B)),
    C1_5.Spec.IsSerreFibration p →
    ∀ (m : ℕ) (h : C(Prism m,B)) (g : C(↥(faces m),E)),
      (∀ z, p (g z) = h z.val) →
      ∃ H : C(Prism m,E), (∀ z : faces m, H z.val = g z) ∧ ∀ z, p (H z) = h z

end JointTopology.Homotopy.HPrism.Spec
