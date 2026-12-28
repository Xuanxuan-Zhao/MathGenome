import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStiefelBoundary
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_3

noncomputable section
namespace JointTopology.Bundles.Stages.FirstGroup
open JointTopology.Homotopy HSphereConn.Spec C1_8.Spec C1_4.Spec P202Specs.Topology
variable {N j : ℕ}

abbrev Frames (N j : ℕ) := V ℝ N (j+1)
abbrev GroupAt (n : ℕ) (x : Frames N j) := HigherPi (n+1) _ x
abbrev FiberGroup (n : ℕ) (x : Frames N j) := HigherPi (n+1) _ (pt drop x)
abbrev inclusion (n : ℕ) (x : Frames N j) : FiberGroup n x →* GroupAt n x :=
  higherInduced n (incl (pt drop x))
abbrev DegreeCoord (n : ℕ) (x : Frames N j) := FiberGroup n x ≃* Multiplicative ℤ
abbrev Character (n : ℕ) (x : Frames N j) := GroupAt n x →* Multiplicative (ZMod 2)

/-- Both orientations are allowed. -/
def Generator (n : ℕ) (x : Frames N j) (a : GroupAt n x) : Prop :=
  ∃ d : DegreeCoord n x, inclusion n x (d.symm (Multiplicative.ofAdd 1)) = a

def rotate (R : Ambient ℝ N ≃ₗᵢ[ℝ] Ambient ℝ N) : C(Frames N j, Frames N j) :=
  ⟨fun x => ⟨fun i => R (x.val i), R.toLinearIsometry.orthonormal_comp_iff.mpr x.property⟩, by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact R.continuous.comp ((continuous_apply i).comp continuous_subtype_val)⟩

/-- i = n+2, k = j+1 and r = N. The fiber is the actual subtype of
frames over the prescribed prefix. Its two integral coordinates differ by sign. -/
def statement : Prop :=
  ∀ N j n : ℕ, N = j + (n+2) →
    ConnectedBelow (n+1) (Frames N j) ∧ BundleAt ℝ N j (n+1) ∧
    (∀ x : Frames N j, Nonempty (DegreeCoord n x) ∧
      Function.Surjective (inclusion n x) ∧
      (∀ d : DegreeCoord n x, ∀ a, inclusion n x a = 1 → Even (d a).toAdd) ∧
      (∀ a b : GroupAt n x, a*b = b*a) ∧
      ∀ a b, Generator n x a → Generator n x b → a = b ∨ a = b⁻¹) ∧
    ∃ l : ∀ x : Frames N j, Character n x,
      (∀ x, ∀ d : DegreeCoord n x, ∀ a,
        (l x (inclusion n x a)).toAdd = ((d a).toAdd : ZMod 2)) ∧
      (∀ x, ∀ m : Character n x, (∀ a, Generator n x a → (m a).toAdd = 1) → m = l x) ∧
      (∀ (x y : Frames N j) (p : Path x y),
        ∃ E : GroupAt n x ≃* GroupAt n y, C1_3.Spec.Absolute p E ∧
          (∀ a, Generator n x a → Generator n y (E a)) ∧ ∀ a, l y (E a) = l x a) ∧
      ∀ (R : Ambient ℝ N ≃ₗᵢ[ℝ] Ambient ℝ N) (x : Frames N j),
        let T := higherInduced n (⟨rotate R,rfl⟩ : PointedMap _ _ x (rotate R x))
        (∀ a, Generator n x a → Generator n (rotate R x) (T a)) ∧
          ∀ a, l (rotate R x) (T a) = l x a

end JointTopology.Bundles.Stages.FirstGroup
