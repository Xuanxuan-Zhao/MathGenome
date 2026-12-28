import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_2

noncomputable section
universe u
open P202Specs.Topology
namespace JointTopology.Homotopy.C1_9.Spec
open HRel.Spec C1_2.Spec

variable {X : Type u} [TopologicalSpace X] {A W : Set X} (h : A ⊆ W) (x : A)

abbrev inW (h : A ⊆ W) (x : A) : W := ⟨x.val, h x.property⟩
abbrev inside (A W : Set X) : Set W := Subtype.val ⁻¹' A
abbrev point (h : A ⊆ W) (x : A) : inside A W := ⟨inW h x, x.property⟩

def extend (n : ℕ) : relativePi n (inside A W) (point h x) → relativePi n A x :=
  induced n ⟨Subtype.val, continuous_subtype_val⟩ (fun _ ha => ha) rfl

def enlarge (n : ℕ) : relativePi n A x → relativePi n W (inW h x) :=
  induced n (ContinuousMap.id X) (fun _ ha => h ha) rfl

/-- The relative degree is n+2. The map q uses the last coordinate as height. -/
def tripleExact : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A W : Set X} (h : A ⊆ W) (x : A) (n : ℕ),
    ∃ q : HigherPi (n+2) W (inW h x) → relativePi (n+1) (inside A W) (point h x),
      includes (n := n+1) (x := point h x) q ∧
      (∀ a, a ∈ Set.range (q ∘ boundary (x := inW h x) (n+1)) ↔
        extend h x (n+1) a = constantClass (n+1) A x) ∧
      (∀ b, b ∈ Set.range (extend h x (n+1)) ↔
        enlarge h x (n+1) b = constantClass (n+1) W (inW h x))

end JointTopology.Homotopy.C1_9.Spec
