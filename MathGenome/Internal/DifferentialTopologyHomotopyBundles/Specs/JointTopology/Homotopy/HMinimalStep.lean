import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_11

noncomputable section
namespace JointTopology.Homotopy.PL.Step
universe u v

variable {B : CDGA.{u}} {A : CDGA.{v}}

def Exact (T : CDGA) (x : T) : Prop := ∃ y, T.d y = x

/-- Trivial kernel on homogeneous cohomology classes. -/
def Inj (f : CDGA.Hom B A) (i : ℕ) : Prop :=
  ∀ x ∈ B.grade i, B.d x = 0 → Exact A (f.toAlgHom x) → Exact B x

/-- Every homogeneous cycle is represented modulo boundaries. -/
def Onto (f : CDGA.Hom B A) (i : ℕ) : Prop :=
  ∀ a ∈ A.grade i, A.d a = 0 →
    ∃ x ∈ B.grade i, B.d x = 0 ∧ Exact A (a - f.toAlgHom x)

def PartialModel (M : Minimal B) (f : CDGA.Hom B A) (n : ℕ) : Prop :=
  (∀ i, FiniteDimensional ℚ (M.V i)) ∧
  (∀ i, n ≤ i → Subsingleton (M.V i)) ∧
  (∀ i, i ≤ n → Inj f i) ∧ ∀ i, i < n → Onto f i

def stepSpec : Prop :=
  ∀ {A : CDGA.{v}} {B : CDGA.{u}} (M : Minimal B) (f : CDGA.Hom B A) (n : ℕ),
    2 ≤ n → (∀ i, FiniteDimensional ℚ (A.cohomologyGrade i)) →
    PartialModel M f n →
    ∃ (C : CDGA.{u}) (N : Minimal C) (g : CDGA.Hom C A) (j : CDGA.Hom B C),
      PartialModel N g (n+1) ∧ Function.Injective j.toAlgHom ∧
      (∀ b, g.toAlgHom (j.toAlgHom b) = f.toAlgHom b) ∧
      ∀ i, i < n → ∃ e : M.V i ≃ₗ[ℚ] N.V i, ∀ x,
        j.toAlgHom (M.e (generator M.V i x)) = N.e (generator N.V i (e x))

end JointTopology.Homotopy.PL.Step
