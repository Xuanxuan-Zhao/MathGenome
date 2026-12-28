import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HAlgebra
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finset.Sort

noncomputable section
open scoped TensorProduct
namespace JointTopology.Homotopy.HFreeAlgebra
universe u v w
variable (V : ℕ → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]

def Universal : Prop :=
  ∀ (R : Type v) [Ring R] [Algebra ℚ R] (f : ∀ i, V i →ₗ[ℚ] R),
  (∀ i j x y, f i x * f j y = ((-1 : ℚ)^(i*j)) • (f j y * f i x)) →
  ∃! F : Lambda V →ₐ[ℚ] R, ∀ i x, F (generator V i x) = f i x

def Grading : Prop :=
  Nonempty (GradedAlgebra (lambdaGrade V)) ∧
  ∀ i j a b, a ∈ lambdaGrade V i → b ∈ lambdaGrade V j →
    a*b = ((-1 : ℚ)^(i*j)) • (b*a)

def FinitePieces : Prop :=
  Subsingleton (V 0) → (∀ i, FiniteDimensional ℚ (V i)) →
    ∀ n, FiniteDimensional ℚ (lambdaGrade V n)

abbrev E (I : ℕ → Type v) := Σ i : {n : ℕ // Even n}, I i
abbrev O (I : ℕ → Type v) := Σ i : {n : ℕ // Odd n}, I i

def GradedBasis : Prop :=
  ∀ (I : ℕ → Type v) [LinearOrder (O I)] (b : ∀ i, Module.Basis (I i) ℚ (V i)),
    ∃ B : Module.Basis ((E I →₀ ℕ) × Finset (O I)) ℚ (Lambda V),
      ∀ p s, B (p,s) ∈ lambdaGrade V (p.sum (fun a k => a.1.val*k) + ∑ a ∈ s, a.1.val) ∧
      B (p,s) = ((p.toMultiset.toList.map fun a => generator V a.1.val (b _ a.2)).prod *
        ((s.sort (· ≤ ·)).map fun a => generator V a.1.val (b _ a.2)).prod)

def IsDifferential {R : Type w} [Ring R] [Algebra ℚ R]
    (G : ℕ → Submodule ℚ R) (D : R →ₗ[ℚ] R) : Prop :=
  (∀ n a, a ∈ G n → D a ∈ G (n+1)) ∧
  ∀ n a, a ∈ G n → ∀ b, D (a*b) = D a*b + ((-1 : ℚ)^n) • (a*D b)

def Extension : Prop :=
  ∀ (δ : ∀ i, V i →ₗ[ℚ] Lambda V), (∀ i x, δ i x ∈ lambdaGrade V (i+1)) →
    ∃! D : Lambda V →ₗ[ℚ] Lambda V, IsDifferential (lambdaGrade V) D ∧
      (∀ i x, D (generator V i x) = δ i x) ∧
      ((∀ i x, D (δ i x) = 0) → ∀ a, D (D a) = 0)

/-- T has the underlying graded algebra of the relative extension.
Its existing differential (which can be zero) is ignored. -/
def RelativeExtension : Prop :=
  ∀ (A : CDGA.{v}) (T : CDGA.{w}) (l : A →ₐ[ℚ] T) (r : Lambda V →ₐ[ℚ] T),
  (∀ i a, a ∈ A.grade i → l a ∈ T.grade i) →
  (∀ i x, r (generator V i x) ∈ T.grade i) →
  ∀ (e : (A ⊗[ℚ] Lambda V) ≃ₗ[ℚ] T), (∀ a b, e (a ⊗ₜ[ℚ] b) = l a * r b) →
  ∀ (δ : ∀ i, V i →ₗ[ℚ] T), (∀ i x, δ i x ∈ T.grade (i+1)) →
    ∃! D : T →ₗ[ℚ] T, IsDifferential T.grade D ∧
      (∀ a, D (l a) = l (A.d a)) ∧ (∀ i x, D (r (generator V i x)) = δ i x) ∧
      ((∀ i x, D (δ i x) = 0) → ∀ a, D (D a) = 0)
def universalSpec : Prop := ∀ (W : ℕ → Type u) [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)], Universal.{u,v} W
def gradingSpec : Prop := ∀ (W : ℕ → Type u) [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)], Grading.{u} W
def finitePiecesSpec : Prop := ∀ (W : ℕ → Type u) [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)], FinitePieces.{u} W
def gradedBasisSpec : Prop := ∀ (W : ℕ → Type u) [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)], GradedBasis.{u,v} W
def extensionSpec : Prop := ∀ (W : ℕ → Type u) [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)], Extension.{u} W
def relativeExtensionSpec : Prop := ∀ (W : ℕ → Type u) [∀ i, AddCommGroup (W i)] [∀ i, Module ℚ (W i)], RelativeExtension.{u,v,w} W

/-- A realization of the signed tensor algebra on which RelativeExtension applies. -/
def RelativeModel : Prop :=
  ∀ A : CDGA.{v}, ∃ (T : CDGA.{max u v}) (l : A →ₐ[ℚ] T) (r : Lambda V →ₐ[ℚ] T)
    (e : (A ⊗[ℚ] Lambda V) ≃ₗ[ℚ] T),
    (∀ i a, a ∈ A.grade i → l a ∈ T.grade i) ∧
    (∀ i x, r (generator V i x) ∈ T.grade i) ∧
    (∀ a b, e (a ⊗ₜ[ℚ] b) = l a * r b) ∧
    (∀ n, T.grade n = Submodule.span ℚ {z | ∃ i j : ℕ, i+j = n ∧
      ∃ a ∈ A.grade i, ∃ b ∈ lambdaGrade V j, z = e (a ⊗ₜ[ℚ] b)}) ∧
    (∀ i j (a : A) b c (d : Lambda V), b ∈ lambdaGrade V i → c ∈ A.grade j →
      e (a ⊗ₜ[ℚ] b) * e (c ⊗ₜ[ℚ] d) = ((-1 : ℚ)^(i*j)) • e ((a*c) ⊗ₜ[ℚ] (b*d)))

def relativeModelSpec : Prop := ∀ (W : ℕ → Type u) [∀ i, AddCommGroup (W i)]
  [∀ i, Module ℚ (W i)], RelativeModel.{u,v} W
end JointTopology.Homotopy.HFreeAlgebra
