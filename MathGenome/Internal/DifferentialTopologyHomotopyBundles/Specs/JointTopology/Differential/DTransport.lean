import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace JointTopology.Transport
open Set
open scoped ContDiff RealInnerProductSpace
noncomputable section
universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

def comm (P Q : E →L[ℝ] E) (v : E) := Q (P v) - P (Q v)

def Solves (P : ℝ → E →L[ℝ] E) (J : Set ℝ) (e : ℝ → E) : Prop :=
  ∀ t ∈ J, HasDerivWithinAt e (comm (P t) (deriv P t) (e t)) J t

def overlapType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : ℝ → E →L[ℝ] E) (I J : Set ℝ), OrdConnected I → OrdConnected J →
    (∀ t ∈ I ∩ J, DifferentiableAt ℝ P t ∧
      ∀ v w, ⟪P t v, w⟫ = ⟪v, P t w⟫) →
    ∀ e f, Solves P I e → Solves P J f → ∀ s ∈ I ∩ J, e s = f s →
    EqOn e f (I ∩ J)

def Frame {k : ℕ} (K : Submodule ℝ E) (b : Fin k → E) : Prop :=
  Orthonormal ℝ b ∧ Submodule.span ℝ (range b) = K

/-- Smooth subbundles in orthogonal projector coordinates. The smooth
extension need only agree on D, including any boundary faces. -/
def radialType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (D U : Set X), Convex ℝ D → IsOpen U → D ⊆ U →
    ∀ (K : X → Submodule ℝ E) (P : X → E →L[ℝ] E),
    ContDiffOn ℝ ∞ P U → (∀ x ∈ D, P x = (K x).starProjection) →
    ∀ (k : ℕ), (∀ x ∈ D, Module.finrank ℝ (K x) = k) →
    ∀ c ∈ D, ∀ b : Fin k → E, Frame (K c) b →
    ∃ e : ℝ → X → Fin k → E,
      (∀ i, ∃ V : Set (ℝ × X), IsOpen V ∧ Icc (0:ℝ) 1 ×ˢ D ⊆ V ∧
        ContDiffOn ℝ ∞ (fun q : ℝ × X => e q.1 q.2 i) V) ∧
      ∀ x ∈ D, let r := fun t : ℝ => c + t • (x - c)
      e 0 x = b ∧ (∀ i, Solves (P ∘ r) (Icc 0 1) (fun t => e t x i)) ∧
      ∀ t ∈ Icc (0:ℝ) 1, Frame (K (r t)) (e t x)

/-- Orthogonal representatives of the actual quotient inside any
ambient subspace, with the quotient map as inverse. -/
def liftType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : Submodule ℝ E),
    ∃ L : (E ⧸ T) ≃ₗ[ℝ] ↥(Tᗮ), (∀ v, (L (T.mkQ v)).val = v - T.starProjection v) ∧
      ∀ w, T.mkQ (L w).val = w


/-- Passage from smooth local orthonormal bases to the neighborhood
projection data used by radial, with a frame at any chosen center. -/
def projectionType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (D : Set X) (K : X → Submodule ℝ E) (k : ℕ),
    (∀ x ∈ D, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ b : Fin k → X → E, (∀ i, ContDiffOn ℝ ∞ (b i) V) ∧
      ∀ y ∈ V ∩ D, ∃ B : OrthonormalBasis (Fin k) ℝ (K y), ∀ i, (B i).val = b i y) →
    (∃ U : Set X, IsOpen U ∧ D ⊆ U ∧ ∃ P : X → E →L[ℝ] E,
      ContDiffOn ℝ ∞ P U ∧ ∀ x ∈ D, P x = (K x).starProjection) ∧
    ∀ c ∈ D, Module.finrank ℝ (K c) = k ∧ ∃ b : Fin k → E, Frame (K c) b
/-- Arbitrary smooth local bases of a Euclidean subbundle suffice.
Only the columns extend locally, with the basis condition imposed on D. -/
def projectionOfBasisType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (D : Set X) (K : X → Submodule ℝ E) (k : ℕ),
    (∀ x ∈ D, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ b : Fin k → X → E, (∀ i, ContDiffOn ℝ ∞ (b i) V) ∧
      ∀ y ∈ V ∩ D, ∃ B : Module.Basis (Fin k) ℝ (K y), ∀ i, (B i).val = b i y) →
    (∃ U : Set X, IsOpen U ∧ D ⊆ U ∧ ∃ P : X → E →L[ℝ] E,
      ContDiffOn ℝ ∞ P U ∧ ∀ x ∈ D, P x = (K x).starProjection) ∧
    ∀ c ∈ D, Module.finrank ℝ (K c) = k ∧ ∃ b : Fin k → E, Frame (K c) b

end
end JointTopology.Transport
