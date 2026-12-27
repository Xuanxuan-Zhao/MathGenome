import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_01

open scoped TensorProduct
noncomputable section
namespace JointAnalysis.AN07.TensorEstimatesSpec
open D03_01Spec

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F]

def costs (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (u : E ⊗[𝕜] F) : Set ℝ :=
  {r | ∃ (n : ℕ) (x : Fin n → E) (y : Fin n → F),
    (∑ i, x i ⊗ₜ[𝕜] y i) = u ∧ (∑ i, p (x i) * q (y i)) = r}

def tests [TopologicalSpace E] [TopologicalSpace F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (u : E ⊗[𝕜] F) : Set ℝ :=
  {r | ∃ φ ∈ dualDisk p, ∃ ψ ∈ dualDisk q, ‖productEvalValue φ ψ u‖ = r}

def costBounds : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (u : E ⊗[𝕜] F),
    (costs p q u).Nonempty ∧ BddBelow (costs p q u)

def testBounds : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (u : E ⊗[𝕜] F),
    0 ∈ tests p q u ∧ ∀ a ∈ tests p q u, ∀ b ∈ costs p q u, a ≤ b

def projectiveSeminorm : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F),
    ∃ S : Seminorm 𝕜 (E ⊗[𝕜] F), ∀ u, S u = projectiveValue p q u

def projectiveMono : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (p' : Seminorm 𝕜 E) (q' : Seminorm 𝕜 F),
    p ≤ p' → q ≤ q' → ∀ u, projectiveValue p q u ≤ projectiveValue p' q' u

def injectiveSeminorm : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F),
    ∃ S : Seminorm 𝕜 (E ⊗[𝕜] F), ∀ u, S u = injectiveValue p q u

def injectiveMono : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (p' : Seminorm 𝕜 E) (q' : Seminorm 𝕜 F),
    p ≤ p' → q ≤ q' → ∀ u, injectiveValue p q u ≤ injectiveValue p' q' u

def injective_le_projective : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (u : E ⊗[𝕜] F),
    injectiveValue p q u ≤ projectiveValue p q u

def cross : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
    [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F),
    Continuous p → Continuous q → ∀ x y,
    injectiveValue p q (x ⊗ₜ[𝕜] y) = p x * q y ∧
    projectiveValue p q (x ⊗ₜ[𝕜] y) = p x * q y

end JointAnalysis.AN07.TensorEstimatesSpec
