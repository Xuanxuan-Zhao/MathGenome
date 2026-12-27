import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorEstimates

open scoped TensorProduct
noncomputable section
namespace JointAnalysis.AN07.TensorTopologySpec
open D03_01Spec

/-- The tag true denotes π and false denotes ε. -/
def Copy (_ : Bool) (X : Type*) := X

instance (b : Bool) (X : Type*) [AddCommGroup X] : AddCommGroup (Copy b X) :=
  inferInstanceAs (AddCommGroup X)
instance (b : Bool) (X K : Type*) [AddCommGroup X] [Semiring K] [Module K X] :
    Module K (Copy b X) := inferInstanceAs (Module K X)

section
variable (b : Bool) (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F]

abbrev Space := Copy b (E ⊗[𝕜] F)

variable [TopologicalSpace E] [TopologicalSpace F]

abbrev Pair := {p : Seminorm 𝕜 E // Continuous p} × {q : Seminorm 𝕜 F // Continuous q}

def value (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) : E ⊗[𝕜] F → ℝ :=
  if b then projectiveValue p q else injectiveValue p q

instance topology : TopologicalSpace (Space b 𝕜 E F) :=
  TopologicalSpace.generateFrom {U | finiteTestOpen (value b 𝕜 E F) U}

def generates : Prop :=
  (∀ U : Set (Space b 𝕜 E F), IsOpen U ↔ finiteTestOpen (value b 𝕜 E F) U) ∧
  (∃ S : Pair 𝕜 E F → Seminorm 𝕜 (Space b 𝕜 E F),
    (∀ i u, S i u = value b 𝕜 E F i.1.val i.2.val u) ∧ WithSeminorms S) ∧
  IsTopologicalAddGroup (Space b 𝕜 E F) ∧ ContinuousSMul 𝕜 (Space b 𝕜 E F) ∧
  ∀ [Module ℝ (Space b 𝕜 E F)] [IsScalarTower ℝ 𝕜 (Space b 𝕜 E F)],
    LocallyConvexSpace ℝ (Space b 𝕜 E F)
end

def familyTopology : Prop :=
  ∀ (b : Bool) (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F],
    generates b 𝕜 E F

def normTopology : Prop :=
  ∀ (b : Bool) (𝕜 E F : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F],
    ∃ S : Seminorm 𝕜 (Space b 𝕜 E F),
      (∀ u, S u = value b 𝕜 E F (normSeminorm 𝕜 E) (normSeminorm 𝕜 F) u) ∧
      WithSeminorms (fun _ : Unit => S)
end JointAnalysis.AN07.TensorTopologySpec
