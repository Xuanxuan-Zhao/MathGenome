import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS

/-! AN07-D01-01 (paper.tex 4790–4812). As for Bounded, these predicates
express the tests themselves. The ambient hypotheses in applications are
[T2Space E] and ExpandedFA.P1.LCS 𝕜 E. -/

open ExpandedFA.P1
open scoped Pointwise Topology

namespace JointAnalysis.AN07

section
variable (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]

def IsBarrel (A : Set E) : Prop :=
  IsClosed A ∧ AbsolutelyConvex 𝕜 A ∧ Absorbing A

def IsBornivorous (A : Set E) : Prop :=
  AbsolutelyConvex 𝕜 A ∧ ∀ B : Set E, Bounded B → ∃ t : ℝ, 0 < t ∧ B ⊆ t • A

variable (E)

def IsBarrelled : Prop :=
  ∀ A : Set E, IsBarrel 𝕜 A → A ∈ 𝓝 (0 : E)

def IsBornological : Prop :=
  ∀ A : Set E, IsBornivorous 𝕜 A → A ∈ 𝓝 (0 : E)

def IsInfrabarrelled : Prop :=
  ∀ A : Set E, IsBarrel 𝕜 A → IsBornivorous 𝕜 A → A ∈ 𝓝 (0 : E)

def IsSemiMontel : Prop :=
  ∀ B : Set E, IsClosed B → Bounded B → IsCompact B

def IsMontel : Prop :=
  IsBarrelled 𝕜 E ∧ IsSemiMontel E
end

namespace D01_01Spec

def setType := ∀ (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E], Set E → Prop

def spaceType := ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E]
  [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E], Prop

def compactnessType := ∀ (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E], Prop

def barrel : setType := fun 𝕜 {_} _ _ _ _ _ _ A =>
  IsClosed A ∧ AbsolutelyConvex 𝕜 A ∧ Absorbing A

def bornivorous : setType := fun 𝕜 {E} _ _ _ _ _ _ A =>
  AbsolutelyConvex 𝕜 A ∧ ∀ B : Set E, Bounded B → ∃ t : ℝ, 0 < t ∧ B ⊆ t • A

def barrelled : spaceType := fun 𝕜 E _ _ _ _ _ _ =>
  ∀ A : Set E, barrel 𝕜 A → A ∈ 𝓝 (0 : E)

def bornological : spaceType := fun 𝕜 E _ _ _ _ _ _ =>
  ∀ A : Set E, bornivorous 𝕜 A → A ∈ 𝓝 (0 : E)

def infrabarrelled : spaceType := fun 𝕜 E _ _ _ _ _ _ =>
  ∀ A : Set E, barrel 𝕜 A → bornivorous 𝕜 A → A ∈ 𝓝 (0 : E)

def semiMontel : compactnessType := fun E _ _ _ =>
  ∀ B : Set E, IsClosed B → Bounded B → IsCompact B

def montel : spaceType := fun 𝕜 E _ _ _ _ _ _ =>
  barrelled 𝕜 E ∧ semiMontel E

end D01_01Spec
end JointAnalysis.AN07
