import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS

open ExpandedFA.P1
open scoped Topology

namespace JointAnalysis.AN07.C02_01Spec

def FiniteTests {𝕜 E ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (p : ι → Seminorm 𝕜 E) : Prop :=
  (𝓝 (0 : E)).HasBasis
    (fun sr : Finset ι × (ι → ℝ) => ∀ i ∈ sr.1, 0 < sr.2 i)
    (fun sr => {x : E | ∀ i ∈ sr.1, p i x < sr.2 i})

def Construction : Prop :=
  ∀ (𝕜 E ι : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (p : ι → Seminorm 𝕜 E),
    (∀ x : E, x ≠ 0 → ∃ i, p i x ≠ 0) →
    letI : TopologicalSpace E := (SeminormFamily.moduleFilterBasis p).topology
    LCS 𝕜 E ∧ T2Space E ∧ WithSeminorms p ∧ FiniteTests p ∧ ∀ i, Continuous (p i)

def Converse : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    LCS 𝕜 E →
    let p := fun q : {q : Seminorm 𝕜 E // Continuous q} => q.1
    WithSeminorms p ∧ FiniteTests p ∧ ∀ x : E, x ≠ 0 → ∃ i, p i x ≠ 0

def OpenGauge : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E],
    TVS 𝕜 E → ∀ U : Set E, IsOpen U → U ∈ 𝓝 (0 : E) → AbsolutelyConvex 𝕜 U →
      (∃ p : Seminorm 𝕜 E, (∀ x, p x = gauge U x) ∧ Continuous p) ∧
      U = {x | gauge U x < 1}

def AlgebraicGauge : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (U : Set E),
    AbsolutelyConvex 𝕜 U → Absorbing U →
      Absorbent ℝ U ∧ (∃ p : Seminorm 𝕜 E, ∀ x, p x = gauge U x) ∧
      {x | gauge U x < 1} ⊆ U

end JointAnalysis.AN07.C02_01Spec
