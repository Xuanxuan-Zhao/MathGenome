import Mathlib.Analysis.InnerProductSpace.Orthonormal

open scoped InnerProductSpace
open Filter Topology

namespace JointAnalysis.AN07.C01_11.Spec
universe u v w

def Bessel : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) (I : Type w) [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (e : I → E), Orthonormal 𝕜 e → ∀ x : E,
    Set.Countable {i | ⟪e i, x⟫_𝕜 ≠ 0} ∧
    sSup (Set.range (fun J : Finset I => ∑ i ∈ J, ‖⟪e i, x⟫_𝕜‖ ^ 2)) ≤ ‖x‖ ^ 2

def ExistsMaximal : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H],
    ∃ (I : Type v) (e : I → H), Orthonormal 𝕜 e ∧
      ∀ S : Set H, Set.range e ⊆ S →
        Orthonormal 𝕜 (Subtype.val : S → H) → S = Set.range e

def Expansion : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) (I : Type w) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (e : I → H), Orthonormal 𝕜 e →
    (∀ S : Set H, Set.range e ⊆ S →
      Orthonormal 𝕜 (Subtype.val : S → H) → S = Set.range e) →
    (Submodule.span 𝕜 (Set.range e)).topologicalClosure = ⊤ ∧
    ∀ x : H, Tendsto (fun J : Finset I => ∑ i ∈ J, ⟪e i, x⟫_𝕜 • e i) atTop (𝓝 x) ∧
      sSup (Set.range (fun J : Finset I => ∑ i ∈ J, ‖⟪e i, x⟫_𝕜‖ ^ 2)) = ‖x‖ ^ 2

end JointAnalysis.AN07.C01_11.Spec
