import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.SeminormNullQuotient
import Mathlib.Topology.Algebra.Group.Basic

open ExpandedFA.P1.SeminormNullQuotient ExpandedFA.P1.C01Norm

namespace JointAnalysis.AN07.NullQuotient

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- A separate type so the quotient topology on the algebraic quotient
does not supply the topology used for the norm completion. -/
def V (p : Seminorm 𝕜 E) := Space p

instance (p : Seminorm 𝕜 E) : AddCommGroup (V p) :=
  inferInstanceAs (AddCommGroup (Space p))

instance (p : Seminorm 𝕜 E) : Module 𝕜 (V p) :=
  inferInstanceAs (Module 𝕜 (Space p))

def proj (p : Seminorm 𝕜 E) : E →ₗ[𝕜] V p := quotientMap p

namespace Spec

def Realization (p : Seminorm 𝕜 E) : Prop :=
  ∃ s : Seminorm 𝕜 (V p), ∃ hd : ∀ z, s z = 0 → z = 0,
    letI := normedGroup s hd
    (∃ n : NormedSpace 𝕜 (V p), n.toModule = (inferInstance : Module 𝕜 (V p))) ∧
    Function.Surjective (proj p) ∧ LinearMap.ker (proj p) = nullSubspace p ∧
    (∀ x : E, ‖proj p x‖ = p x) ∧
    (∀ [TopologicalSpace E] [IsTopologicalAddGroup E],
      Continuous p → Continuous (proj p))

def ExistsNormedCopy : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E), Realization p

end Spec
end JointAnalysis.AN07.NullQuotient
