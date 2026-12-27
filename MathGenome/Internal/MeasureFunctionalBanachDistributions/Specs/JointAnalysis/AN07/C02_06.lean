import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.QuotientSeminorm
import Mathlib.LinearAlgebra.Prod

namespace JointAnalysis.AN07.C02_06Spec

variable (𝕜 : Type*) [RCLike 𝕜]

def diagonal : Submodule 𝕜 (𝕜 × 𝕜) where
  carrier := {z | z.1 = z.2}
  zero_mem' := rfl
  add_mem' := fun h k => congrArg₂ (fun a b : 𝕜 => a + b) h k
  smul_mem' := fun a _ h => congrArg (a • ·) h

noncomputable def p : Seminorm 𝕜 (𝕜 × 𝕜) :=
  (normSeminorm 𝕜 𝕜).comp (LinearMap.fst 𝕜 𝕜 𝕜)

noncomputable def q : Seminorm 𝕜 (𝕜 × 𝕜) :=
  (normSeminorm 𝕜 𝕜).comp (LinearMap.snd 𝕜 𝕜 𝕜)

open QuotientSeminormSpec

def DiagonalExample : Prop :=
  ∀ {K : Type*} [RCLike K] (x y : K),
    quotientValue (diagonal K) (p K) ((diagonal K).mkQ (x,y)) = 0 ∧
    quotientValue (diagonal K) (q K) ((diagonal K).mkQ (x,y)) = 0 ∧
    quotientValue (diagonal K) (p K ⊔ q K) ((diagonal K).mkQ (x,y)) = ‖x - y‖ / 2

end JointAnalysis.AN07.C02_06Spec
