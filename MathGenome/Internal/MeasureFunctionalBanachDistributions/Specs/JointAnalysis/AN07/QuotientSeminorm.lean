import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.RCLike.Basic

namespace JointAnalysis.AN07.QuotientSeminormSpec

universe u v

def quotientType := ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (M : Submodule 𝕜 E), Seminorm 𝕜 E → Seminorm 𝕜 (E ⧸ M)

/-- Use only the pseudometric supplied by p, independently of any ambient topology. -/
noncomputable def quotientValue {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (M : Submodule 𝕜 E) (p : Seminorm 𝕜 E) : Seminorm 𝕜 (E ⧸ M) :=
  letI := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  letI : NormedSpace 𝕜 E := { norm_smul_le := fun a x => (map_smul_eq_mul p a x).le }
  normSeminorm 𝕜 (E ⧸ M)

def Representative : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (M : Submodule 𝕜 E) (p : Seminorm 𝕜 E) (x : E),
    quotientValue M p (M.mkQ x) = sInf ((fun m => p (x + m)) '' (M : Set E))

def Independent : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (M : Submodule 𝕜 E) (p : Seminorm 𝕜 E) {x y : E}, M.mkQ x = M.mkQ y →
    sInf ((fun m => p (x + m)) '' (M : Set E)) =
    sInf ((fun m => p (y + m)) '' (M : Set E))

def Homogeneous : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (M : Submodule 𝕜 E) (p : Seminorm 𝕜 E) (a : 𝕜) (z : E ⧸ M),
    quotientValue M p (a • z) = ‖a‖ * quotientValue M p z

def Triangle : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (M : Submodule 𝕜 E) (p : Seminorm 𝕜 E) (z w : E ⧸ M),
    quotientValue M p (z + w) ≤ quotientValue M p z + quotientValue M p w

def ImageBall : Prop :=
  ∀ {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (M : Submodule 𝕜 E) (p : Seminorm 𝕜 E) (r : ℝ),
    M.mkQ '' {x | p x < r} = {z | quotientValue M p z < r}

end JointAnalysis.AN07.QuotientSeminormSpec
