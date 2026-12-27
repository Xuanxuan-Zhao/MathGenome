import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.RotundDefinitions
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.SmoothnessDefinitions

/-! AN08-C02-01. Characterizations of the shared MathGenome moduli on the
domains of Definition 2.1, including the zero-space conventions. -/
namespace JointAnalysis.AN08.Moduli.Spec
open ExpandedFA.P1 Filter
open scoped Topology
universe u v

def deltaType := RotundDefinitions.Spec.ModulusType.{u,v}
noncomputable def deltaValue : deltaType.{u,v} := RotundDefinitions.Spec.ModulusValue

def rhoType := SmoothnessDefinitions.Spec.ModulusType.{u,v}
noncomputable def rhoValue : rhoType.{u,v} := SmoothnessDefinitions.Spec.ModulusValue

def UniformlyConvexType := C14UniformConvexity.Spec.UniformlyConvexType.{u,v}
noncomputable def UniformlyConvexValue : UniformlyConvexType.{u,v} := C14UniformConvexity.Spec.UniformlyConvexValue

def UniformlySmoothType := SmoothnessDefinitions.Spec.UniformlySmoothType.{u,v}
noncomputable def UniformlySmoothValue : UniformlySmoothType.{u,v} := SmoothnessDefinitions.Spec.UniformlySmoothValue

def convexity_ball : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Nontrivial E] (ε : ℝ), 0 ≤ ε → ε ≤ 2 →
    RotundDefinitions.Spec.ModulusValue 𝕜 E ε =
      sInf {d : ℝ | ∃ x y : E, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ ε ≤ ‖x - y‖ ∧
        d = 1 - ‖(2 : 𝕜)⁻¹ • (x + y)‖}

def smoothness_ball : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Nontrivial E] (t : ℝ), 0 ≤ t →
    SmoothnessDefinitions.Spec.ModulusValue 𝕜 E t =
      sSup {r : ℝ | ∃ x y : E, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
        r = (‖x + (t : 𝕜) • y‖ + ‖x - (t : 𝕜) • y‖) / 2 - 1}

def convexity_pos : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E], C14UniformConvexity.Spec.UniformlyConvexValue 𝕜 E ↔
    ∀ ε : ℝ, 0 < ε → ε ≤ 2 → 0 < RotundDefinitions.Spec.ModulusValue 𝕜 E ε

def native_convexity_pos : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E], UniformConvexSpace E ↔
    ∀ ε : ℝ, 0 < ε → ε ≤ 2 → 0 < RotundDefinitions.Spec.ModulusValue 𝕜 E ε

def smoothness_limit : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E], SmoothnessDefinitions.Spec.UniformlySmoothValue 𝕜 E ↔
    Tendsto (fun t : ℝ => SmoothnessDefinitions.Spec.ModulusValue 𝕜 E t / t)
      (𝓝[>] 0) (𝓝 0)

def zero_space : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Subsingleton E],
    C14UniformConvexity.Spec.UniformlyConvexValue 𝕜 E ∧
    SmoothnessDefinitions.Spec.UniformlySmoothValue 𝕜 E ∧
    ∀ t : ℝ, SmoothnessDefinitions.Spec.ModulusValue 𝕜 E t = 0

end JointAnalysis.AN08.Moduli.Spec
