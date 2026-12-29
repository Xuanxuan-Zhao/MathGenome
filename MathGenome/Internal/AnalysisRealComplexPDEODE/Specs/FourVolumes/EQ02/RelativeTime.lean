import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02.RelativeTime
universe u
namespace Types

def freeze : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E}
    (hT : SolutionInterval T) (ho : RelativelyOpenDomain T U)
    (hf : ContinuousOn (Function.uncurry f) U),
    ∃ (r : ℝ → ℝ) (V : Set (ℝ × E)), Continuous r ∧ EqOn r id T ∧
      (∀ a, IsLeast T a → ∀ t ≤ a, r t = a) ∧
      (∀ a, IsGreatest T a → ∀ t ≥ a, r t = a) ∧
      IsOpen V ∧ TimeRestriction T V = U ∧
      (∀ p ∈ V, (r p.1, p.2) ∈ U) ∧
      ContinuousOn (fun p : ℝ × E => f (r p.1) p.2) V ∧
      (LocalStateLipschitzOnTime T U f →
       LocalStateLipschitzOnTime univ V (fun t => f (r t)))

def localExistence : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E} {s : ℝ} {ξ : E}
    (hT : SolutionInterval T) (ho : RelativelyOpenDomain T U)
    (hf : ContinuousOn (Function.uncurry f) U) (hs : (s, ξ) ∈ U),
    ∃ I ∈ 𝓝[T] s, ∃ x, ClassicalIVP U f I x s ξ

def relativelyOpen : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E}
    (hT : SolutionInterval T) (ho : RelativelyOpenDomain T U)
    (hf : ContinuousOn (Function.uncurry f) U) (hm : MaximalClassicalSolution U f I x),
    ∀ t ∈ I, I ∈ 𝓝[T] t

def maximalExtension : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E}
    (hT : SolutionInterval T) (ho : RelativelyOpenDomain T U)
    (hf : ContinuousOn (Function.uncurry f) U) (hx : ClassicalSolution U f I x),
    ∃ J y, MaximalClassicalSolution U f J y ∧ ExtendsCurve I x J y ∧
      ∀ t ∈ J, J ∈ 𝓝[T] t

def escapeRight : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {b : ℝ}
    (hT : SolutionInterval T) (ho : RelativelyOpenDomain T U)
    (hf : ContinuousOn (Function.uncurry f) U) (hm : MaximalClassicalSolution U f I x) (hb : IsLUB I b) (ht : b ∈ interior T)
    {K : Set (ℝ × E)} (hk : IsCompact K) (hs : K ⊆ U),
    ∀ᶠ t in 𝓝[<] b, (t, x t) ∉ K

def continueRight : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {b : ℝ}
    (hT : SolutionInterval T) (ho : RelativelyOpenDomain T U)
    (hf : ContinuousOn (Function.uncurry f) U) (hx : ClassicalSolution U f I x) (hb : IsLUB I b) (ht : b ∈ T)
    {K : Set (ℝ × E)} (hk : IsCompact K) (hs : K ⊆ U)
    (hr : ∃ᶠ t in 𝓝[<] b, (t, x t) ∈ K),
    ∃ J y, ClassicalSolution U f J y ∧ ExtendsCurve I x J y ∧ b ∈ J ∧ J ∈ 𝓝[T] b

def escapeLeft : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {b : ℝ}
    (hT : SolutionInterval T) (ho : RelativelyOpenDomain T U)
    (hf : ContinuousOn (Function.uncurry f) U) (hm : MaximalClassicalSolution U f I x) (hb : IsGLB I b) (ht : b ∈ interior T)
    {K : Set (ℝ × E)} (hk : IsCompact K) (hs : K ⊆ U),
    ∀ᶠ t in 𝓝[>] b, (t, x t) ∉ K

def continueLeft : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set ℝ} {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {b : ℝ}
    (hT : SolutionInterval T) (ho : RelativelyOpenDomain T U)
    (hf : ContinuousOn (Function.uncurry f) U) (hx : ClassicalSolution U f I x) (hb : IsGLB I b) (ht : b ∈ T)
    {K : Set (ℝ × E)} (hk : IsCompact K) (hs : K ⊆ U)
    (hr : ∃ᶠ t in 𝓝[>] b, (t, x t) ∈ K),
    ∃ J y, ClassicalSolution U f J y ∧ ExtendsCurve I x J y ∧ b ∈ J ∧ J ∈ 𝓝[T] b

end Types
end FourVolumes.EQ02.RelativeTime
