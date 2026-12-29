import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02.Escape
universe u
variable {E : Type u}

def AcrossRight (U : Set (ℝ × E)) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : ℝ → E → E) (I : Set ℝ) (x : ℝ → E) (b : ℝ) : Prop :=
  ∃ J z, ClassicalSolution U f J z ∧ ExtendsCurve I x J z ∧ ∃ t ∈ J, b < t

def AcrossLeft (U : Set (ℝ × E)) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : ℝ → E → E) (I : Set ℝ) (x : ℝ → E) (b : ℝ) : Prop :=
  ∃ J z, ClassicalSolution U f J z ∧ ExtendsCurve I x J z ∧ ∃ t ∈ J, t < b

namespace Types

def reverseTime : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E},
    ClassicalSolution U f I x →
    ClassicalSolution ((fun p : ℝ × E => (-p.1, p.2)) ⁻¹' U)
      (fun t y => -f (-t) y) ((fun t => -t) ⁻¹' I) (fun t => x (-t))

def testRight : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {b : ℝ},
    IsOpen U → ContinuousOn (Function.uncurry f) U → ClassicalSolution U f I x →
    IsLUB I b → (AcrossRight U f I x b ↔
      ∃ (y : E) (t : ℕ → ℝ), (b,y) ∈ U ∧ StrictMono t ∧ (∀ n, t n ∈ I ∧ t n < b) ∧
        Tendsto (fun n => (t n, x (t n))) atTop (𝓝 (b,y)))

def escapeRight : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {b : ℝ},
    IsOpen U → ContinuousOn (Function.uncurry f) U → ClassicalSolution U f I x →
    IsLUB I b → ¬ AcrossRight U f I x b →
    ∀ K : Set (ℝ × E), IsCompact K → K ⊆ U → ∀ᶠ t in 𝓝[<] b, (t,x t) ∉ K

def divergeRight : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {b : ℝ},
    ContinuousOn (Function.uncurry f) univ → ClassicalSolution univ f I x →
    IsLUB I b → ¬ AcrossRight univ f I x b →
    Tendsto (fun t => ‖x t‖) (𝓝[<] b) atTop

def testLeft : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {b : ℝ},
    IsOpen U → ContinuousOn (Function.uncurry f) U → ClassicalSolution U f I x →
    IsGLB I b → (AcrossLeft U f I x b ↔
      ∃ (y : E) (t : ℕ → ℝ), (b,y) ∈ U ∧ StrictAnti t ∧ (∀ n, t n ∈ I ∧ t n > b) ∧
        Tendsto (fun n => (t n, x (t n))) atTop (𝓝 (b,y)))

def escapeLeft : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {b : ℝ},
    IsOpen U → ContinuousOn (Function.uncurry f) U → ClassicalSolution U f I x →
    IsGLB I b → ¬ AcrossLeft U f I x b →
    ∀ K : Set (ℝ × E), IsCompact K → K ⊆ U → ∀ᶠ t in 𝓝[>] b, (t,x t) ∉ K

def divergeLeft : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E} {b : ℝ},
    ContinuousOn (Function.uncurry f) univ → ClassicalSolution univ f I x →
    IsGLB I b → ¬ AcrossLeft univ f I x b →
    Tendsto (fun t => ‖x t‖) (𝓝[>] b) atTop

def boundedExample : Prop :=
  let U := {p : ℝ × ℝ | |p.2| < 1}
  let f := fun _ _ : ℝ => (1 : ℝ)
  IsOpen U ∧ ContinuousOn (Function.uncurry f) U ∧
  ClassicalIVP U f (Ioo (-1) 1) id 0 0 ∧ MaximalClassicalSolution U f (Ioo (-1) 1) id ∧
  IsLUB (Ioo (-1 : ℝ) 1) 1 ∧ Tendsto (id : ℝ → ℝ) (𝓝[<] 1) (𝓝 1)

end Types
end FourVolumes.EQ02.Escape
