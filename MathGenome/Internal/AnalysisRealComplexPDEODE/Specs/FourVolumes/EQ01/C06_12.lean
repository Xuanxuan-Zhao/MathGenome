import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.VolterraLocal

noncomputable section
open ExpandedFA ExpandedFA.Semigroups MeasureTheory Set Filter Topology
open scoped NNReal
namespace FourVolumes.EQ01.Continuation
open VolterraLocal

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]

def conv (R : ℝ → Y →L[𝕜] X) (F : X → Y) (u : ℝ → X) (t : ℝ) :=
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  ∫ s in (0 : ℝ)..t, R (t-s) (F (u s))

def Mild (S : C0Semigroup 𝕜 X) (R : ℝ → Y →L[𝕜] X) (F : X → Y)
    (x : X) (u : ℝ → X) (D : Set ℝ) : Prop :=
  ContinuousOn u D ∧ ∀ t ∈ D, u t = S.operators t.toNNReal x + conv R F u t

def Lifetime (D : Set ℝ) : Prop :=
  D = Ici 0 ∨ ∃ T : ℝ, 0 < T ∧ D = Ico 0 T

def join (u v : ℝ → X) (a t : ℝ) := if t ≤ a then u t else v (t-a)

namespace Expected

def restart : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {S : C0Semigroup 𝕜 X} {R : ℝ → Y →L[𝕜] X} {F : X → Y} {c γ : ℝ},
    Data S R F c γ → ∀ {x : X} {u : ℝ → X} {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    Mild S R F x u (Icc 0 (a+b)) →
    Mild S R F (u a) (fun t => u (a+t)) (Icc 0 b)

def glue : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {S : C0Semigroup 𝕜 X} {R : ℝ → Y →L[𝕜] X} {F : X → Y} {c γ : ℝ},
    Data S R F c γ → ∀ {x : X} {u v : ℝ → X} {a b : ℝ}, 0 ≤ a → 0 ≤ b →
    Mild S R F x u (Icc 0 a) → Mild S R F (u a) v (Icc 0 b) →
    Mild S R F x (join u v a) (Icc 0 (a+b))

def unique : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {S : C0Semigroup 𝕜 X} {R : ℝ → Y →L[𝕜] X} {F : X → Y} {c γ : ℝ},
    Data S R F c γ → ∀ {x : X} {u v : ℝ → X} {a : ℝ}, 0 ≤ a →
    Mild S R F x u (Icc 0 a) → Mild S R F x v (Icc 0 a) → EqOn u v (Icc 0 a)

def maximal : Prop :=
  ∀ {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {S : C0Semigroup 𝕜 X} {R : ℝ → Y →L[𝕜] X} {F : X → Y} {c γ : ℝ},
    Data S R F c γ → ∀ x : X, ∃ (D : Set ℝ) (u : ℝ → X), Lifetime D ∧ Mild S R F x u D ∧
    (∀ (E : Set ℝ) (v : ℝ → X), Lifetime E → Mild S R F x v E → E ⊆ D ∧ EqOn v u E) ∧
    ∀ T : ℝ, 0 < T → D = Ico 0 T → Tendsto (fun t => ‖u t‖) (𝓝[<] T) atTop
end Expected
end FourVolumes.EQ01.Continuation
