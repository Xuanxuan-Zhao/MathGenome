import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACCurves
import Mathlib.Analysis.InnerProductSpace.Calculus

open Set
open scoped NNReal Topology RealInnerProductSpace
namespace FourVolumes.EQ02.ACRuleTypes
universe u v w

def lipschitzComp : Prop :=
  ∀ {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {a b : ℝ} {x : ℝ → X} {g : X → Y} {K : ℝ≥0},
    AbsolutelyContinuousOnInterval x a b → LipschitzOnWith K g (x '' uIcc a b) →
    AbsolutelyContinuousOnInterval (g ∘ x) a b

def normAC : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] {a b : ℝ} {x : ℝ → E},
    AbsolutelyContinuousOnInterval x a b →
    AbsolutelyContinuousOnInterval (fun t => ‖x t‖) a b

def smoothComp : Prop :=
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} {x : ℝ → E} {g : E → F},
    AbsolutelyContinuousOnInterval x a b → (∀ t ∈ uIcc a b, ContDiffAt ℝ 1 g (x t)) →
    AbsolutelyContinuousOnInterval (g ∘ x) a b

def chainRule : Prop :=
  ∀ {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set ℝ} {t : ℝ}
    {x : ℝ → E} {dx : E} {g : E → F} {D : E →L[ℝ] F},
    HasDerivWithinAt x dx s t → HasFDerivAt g D (x t) →
    HasDerivWithinAt (g ∘ x) (D dx) s t

def bilinearAC : Prop :=
  ∀ {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {a b : ℝ} {x : ℝ → E} {y : ℝ → F},
    AbsolutelyContinuousOnInterval x a b → AbsolutelyContinuousOnInterval y a b →
    AbsolutelyContinuousOnInterval (fun t => B (x t) (y t)) a b

def bilinearRule : Prop :=
  ∀ {E : Type u} {F : Type v} {G : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (B : E →L[ℝ] F →L[ℝ] G)
    {s : Set ℝ} {t : ℝ} {x : ℝ → E} {y : ℝ → F} {dx : E} {dy : F},
    HasDerivWithinAt x dx s t → HasDerivWithinAt y dy s t →
    HasDerivWithinAt (fun r => B (x r) (y r)) (B dx (y t) + B (x t) dy) s t

def normBound : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {t : ℝ} {x : ℝ → E} {dx : E} {d : ℝ},
    (𝓝[s \ {t}] t).NeBot → HasDerivWithinAt x dx s t →
    HasDerivWithinAt (fun r => ‖x r‖) d s t → |d| ≤ ‖dx‖

def zeroAtMin : Prop :=
  ∀ {t d : ℝ} {x : ℝ → ℝ}, (∀ᶠ r in 𝓝 t, 0 ≤ x r) → x t = 0 →
    HasDerivAt x d t → d = 0

def normRule : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : Set ℝ} {t : ℝ} {x : ℝ → E} {dx : E},
    HasDerivWithinAt x dx s t → x t ≠ 0 →
    HasDerivWithinAt (fun r => ‖x r‖) (⟪x t, dx⟫ / ‖x t‖) s t

end FourVolumes.EQ02.ACRuleTypes
