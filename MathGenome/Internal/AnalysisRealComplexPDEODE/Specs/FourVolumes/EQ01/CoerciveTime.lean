import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_06
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space

namespace FourVolumes.EQ01.CoerciveTime
open MeasureTheory Triple.Spec Forms.Spec Set Filter
universe a b c
variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t})
local notation "μ" => Time.timeMeasure T
local notation "I" => Icc (0 : ℝ) T.val
local notation "X" => Lp V 2 μ
local notation "P" => WithLp 2 ((X) × H)

def Represents [NormedSpace ℝ V] (p : P) (φ : ℝ → V) : Prop :=
  ContDiffOn ℝ 1 φ I ∧ φ T.val = 0 ∧ p.ofLp.1 =ᵐ[μ] φ ∧ p.ofLp.2 = i.val (φ 0)

def Construction [NormedSpace ℝ V] (A : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜)
    (α : ℝ) (f : Lp (Antidual 𝕜 V) 2 μ) (g : H) : Prop :=
  ∃ (W : Submodule 𝕜 (P)) (e : W →ₗ[𝕜] (X))
    (E : W →ₗ⋆[𝕜] ((X) →L[𝕜] 𝕜)) (l : Antidual 𝕜 W),
    (∀ p, p ∈ W ↔ ∃ φ, Represents i T p φ) ∧
    Function.Injective e ∧
    (∀ w : W, e w = w.val.ofLp.1 ∧ ‖e w‖ ≤ ‖w‖ ∧
      ‖w‖ ^ 2 = ‖e w‖ ^ 2 + ‖w.val.ofLp.2‖ ^ 2) ∧
    (∀ (w : W) φ, Represents i T w.val φ →
      (∀ u, E w u = ∫ t, -(J i (u t) (derivWithin φ I t)) + A t (u t) (φ t) ∂μ) ∧
      l w = (∫ t, f t (φ t) ∂μ) + j i g (φ 0)) ∧
    (∀ w, α * ‖e w‖ ^ 2 + ‖w.val.ofLp.2‖ ^ 2 / 2 ≤ RCLike.re (E w (e w)) ∧
      min α (1/2) * ‖w‖ ^ 2 ≤ ‖E w (e w)‖) ∧
    ∃ u, ∀ w, E w u = l w

def statement : Prop :=
  ∀ {𝕜 : Type a} {V : Type b} {H : Type c} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t})
    (A : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (M α : ℝ),
    MeasurableFamily T A M → ShiftedCoercive i T A 0 α →
    ∀ (f : Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T)) (g : H),
    letI := NormedSpace.restrictScalars ℝ 𝕜 V
    Construction i T A α f g ∧ ∃ u, C02_06.solution i T A f g u M
end FourVolumes.EQ01.CoerciveTime
