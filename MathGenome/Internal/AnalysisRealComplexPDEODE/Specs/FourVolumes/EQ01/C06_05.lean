import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_04

noncomputable section
namespace FourVolumes.EQ01.C06_05
open Triple.Spec Forms.Spec Filter
open scoped Topology
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

variable {𝕜 V H : Type} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

def WeakLimit {T : {t : ℝ // 0 < t}} (p : ℕ → EnergyPair 𝕜 V T)
    (q : EnergyPair 𝕜 V T) : Prop :=
  ∃ r : ℕ → ℕ, StrictMono r ∧
    (∀ L : MeasureTheory.Lp V 2 (Time.timeMeasure T) →L[𝕜] 𝕜,
      Tendsto (fun n => L (p (r n)).ofLp.1) atTop (𝓝 (L q.ofLp.1))) ∧
    ∀ L : MeasureTheory.Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T) →L[𝕜] 𝕜,
      Tendsto (fun n => L (p (r n)).ofLp.2) atTop (𝓝 (L q.ofLp.2))

def Limits (i : HilbertTriple 𝕜 V H) (b : ℕ → V) : Prop :=
  letI := NormedSpace.restrictScalars ℝ 𝕜 V
  letI : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  ∀ (T : {t : ℝ // 0 < t}) (M α ω : ℝ) (a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜),
    MeasurableFamily T a M → ShiftedCoercive i T a ω α →
    ∀ (f : MeasureTheory.Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T)) (g : H),
    ∃ p : ℕ → EnergyPair 𝕜 V T,
      (∀ m, ∃ u, GalerkinPath.Solution i (fun j : Fin m => b j.val) T a f g u ∧
        (∀ᵐ t ∂Time.timeMeasure T, (p m).ofLp.1 t = u t ∧
          (p m).ofLp.2 t = J i (deriv u t))) ∧
      (∃ q, WeakLimit p q) ∧
      ∀ q, WeakLimit p q → IsEnergySolution i T (action a M) f g q

open Spatial.Spec GradientNorm.Spec
def statement : Prop :=
  ∀ {d : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Domain (d + 1)),
    (Ω : Set (Space (d + 1))).Nonempty → P201.IsBoundedLipschitzOpen Ω →
    ∃ _hc : CompleteSpace (GradientSpace 𝕜 Ω),
    ∃ (i : HilbertTriple 𝕜 (GradientSpace 𝕜 Ω) (Lp 𝕜 Ω 2))
      (E : H10 𝕜 Ω ≃L[𝕜] GradientSpace 𝕜 Ω),
      (∀ u, (E u).val = P201.hGradient u.val) ∧
      (∀ u, i.val (E u) = P201.hZeroUnderlying Ω u) ∧
      ∀ e ev, Modes.Spec.IsDirichletBasis (𝕜 := 𝕜) Ω e ev → Limits i (E ∘ e)
end FourVolumes.EQ01.C06_05
