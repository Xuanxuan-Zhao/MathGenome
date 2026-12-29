import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.GalerkinPath
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.ModeExistence

noncomputable section
namespace FourVolumes.EQ01.C06_04
open Forms.Spec Triple.Spec GradientNorm.Spec Spatial.Spec Set
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

def Systems {𝕜 V H : Type} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (e : ℕ → V) : Prop :=
  letI := NormedSpace.restrictScalars ℝ 𝕜 V
  letI : IsScalarTower ℝ 𝕜 V := IsScalarTower.restrictScalars ℝ 𝕜 V
  ∀ (T : {t : ℝ // 0 < t}) (M α ω : ℝ) (a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜),
    MeasurableFamily T a M → ShiftedCoercive i T a ω α →
    ∃ C : ℝ, 0 < C ∧ ∀ (f : MeasureTheory.Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T))
      (g : H) (m : ℕ), ∃ (u : ℝ → V) (p : energySpace i T),
      GalerkinPath.Solution i (fun j : Fin m => e j.val) T a f g u ∧
      (∀ v, GalerkinPath.Solution i (fun j : Fin m => e j.val) T a f g v →
        EqOn v u (Icc 0 T.val)) ∧
      (∀ᵐ t ∂Time.timeMeasure T, p.val.ofLp.1 t = u t ∧
        p.val.ofLp.2 t = J i (deriv u t)) ∧
      sSup ((fun t => ‖i.val (u t)‖ ^ 2) '' Icc 0 T.val) +
        ‖p.val.ofLp.1‖ ^ 2 + ‖p.val.ofLp.2‖ ^ 2 ≤ C * (‖g‖ ^ 2 + ‖f‖ ^ 2)

def statement : Prop :=
  ModeExistence.Spec.exists_dirichlet_basis ∧
  ∀ {d : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Domain (d + 1)),
    (Ω : Set (Space (d + 1))).Nonempty → P201.IsBoundedLipschitzOpen Ω →
    ∃ _hc : CompleteSpace (GradientSpace 𝕜 Ω),
    ∃ (i : HilbertTriple 𝕜 (GradientSpace 𝕜 Ω) (Lp 𝕜 Ω 2))
      (E : H10 𝕜 Ω ≃L[𝕜] GradientSpace 𝕜 Ω),
      (∀ u, (E u).val = P201.hGradient u.val) ∧
      (∀ u, i.val (E u) = P201.hZeroUnderlying Ω u) ∧
      ∀ e ev, Modes.Spec.IsDirichletBasis (𝕜 := 𝕜) Ω e ev → Systems i (E ∘ e)

end FourVolumes.EQ01.C06_04
