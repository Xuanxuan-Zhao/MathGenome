import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Eigen
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace FourVolumes.EQ01.HeatExpansion.Spec
open Spatial.Spec Modes.Spec Triple.Spec GradientNorm.Spec Time Filter
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Domain (d + 1)}

def partialHeat (e : ℕ → H10 𝕜 Ω) (ev : ℕ → ℝ) (g : Lp 𝕜 Ω 2)
    (m : ℕ) (t : ℝ) : H10 𝕜 Ω :=
  ∑ j ∈ Finset.range m, Real.exp (-ev j * t) • (coefficient e g j • e j)

def stiffness (𝕜 : Type) [RCLike 𝕜] (Ω : Domain (d + 1)) :
    Forms.Spec.Form 𝕜 (H10 𝕜 Ω) (H10 𝕜 Ω) :=
  (((innerSL 𝕜).comp (gradMap 𝕜 Ω)).flip).comp (gradMap 𝕜 Ω)


section
variable {V H : Type} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (i : HilbertTriple 𝕜 V H) (A : Forms.Spec.Form 𝕜 V V) (tests : Set V)
  (T : {t : ℝ // 0 < t})

def Interior (x : MeasureTheory.Lp V 2 (timeMeasure T)) : Prop :=
  ∀ η, IsTimeTest T η → ∀ v ∈ tests,
    (∫ t, deriv η t • J i (x t) ∂timeMeasure T) v =
    (∫ t, η t • A (x t) ∂timeMeasure T) v

def Conclusion (g : H) (sums : ℕ → ℝ → V) (c : H → ℕ → 𝕜) (ev : ℕ → ℝ) : Prop :=
  ∃ (p : EnergyPair 𝕜 V T) (r : ℝ → H),
    IsRepresentative i T p.ofLp.1 r ∧ r 0 = g ∧
    TendstoUniformlyOn (fun m t => i.val (sums m t)) r atTop (Set.Icc 0 T.val) ∧
    (∃ s : ℕ → MeasureTheory.Lp V 2 (timeMeasure T),
      (∀ m, ∀ᵐ t ∂timeMeasure T, s m t = sums m t) ∧
      Tendsto s atTop (nhds p.ofLp.1)) ∧
    Interior i A tests T p.ofLp.1 ∧
    IsEnergySolution i T (fun _ => A) (fun _ => 0) g p ∧
    ∀ (x : MeasureTheory.Lp V 2 (timeMeasure T)) (u : ℝ → H),
      IsRepresentative i T x u → u 0 = g → Interior i A tests T x →
      (∀ j η, IsTimeTest T η →
        (∫ t, deriv η t • c (u t) j ∂timeMeasure T) =
        ∫ t, η t • ((ev j : 𝕜) * c (u t) j) ∂timeMeasure T) ∧
      Set.EqOn u r (Set.Icc 0 T.val) ∧ x = p.ofLp.1
end

def HeatSeries : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Domain (d + 1)}
    {e : ℕ → H10 𝕜 Ω} {ev : ℕ → ℝ}, IsDirichletBasis Ω e ev →
    ∀ (g : Lp 𝕜 Ω 2) (T : {t : ℝ // 0 < t}),
    ∃ i : HilbertTriple 𝕜 (H10 𝕜 Ω) (Lp 𝕜 Ω 2),
      i.val = P201.hZeroUnderlying Ω ∧
      Conclusion i (stiffness 𝕜 Ω)
        {v | P201.hToW 𝕜 Ω 1 v.val ∈ P102.U4.smoothSobolevSubmodule 𝕜 Ω 1 2}
        T g (partialHeat e ev g) (coefficient e) ev

end FourVolumes.EQ01.HeatExpansion.Spec
