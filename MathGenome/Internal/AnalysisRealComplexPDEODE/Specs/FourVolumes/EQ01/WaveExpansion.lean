import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Eigen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
namespace FourVolumes.EQ01.WaveExpansion.Spec
open Spatial.Spec Modes.Spec Filter Set
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

set_option backward.isDefEq.respectTransparency false
variable {𝕜 : Type} [RCLike 𝕜]

def q (r : ℝ) (a b : 𝕜) (t : ℝ) : 𝕜 :=
  Real.cos (t*r) • a + (Real.sin (t*r) / r) • b

def p (r : ℝ) (a b : 𝕜) (t : ℝ) : 𝕜 :=
  (-(Real.sin (t*r) * r)) • a + Real.cos (t*r) • b

/-- The integrated weak equation, with the time integrals taken before
pairing with the spatial test. The two minus signs cancel. -/
def Tests {V H G : Type} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [NormedSpace ℝ G]
    (i : V →L[𝕜] H) (A : V →L[𝕜] G) (T : {t : ℝ // 0 < t})
    (w : ℝ → V) (v : ℝ → H) (z : V) : Prop :=
  ∀ η, Time.IsTimeTest T η →
    inner 𝕜 (i z) (∫ t, ((deriv η t : ℝ) : 𝕜) • v t) =
    inner 𝕜 (A z) (∫ t, (η t : 𝕜) • A (w t))

def WaveExpansion : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Domain (d + 1)}
    {e : ℕ → H10 𝕜 Ω} {ev : ℕ → ℝ}, IsDirichletBasis Ω e ev →
    ∀ (T : {t : ℝ // 0 < t}) (a : H10 𝕜 Ω) (b : Lp 𝕜 Ω 2),
    let i := P201.hZeroUnderlying (𝕜 := 𝕜) Ω
    let A := GradientNorm.Spec.gradMap 𝕜 Ω
    let I := Icc 0 T.val
    let S := (P102.U4.smoothSobolevSubmodule 𝕜 Ω 1 2).comap
      (P201Specs.hToW 𝕜 Ω 1).toLinearMap
    let Q := fun j => q (Real.sqrt (ev j)) (coefficient e (i a) j) (coefficient e b j)
    let P := fun j => p (Real.sqrt (ev j)) (coefficient e (i a) j) (coefficient e b j)
    ∃ (w : ℝ → H10 𝕜 Ω) (v : ℝ → Lp 𝕜 Ω 2),
      TendstoUniformlyOn (fun m t => ∑ j ∈ Finset.range m, Q j t • e j) w atTop I ∧
      TendstoUniformlyOn (fun m t => A (∑ j ∈ Finset.range m, Q j t • e j))
        (A ∘ w) atTop I ∧
      TendstoUniformlyOn (fun m t => ∑ j ∈ Finset.range m, P j t • i (e j)) v atTop I ∧
      ContinuousOn w I ∧ ContinuousOn v I ∧
      (∀ t ∈ I, HasDerivWithinAt (i ∘ w) (v t) I t) ∧
      w 0 = a ∧ v 0 = b ∧ (∀ z, Tests (𝕜 := 𝕜) (V := H10 𝕜 Ω) i A T w v z) ∧
      ∀ (u : ℝ → H10 𝕜 Ω) (y : ℝ → Lp 𝕜 Ω 2),
        ContinuousOn u I → ContinuousOn y I →
        (∀ t ∈ I, HasDerivWithinAt (i ∘ u) (y t) I t) →
        u 0 = a → y 0 = b →
        (∀ z : H10 𝕜 Ω, z.val ∈ S → Tests (𝕜 := 𝕜) (V := H10 𝕜 Ω) i A T u y z) →
        EqOn u w I ∧ EqOn y v I

end FourVolumes.EQ01.WaveExpansion.Spec
