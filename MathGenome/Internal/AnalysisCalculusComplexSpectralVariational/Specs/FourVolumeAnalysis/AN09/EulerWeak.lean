import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.EulerLimit
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_04
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Filter Topology MeasureTheory Set
namespace Specs.FourVolumeAnalysis.AN09
universe u

def euler_weakType : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {B : Set (H × H)}, MaximalMonotone B → ∀ {x a : H}, (x,a) ∈ B →
    ∀ {b : ℝ}, 0 < b → ∀ (p : ℕ → ℕ → ℝ) (N : ℕ → ℕ),
    (∀ n, EulerPartition (p n) (N n) b) →
    Tendsto (fun n => eulerMesh (p n) (N n)) atTop (𝓝 0) →
    let μ := volume.restrict (Ioc (0:ℝ) b)
    ∃ (u : ℝ → H) (z v : ℕ → ℝ → H) (U : Lp H 2 μ) (Z V : ℕ → Lp H 2 μ),
      ContinuousOn u (Icc 0 b) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ q k, EulerPartition q k b → eulerMesh q k < δ → ∀ t ∈ Icc (0:ℝ) b,
          ‖eulerStep B x q k t - u t‖ < ε) ∧
      (∀ n, z n 0 = x ∧ v n 0 = a) ∧
      (∀ n i, i < N n → ∀ t ∈ Ioc (p n i) (p n (i+1)),
        z n t = eulerValue B x (p n) (i+1) ∧
        eulerValue B x (p n) i = z n t + (p n (i+1) - p n i) • v n t) ∧
      (∀ n, ∀ t ∈ Icc (0:ℝ) b, (z n t,v n t) ∈ B ∧ ‖v n t‖ ≤ ‖a‖) ∧
      U =ᵐ[μ] u ∧ (∀ n, Z n =ᵐ[μ] z n) ∧ (∀ n, V n =ᵐ[μ] v n) ∧
      Tendsto Z atTop (𝓝 U) ∧
      ∃ (φ : ℕ → ℕ) (w : Lp H 2 μ), StrictMono φ ∧
        (∀ g : Lp H 2 μ, Tendsto (fun n => inner ℝ g (V (φ n))) atTop (𝓝 (inner ℝ g w))) ∧
        ∀ t ∈ Icc (0:ℝ) b, u t = x - ∫ s in Ioc 0 t, w s

end Specs.FourVolumeAnalysis.AN09
