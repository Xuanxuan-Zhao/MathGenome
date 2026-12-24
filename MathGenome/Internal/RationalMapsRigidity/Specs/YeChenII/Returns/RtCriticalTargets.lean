import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.Lag
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section

open Filter Set
open scoped Topology

namespace YeChenII.RtCriticalTargetsSpec

open DiskSpec (sphereFinite)
open RatdefsSpec (Rat ratIterate)
open LagSpec (affineLagChart affineLagReturn)
open DegreeDefsSpec (criticalSet)

/-- The critical-image assertion in the first part of the proof of Lemma 10.1.
The finite values and the relative error estimate are required on each
compact set at sufficiently late indices. -/
def criticalTargets_type : Prop :=
  ∀ {ι : Type*} {d : ℕ} (l : Filter ι) (f : Rat d)
    (y s : ι → ℂ) (hs : ∀ n, s n ≠ 0) (p : ι → ℕ)
    (ε : ι → ℝ) (v : ℂ) (m : ι → ℂ → ℂ),
    LagSpec.AffineLagHypotheses f s p →
    (∀ᶠ n in l, 0 < ε n) →
    Tendsto ε l (𝓝 0) →
    ‖v‖ = 1 →
    (∀ K : Set ℂ, IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in l,
      ∀ z ∈ K,
        affineLagReturn f (affineLagChart (y n) (s n) (hs n)) (p n)
          (sphereFinite z) = sphereFinite (m n z) ∧
        ‖m n z - z - (ε n : ℂ) * v * Complex.exp z‖ ≤ δ * ε n) →
    ∀ j : ℤ, ∀ᶠ n in l,
      ∃ c ∈ criticalSet univ f.val, ∃ t : ℕ, 1 ≤ t ∧
        t ≤ p n * ⌊2 / ε n⌋₊ ∧
        ratIterate f t c ∈
          (fun z : ℂ => sphereFinite (y n + s n * z)) ''
            Metric.ball
              (Complex.I * (((2 * (j : ℝ) + 1) * Real.pi - v.arg : ℝ) : ℂ))
              (1 / 10 : ℝ)

end YeChenII.RtCriticalTargetsSpec
