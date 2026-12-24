import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.Lag
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

noncomputable section

open Filter Set
open scoped Topology

namespace YeChenII.GenExpSpec

open DiskSpec (sphereFinite)
open RatdefsSpec (Rat)
open LagSpec

/-- Lemma 10.1. A sequence of affine returns with no proper joins on fixed
closed disks cannot have a unit exponential as its first-order displacement. -/
def genExp_type : Prop :=
  ∀ {ι : Type*} {d : ℕ} (l : Filter ι) [NeBot l] (f : Rat d)
    (y s : ι → ℂ) (hs : ∀ n, s n ≠ 0) (p : ι → ℕ)
    (ε : ι → ℝ) (v : ℂ) (m : ι → ℂ → ℂ),
    AffineLagHypotheses f s p →
    NoProperJoinsOnDisks l f (fun _ => univ)
      (fun n z => sphereFinite (y n + s n * z)) p →
    (∀ᶠ n in l, 0 < ε n) →
    Tendsto ε l (𝓝 0) →
    ‖v‖ = 1 →
    (∀ K : Set ℂ, IsCompact K → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in l,
      ∀ z ∈ K,
        affineLagReturn f (affineLagChart (y n) (s n) (hs n)) (p n)
          (sphereFinite z) = sphereFinite (m n z) ∧
        ‖m n z - z - (ε n : ℂ) * v * Complex.exp z‖ ≤ δ * ε n) →
    False

end YeChenII.GenExpSpec
