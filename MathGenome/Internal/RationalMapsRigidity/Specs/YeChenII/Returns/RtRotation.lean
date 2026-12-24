import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtIsometries
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

open Filter Set

noncomputable section

namespace YeChenII.RtRotationSpec

open LimitSpec (FreeUltrafilter freeFilter TendstoLocallyUniformlyOn)
open RtTwoSpec (fixedReturnFilter)
open RtIsometriesSpec (NearestReturnData NearestReturnHypotheses)

def rotationTimes (A : NearestReturnData) (C : ℝ) (n : ℕ) : Set ℕ :=
  {a | a ≤ A.h n ∧ ‖A.prefix n a 0‖ ≤ C}

/-- The bounded returns under the hypothesis of a nontranslation limit at the
minimizing time. The length of the progression and its rotation may be
selected along a free ultrafilter. -/
def rtRotation_type : Prop :=
  ∀ (A : NearestReturnData) (u : Option FreeUltrafilter) (r : ℝ),
    NearestReturnHypotheses A (fixedReturnFilter u) r →
    ∀ (κ : ℂ), κ ≠ 1 →
      TendstoLocallyUniformlyOn (fixedReturnFilter u) dist
        (fun n => A.prefixDomain n (A.k n)) (fun n => A.prefix n (A.k n))
        univ (fun z => 1 + κ * z) →
      ∀ C : ℝ, 2 / ‖1 - κ‖ < C →
        let l := fixedReturnFilter u
        let T := rotationTimes A C
        (∀ a : ℕ → ℕ, (∀ᶠ n in l, a n ≤ A.h n) →
          (∃ B : ℝ, ∀ᶠ n in l, ‖A.prefix n (a n) 0‖ ≤ B) →
          ∀ᶠ n in l, a n ∈ T n) ∧
        (∀ᶠ n in l, ∀ a ∈ T n, ∀ b ∈ T n, a < b → b - a ∈ T n) ∧
        (∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ a ∈ T n, ∀ b ∈ T n, a < b → b < A.h n →
          1 - ε ≤ dist (A.prefix n b 0) (A.prefix n a 0)) ∧
        (∃ B : ℕ, ∀ᶠ n in l, (T n).ncard ≤ B) ∧
        ∃ t m : ℕ → ℕ,
          (∀ᶠ n in l, 0 < t n ∧ 1 < m n ∧ A.h n = m n * t n ∧
            A.k n ∈ T n ∧ T n = {a | ∃ j ≤ m n, a = j * t n}) ∧
          ∃ v : FreeUltrafilter, freeFilter v ≤ l ∧
            ∃ (s : ℕ) (μ η : ℂ), 1 < s ∧
              (∀ᶠ n in freeFilter v, m n = s) ∧ IsPrimitiveRoot μ s ∧
              TendstoLocallyUniformlyOn (freeFilter v) dist
                (fun n => A.prefixDomain n (t n)) (fun n => A.prefix n (t n))
                univ (fun z => μ * z + η)

end YeChenII.RtRotationSpec
