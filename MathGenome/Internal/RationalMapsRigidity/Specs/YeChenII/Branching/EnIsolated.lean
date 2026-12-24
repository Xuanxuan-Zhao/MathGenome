import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolationDefs

open Set
open D12Complex (SphereCoordinate)

namespace YeChenII.EnIsolatedSpec

open DiskSpec (S A UnitPhase)
open IsolationSpec (FixedIsolatedReturn ChartIdentityLimit)
open LimitSpec (ordinaryFilter)
open RatdefsSpec (Rat)

/-- Lemma 4.4: an isolated identity return for a fixed rational map
extends from a neighborhood of zero to all plane compacta. -/
def enIsolated_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ → ℕ) (c : ℕ → SphereCoordinate)
    (phase : ℕ → UnitPhase) (y : ℕ → S) (s : ℕ → ℝ) (R δ : ℝ),
    FixedIsolatedReturn f h c phase y s R δ →
    ChartIdentityLimit ordinaryFilter (fun _ => f.val) h
      (fun n => A (c n) (phase n) (y n) (s n)) (fun _ => univ) univ

end YeChenII.EnIsolatedSpec
