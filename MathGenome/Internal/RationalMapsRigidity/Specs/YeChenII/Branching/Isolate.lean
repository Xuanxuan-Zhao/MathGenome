import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.IsolationDefs

open Set Filter
open scoped Topology

namespace YeChenII.IsolateSpec

open D12Complex (SphereCoordinate)
open DiskSpec (S A UnitPhase)
open IsolationSpec (FixedMinimizedReturn JointMinimizedReturn ChartIdentityLimit)
open LimitSpec (FreeUltrafilter freeFilter jointFilter ordinaryFilter)
open RatdefsSpec (Rat)

/-- The plane extension in the ordinary limit, after normalization and the
change to a prefix of minimal scale. -/
def isolateFixed_type : Prop :=
  ∀ {d : ℕ} (f : Rat d) (h : ℕ → ℕ) (c : ℕ → SphereCoordinate)
    (phase : ℕ → UnitPhase) (y : ℕ → S) (s : ℕ → ℝ) (R δ : ℝ),
    FixedMinimizedReturn f h c phase y s R δ →
    ChartIdentityLimit ordinaryFilter (fun _ => f.val) h
      (fun n => A (c n) (phase n) (y n) (s n)) (fun _ => univ) univ

/-- The plane extension in the joint filter. The inner scale and prefix
shrinkage hypotheses are those of the minimized data. -/
def isolateJoint_type : Prop :=
  ∀ (d : ℕ → ℕ) (f : ∀ a, Rat (d a)) (outer inner : FreeUltrafilter)
    (h : ℕ × ℕ → ℕ) (c : ℕ × ℕ → SphereCoordinate) (phase : ℕ × ℕ → UnitPhase)
    (y : ℕ × ℕ → S) (s : ℕ × ℕ → ℝ) (R δ : ℝ),
    JointMinimizedReturn d f outer inner h c phase y s R δ →
    ChartIdentityLimit (jointFilter (freeFilter outer) (freeFilter inner))
      (fun a => (f a.1).val) h
      (fun a => A (c a) (phase a) (y a) (s a)) (fun _ => univ) univ

end YeChenII.IsolateSpec
