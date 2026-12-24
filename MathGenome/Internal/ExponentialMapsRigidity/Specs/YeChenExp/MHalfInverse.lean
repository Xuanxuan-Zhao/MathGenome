import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Orbit

open Set Function Filter
open scoped ENNReal

namespace Specs.YeChenExp.MHalfInverse

abbrev returnHalfPlane_type := ℂ → ℝ → Set ℂ

/-- The half-plane on which the next exponential image has modulus below (M). -/
def returnHalfPlane : returnHalfPlane_type :=
  fun c M => {w | w.re < Real.log (M / ‖c‖)}

def mem_returnHalfPlane_iff_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ {M : ℝ}, 0 < M → ∀ {w : ℂ},
    w ∈ returnHalfPlane c M ↔ ‖Exp.f c w‖ < M

/-- A marked preimage determines a global univalent branch. It agrees near the
mark with any local inverse through that preimage. -/
def exists_halfPlaneInverse_type : Prop :=
  ∀ {c : ℂ}, c ≠ 0 → ∀ {M : ℝ}, 0 < M → ∀ {k : ℕ}, 1 ≤ k →
    ENNReal.ofReal M ≤ Exp.b c (k - 1) →
    ∀ {w x : ℂ}, w ∈ returnHalfPlane c M → (Exp.f c)^[k - 1] x = w →
      ∃ g : ℂ → ℂ, MarkedLog.IsMarkedInverseBranch c (returnHalfPlane c M) (k - 1) w x g ∧
        (ENNReal.ofReal M ≤ Exp.b c k → ∀ z ∈ returnHalfPlane c M, g z ≠ 0) ∧
        ∀ {V : Set ℂ} {h : ℂ → ℂ}, IsOpen V → w ∈ V → ContinuousOn h V →
          EqOn ((Exp.f c)^[k - 1] ∘ h) id V → h w = x →
          Filter.EventuallyEq (nhds w) h g

end Specs.YeChenExp.MHalfInverse
