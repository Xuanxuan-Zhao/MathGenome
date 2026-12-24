import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.ClusterPt

noncomputable section

open Filter Function
open scoped Topology

namespace Specs.YeChenExp.L192

/-- Times at which the orbit has strictly smaller modulus than at all earlier times. -/
def orbitStrictRecords (c x : ℂ) : Set ℕ :=
  {q | 0 < q ∧ ∀ j < q, ‖(Exp.f c)^[q] x‖ < ‖(Exp.f c)^[j] x‖}

/-- The minimum before a positive time. Its value at zero is unused. -/
def priorOrbitMin (c x : ℂ) (q : ℕ) : ℝ :=
  if h : 0 < q then
    ((Finset.range q).image fun j => ‖(Exp.f c)^[j] x‖).min'
      ((Finset.nonempty_range_iff.mpr h.ne').image _)
  else 0

/-- Theorem 19.2, with ordinary convergence along the strict record times. -/
def successiveMinimaLogRatio_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (x : ℂ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    x ∈ Julia.J c → x ≠ 0 → Field.IsLebesguePoint μ x → μ x ≠ 0 →
    (∀ j : ℕ, (Exp.f c)^[j] x ∉ Γ) →
    MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (Exp.f c)^[j] x) →
    Tendsto (fun q => Real.log (priorOrbitMin c x q / ‖(Exp.f c)^[q] x‖))
      (atTop ⊓ 𝓟 (orbitStrictRecords c x)) (𝓝 0)

end Specs.YeChenExp.L192
