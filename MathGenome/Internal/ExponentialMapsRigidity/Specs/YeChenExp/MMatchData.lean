import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImages

noncomputable section

open Filter Set

namespace Specs.YeChenExp.MMatchData

abbrev UniformUnitLebesgueSource_type := (ℂ → ℂ) → (ℕ → ℂ) → Prop

/-- The source marks lie in one compact set separated from zero. The disk
mean errors at the marks tend to zero uniformly as the positive radius
tends to zero in the ordinary sense. -/
def UniformUnitLebesgueSource : UniformUnitLebesgueSource_type := fun μ x =>
  (∃ K : Set ℂ, IsCompact K ∧ 0 ∉ K ∧ ∀ n, x n ∈ K) ∧
  (∀ n, Field.IsLebesguePoint μ (x n) ∧ ‖μ (x n)‖ = 1) ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t : ℝ, 0 < t → t < δ → ∀ n, Field.meanNormError μ (x n) t < ε

abbrev MatchingHypotheses_type :=
  ℂ → (ℂ → ℂ) → Set ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → ℕ →
    MImages.SourceDiskData → ℂ → Prop

/-- The hypotheses for matching at the prescribed endpoint in §17.2.
The common-source history supplies the fixed base depth, relative width
comparison, and positive-lag lower bound. -/
def MatchingHypotheses : MatchingHypotheses_type := fun c μ Γ U r m H w =>
  MImages.IsSourceDiskHistory c μ Γ U r m H ∧
  MWidthTail.WidthTailStable U c Γ true H.x H.q (fun _ => m) r ∧
  w ≠ 0 ∧
  Tendsto (fun n => CPuzzleDef.lagPoint c (H.x n) (H.q n) 0 / (r n : ℂ))
    (Limits.freeFilter U) (nhds w) ∧
  UniformUnitLebesgueSource μ H.x

end Specs.YeChenExp.MMatchData
