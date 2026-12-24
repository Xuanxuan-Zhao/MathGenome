import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImages

open Filter Set

namespace Specs.YeChenExp.MCap

abbrev IsNonconstantEffectiveSourceImageLimit_type :=
  ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) → MImages.SourceDiskData →
    (ℕ → ℕ) → (ℂ → ℂ) → Prop

/-- A nonconstant finite limit on the source disk at an effective lag strictly below
the history length. The representative is tested for nonconstancy on the disk. -/
def IsNonconstantEffectiveSourceImageLimit : IsNonconstantEffectiveSourceImageLimit_type :=
  fun c U r H i G =>
    i ∈ Scales.effectiveTimes c U r ∧
    (∀ᶠ n in Limits.freeFilter U, i n < H.q n) ∧
    MImages.IsSourceImageLimit c U r H i (D12Complex.sphereFinite ∘ G) ∧
    ∃ z ∈ Base.unitDisk, ∃ w ∈ Base.unitDisk, G z ≠ G w

abbrev HasForbiddenCap_type :=
  ℂ → (ℂ → ℂ) → Set ℂ → Limits.FreeUltrafilter → (ℕ → ℝ) →
    ℕ → MImages.SourceDiskData → (ℂ → ℂ) → Prop

/-- The common-cap assumption of Proposition 16.4, including the source history
and the width and avoidance hypotheses of §16.2. The disjointness condition
compares lags modulo eventual equality along the history ultrafilter. -/
def HasForbiddenCap : HasForbiddenCap_type := fun c μ Γ U r m H G₀ =>
  MImages.IsSourceDiskHistory c μ Γ U r m H ∧
  MImages.SourceCapHypotheses c Γ U r m H G₀ ∧
  ∃ ξ₀ ∈ Base.T, ∃ s : ℝ, 0 < s ∧ s < 1 ∧
    let E := Base.unitDisk ∩ Base.disk ξ₀ s
    Base.UnivalentOn E G₀ ∧
    (∀ i G, IsNonconstantEffectiveSourceImageLimit c U r H i G →
      Base.UnivalentOn E G) ∧
    (∀ i j G J, IsNonconstantEffectiveSourceImageLimit c U r H i G →
      IsNonconstantEffectiveSourceImageLimit c U r H j J →
      ¬ (i =ᶠ[Limits.freeFilter U] j) →
      Disjoint (G '' E) (J '' E))

end Specs.YeChenExp.MCap
