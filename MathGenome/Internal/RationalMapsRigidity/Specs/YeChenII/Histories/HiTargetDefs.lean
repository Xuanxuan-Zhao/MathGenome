import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiLevelSequence

open Filter

noncomputable section

namespace YeChenII.HiTargetDefsSpec

open D12Complex (SphereCoordinate sphereCoordinate)
open DiskSpec (S UnitPhase A disk sphericalDist)
open CoverdefsSpec (coveringRadius)
open DegreeDefsSpec (criticalSet)
open DynSpec (juliaSet)
open HiLevelSequenceSpec (LevelHistorySequence)
open HistorySpec (HistoryCutoffs HistoryCriticalPoint)
open LimitSpec (FreeUltrafilter freeFilter)
open RatdefsSpec (Rat ratIterate)

abbrev IsTransferTarget_type := {d : ℕ} → Rat d → Set S →
  SphereCoordinate → UnitPhase → S → ℝ → ℝ → ℝ → ℝ → Prop

/-- The target disk of §14 in one level system, with specified comparison constants. -/
def IsTransferTarget : IsTransferTarget_type := fun f U coord phase q r α₀ lower upper =>
  q ∈ criticalSet Set.univ f.val ∧ q ∈ juliaSet f ∧ q ∈ (sphereCoordinate coord).source ∧
    0 < r ∧ 0 < α₀ ∧ 0 < lower ∧ 0 < upper ∧
    lower * r ≤ coveringRadius U q ∧ coveringRadius U q ≤ upper * r ∧
    (A coord phase q r '' Metric.closedBall (0 : ℂ) (4 * α₀)) ⊆ U ∧
    ∀ z ∈ A coord phase q r '' Metric.closedBall (0 : ℂ) (4 * α₀),
      lower * r ≤ coveringRadius U z ∧ coveringRadius U z ≤ upper * r

abbrev HasTransferTarget_type := {d : ℕ} → {f : Rat d} → {u : FreeUltrafilter} →
  LevelHistorySequence f u → SphereCoordinate → UnitPhase → S → (ℕ → ℝ) → ℝ → Prop

/-- The target disk condition with a fixed chart choice, phase, scaled radius
parameter and comparison constants in the data limit. -/
def HasTransferTarget : HasTransferTarget_type := fun {_ f u} data coord phase q r α₀ =>
  ∃ lower upper : ℝ, ∀ᶠ n in freeFilter u,
    IsTransferTarget f ((data.history n).level 0) coord phase q (r n) α₀ lower upper

abbrev EarlyCriticalDiskExclusion_type := {d : ℕ} → {f : Rat d} →
  HistoryCutoffs f → (ℂ → S) → ℝ → Prop

/-- Every positive critical iterate strictly before its label's cutoff misses
the open target disk. This test has no history-length bound. -/
def EarlyCriticalDiskExclusion : EarlyCriticalDiskExclusion_type := fun {_ f} m chart α₀ =>
  ∀ (c : HistoryCriticalPoint f) (i : ℕ), 1 ≤ i → (i : ℕ∞) < m c →
    ratIterate f i c.val ∉ chart '' disk 0 α₀

abbrev HasEarlyCriticalDiskExclusion_type := {d : ℕ} → {f : Rat d} → FreeUltrafilter →
  (ℕ → HistoryCutoffs f) → (ℕ → ℂ → S) → ℝ → Prop

/-- The early disk test in the data limit. The common late-cutoff condition is
`HiLevelSequenceSpec.HasTransferCutoffs`. -/
def HasEarlyCriticalDiskExclusion : HasEarlyCriticalDiskExclusion_type :=
  fun u m chart α₀ => ∀ᶠ n in freeFilter u, EarlyCriticalDiskExclusion (m n) (chart n) α₀

abbrev EarlyCriticalPointAvoidance_type := {d : ℕ} → {f : Rat d} →
  HistoryCutoffs f → ℕ → ℕ → S → ℝ → ℝ → Prop

/-- Point avoidance in the smaller-scale case, through the inclusive time
`N - h₀` and strictly before each label's cutoff. -/
def EarlyCriticalPointAvoidance : EarlyCriticalPointAvoidance_type :=
  fun {_ f} m N h₀ y r η =>
    ∀ (c : HistoryCriticalPoint f) (i : ℕ), 1 ≤ i → i ≤ N - h₀ → (i : ℕ∞) < m c →
      η * r ≤ sphericalDist (ratIterate f i c.val) y

abbrev HasEarlyCriticalPointAvoidance_type := {d : ℕ} → {f : Rat d} → FreeUltrafilter →
  (ℕ → HistoryCutoffs f) → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → S) → (ℕ → ℝ) → Prop

/-- The early point test with one positive margin constant for the sequence.
The common late-cutoff condition is `HiLevelSequenceSpec.HasTransferCutoffs`. -/
def HasEarlyCriticalPointAvoidance : HasEarlyCriticalPointAvoidance_type :=
  fun u m N h₀ y r => ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in freeFilter u,
    EarlyCriticalPointAvoidance (m n) (N n) (h₀ n) (y n) (r n) η

end YeChenII.HiTargetDefsSpec
