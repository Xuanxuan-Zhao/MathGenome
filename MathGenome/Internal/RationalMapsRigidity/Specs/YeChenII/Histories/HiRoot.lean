import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiManyLifts
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFactoring
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn

open Filter Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.HiRootSpec

open DiskSpec HiManyLiftsSpec HiFactoringSpec HiRescaledSpec LimitSpec
open RatdefsSpec DegreeDefsSpec DynSpec

/-- A single selected merger. The statement applies to each of the ordered
lags obtained from the simultaneous local lifts. -/
def historyMergerRoot_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    {α : ℝ} {Φ Ψ M MInv : ℂ → ℂ} {a₀ z₀ : ℂ} {V : Set ℂ}
    {p : Fin (d ^ criticalCount f + 1) → ℕ → ℂ → ℂ}
    (a b : Fin (d ^ criticalCount f + 1))
    (i : RescaledLagSequence h) (c : SphereCoordinate) (phase : UnitPhase)
    (x : S) (g : ℂ → ℂ),
    IsPositiveRescaledHistory h →
    a₀ ∈ disk 0 α → M a₀ = 0 →
    D12Complex.BiholomorphicPair (disk 0 α) unitDisk M MInv →
    D12Complex.BiholomorphicPair (h.positiveComponent α) rightHalfPlane Φ Ψ →
    EqOn (M ∘ h.F) (fun z => Complex.exp (-Φ z)) (h.positiveComponent α) →
    HasManyLocalLifts h α Φ Ψ z₀ V p → a < b →
    x ∈ (sphereCoordinate c).source → Tendsto (lagCenter i) (freeFilter u) (𝓝 x) →
    (∀ᶠ n in freeFilter u,
      0 < i.val n ∧
      h.physicalPrefix (i.val n) n (p a n z₀) ≠ h.physicalPrefix (i.val n) n (p b n z₀) ∧
      ratIterate f ((h.levels.history n).length - i.val n + 1)
        (h.sourceChart n (p a n z₀)) =
      ratIterate f ((h.levels.history n).length - i.val n + 1)
        (h.sourceChart n (p b n z₀))) →
    HasIterateChartLimit f u (fun n => (h.levels.history n).length - i.val n)
      h.sourceChart (fun n => (h.levels.history n).level (h.levels.history n).length)
      (lagChart i c phase) h.kernel g →
    x ∈ criticalSet univ f.val ∩ juliaSet f ∧
    (∀ᶠ n in freeFilter u, x ∈ range (lagChart i c phase n)) ∧
    ∃ ζ ξ : ℂ,
      Tendsto (fun n => chartInverse univ (lagChart i c phase n) x) (freeFilter u) (𝓝 ζ) ∧
      ξ ^ localDegree f.val x = 1 ∧ ξ ≠ 1 ∧
      ∀ Z ∈ h.positiveComponent α,
        g (deckPower Φ Ψ ((b.val : ℤ) - (a.val : ℤ)) Z) = ζ + ξ * (g Z - ζ)

end YeChenII.HiRootSpec
