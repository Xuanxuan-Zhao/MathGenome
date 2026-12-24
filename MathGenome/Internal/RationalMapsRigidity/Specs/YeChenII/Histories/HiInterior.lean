import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRoot

open Filter Set Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.HiInteriorSpec

open DiskSpec CoverdefsSpec KerneldefsSpec LimitSpec RatdefsSpec
open HiRescaledSpec HiFactoringSpec HiManyLiftsSpec HistorySpec

/-- At a selected merger the limiting rotation center lies inside the lag
kernel. The same puncture path converges to that center in every lag chart,
and the actual critical point lies in the lag level and satisfies the
clearance and late radius bounds. -/
def historyMergerInterior_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    {α : ℝ} {a : ℂ} {M MInv Φ Ψ : ℂ → ℂ}
    (i : RescaledLagSequence h) (c : SphereCoordinate) (phase : UnitPhase)
    (x : HistoryCriticalPoint f) (E : Set S) (g H : ℂ → ℂ)
    (ζ ξ : ℂ) (m : ℤ) (Zstar : ℂ) (γ : ℝ),
    IsPositiveRescaledHistory h → ‖h.F 0‖ < α → α < h.α₀ →
    a ∈ disk 0 α → M a = 0 →
    D12Complex.BiholomorphicPair (disk 0 α) unitDisk M MInv →
    D12Complex.BiholomorphicPair (h.positiveComponent α) rightHalfPlane Φ Ψ →
    EqOn (M ∘ h.F) (fun z => Complex.exp (-Φ z)) (h.positiveComponent α) →
    x.val ∈ (sphereCoordinate c).source →
    Tendsto (lagCenter i) (freeFilter u) (𝓝 x.val) →
    (∀ᶠ n in freeFilter u, 0 < i.val n) →
    IsLagKernel i c phase E →
    HasIterateChartLimit f u (fun n => (h.levels.history n).length - i.val n)
      h.sourceChart (fun n => (h.levels.history n).level (h.levels.history n).length)
      (lagChart i c phase) h.kernel g →
    HasIterateChartLimit f u i.val (lagChart i c phase) (lagLevel i)
      h.terminalChart (pointedKernel E) H →
    MapsTo g h.kernel (pointedKernel E) → EqOn h.F (H ∘ g) h.kernel →
    (∀ᶠ n in freeFilter u, x.val ∈ range (lagChart i c phase n)) →
    Tendsto (fun n => chartInverse univ (lagChart i c phase n) x.val) (freeFilter u) (𝓝 ζ) →
    ξ ≠ 1 → 0 < m →
    (∀ Z ∈ h.positiveComponent α, g (deckPower Φ Ψ m Z) = ζ + ξ * (g Z - ζ)) →
    Zstar ∈ h.kernel → deriv h.F Zstar ≠ 0 → 0 < γ →
    (∀ᶠ n in freeFilter u, ∀ l : ℕ, h.startTime ≤ l → l < (h.levels.history n).length →
      ∀ y : HistoryCriticalPoint f,
        γ * (h.units n y).val ≤ sphericalDist (ratIterate f l (h.sourceChart n Zstar)) y.val) →
    ζ ∈ pointedKernel E ∧
    Tendsto (fun ν : ℝ => g (Ψ (ν : ℂ))) atTop (𝓝 ζ) ∧ H ζ = a ∧
    Tendsto (fun n => chartInverse univ (h.terminalChart n) (ratIterate f (i.val n) x.val))
      (freeFilter u) (𝓝 a) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter u,
      x.val ∈ lagLevel i n ∧ h.cutoffs n x ≤ (i.val n : ℕ∞) ∧
      γ * (h.units n x).val ≤ sphericalDist (h.physicalPrefix (i.val n) n Zstar) x.val ∧
      sphericalDist (h.physicalPrefix (i.val n) n Zstar) x.val ≤ C * lagRadius i n ∧
      coveringRadius (lagLevel i n) x.val ≤ (h.units n x).val) ∧
    ScalesComparable (freeFilter u) (lagRadius i) (fun n => coveringRadius (lagLevel i n) x.val)

end YeChenII.HiInteriorSpec
