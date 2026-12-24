import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnRepellers
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnLayers
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.RbLocal
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs

open Set Filter
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII.HiAccessLimitSpec

open DiskSpec (S A UnitPhase disk UnivalentOn sphericalDist)
open RatdefsSpec (Rat ratIterate)
open DynSpec (juliaSet forwardOrbit)
open DegreeDefsSpec (criticalSet)
open LeveldefsSpec (IsLevelComplement levelDomain)
open HistorySpec
open LimitSpec

/-- Ordinary forward rescaling limit for a Julia orbit separated from the
critical set. The chart phases and the two chart neighborhoods are fixed
along the selected sequence. -/
def historyAccessLimit_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ z ∈ juliaSet f,
    (∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ c ∈ criticalSet univ f.val,
      δ ≤ sphericalDist (ratIterate f n z) c) →
    ∃ (p : S) (H : Set S) (N : ℕ → ℕ)
      (h : ∀ n, BackwardHistory f (levelDomain f H) (N n)),
      p ∈ juliaSet f ∧ IsLevelComplement f H ∧ Disjoint H (forwardOrbit f p) ∧
      StrictMono N ∧ (∀ n, 0 < N n) ∧
      Tendsto (fun n => ratIterate f (N n) z) ordinaryFilter (𝓝 p) ∧
      (∀ n i, (h n).mark i = ratIterate f (N n - i.val) z) ∧
      ∃ (s ε l M : ℝ), ∃ hs : 0 < s,
        0 < ε ∧ 0 < l ∧
        (∀ n, HasHistoryClearance (h n) 1 ε (fun _ => 0) (fun _ => ⟨s, hs⟩)) ∧
        let ρ := fun n => historyRadius (h n) (Fin.last (N n))
        let w := fun n => historyWidth (h n) (Fin.last (N n))
        (∀ n, 0 < ρ n ∧ 0 < w n ∧ w n ≤ historyRadius (h n) 0 ∧
          l ≤ historyRadius (h n) 0 ∧ historyRadius (h n) 0 ≤ M) ∧
        Tendsto ρ ordinaryFilter (𝓝 0) ∧
        ∃ (w₀ : ℝ), w₀ ∈ Icc 0 M ∧ Tendsto w ordinaryFilter (𝓝 w₀) ∧
        ∃ (cs ct : SphereCoordinate) (us ut : UnitPhase) (r : ℝ)
          (F : ℕ → ℂ → ℂ) (T : ℂ → ℂ),
          z ∈ (sphereCoordinate cs).source ∧ p ∈ (sphereCoordinate ct).source ∧
          (∀ n, (h n).mark 0 ∈ (sphereCoordinate ct).source) ∧ 0 < r ∧
          (∀ n, UnivalentOn (disk 0 r) (F n) ∧ F n 0 = 0 ∧ ‖deriv (F n) 0‖ = 1 ∧
            EqOn (A ct ut ((h n).mark 0) (w n) ∘ F n)
              (ratIterate f (N n) ∘ A cs us z (ρ n)) (disk 0 r)) ∧
          TendstoLocallyUniformlyOn ordinaryFilter dist (fun _ => disk 0 r) F (disk 0 r) T ∧
          UnivalentOn (disk 0 r) T ∧ T 0 = 0 ∧ ‖deriv T 0‖ = 1

end YeChenII.HiAccessLimitSpec
