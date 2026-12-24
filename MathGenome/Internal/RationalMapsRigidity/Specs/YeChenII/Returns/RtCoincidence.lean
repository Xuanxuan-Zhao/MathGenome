import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtTranslations

open Set Filter Function

namespace YeChenII.RtCoincidenceSpec

open DiskSpec (S disk UnivalentOn HolomorphicOn PlaneSphereUnivalentOn)
open RatdefsSpec (Rat ratIterate)
open RtTranslationsSpec (RecordedTranslation TranslationDirectionsIndependent)

/-- The transition from the chart with smaller derivative, in a common plane coordinate. -/
def orderedChartTransition_type : Prop :=
  ∀ (r : ℝ) (F G : ℂ → ℂ), 0 < r →
    UnivalentOn (disk 0 r) F → UnivalentOn (disk 0 r) G →
    F 0 = G 0 → ‖deriv F 0‖ ≤ ‖deriv G 0‖ →
    ∃ T : ℂ → ℂ, HolomorphicOn (disk 0 (r / 16)) T ∧ T 0 = 0 ∧
      MapsTo T (disk 0 (r / 16)) (disk 0 r) ∧
      (∀ z ∈ disk 0 (r / 16), G (T z) = F z) ∧
      ∀ z, ‖z‖ ≤ r / 64 → ‖T z‖ ≤ 2 * ‖z‖

/-- A proper-time coincidence of bounded points gives a recorded translation.
The eventual quantifier is uniform over the recorded pair, proper time and points. -/
def recordedTranslation_of_coincidence_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d →
    ∀ (l : Filter ℕ) (R : ℕ → ℝ) (Y : ℕ → ℂ → S)
      (p q : ℕ → ℕ) (A B : ℕ → ℂ) (M : ℝ),
    Tendsto R l atTop →
    (∀ᶠ n in l, PlaneSphereUnivalentOn (disk 0 (R n)) (Y n) ∧
      0 < p n ∧ 0 < q n ∧ ‖A n‖ ≤ M ∧ ‖B n‖ ≤ M ∧
      TranslationDirectionsIndependent (A n) (B n) ∧
      (∀ z ∈ disk 0 (R n), z + A n ∈ disk 0 (R n) →
        ratIterate f (p n) (Y n z) = Y n (z + A n)) ∧
      (∀ z ∈ disk 0 (R n), z + B n ∈ disk 0 (R n) →
        ratIterate f (q n) (Y n z) = Y n (z + B n))) →
    ∀ K : ℝ, ∀ᶠ n in l, ∀ (h j : ℕ) (w z z' : ℂ),
      ‖w‖ ≤ K → ‖z‖ ≤ K → ‖z'‖ ≤ K →
      RecordedTranslation f.val (R n) (Y n) (h : ℤ) w →
      0 < j → j < h → ratIterate f j (Y n z) = Y n z' →
      RecordedTranslation f.val (R n) (Y n) (j : ℤ) (z' - z)

end YeChenII.RtCoincidenceSpec
