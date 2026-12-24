import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRecord

namespace YeChenII.RtBasisSpec

open Filter Set DiskSpec RatdefsSpec DynSpec RtTranslationsSpec

/-- Minimality among all recorded pairs at the given index. The sign of
each chosen vector is fixed by requiring its recorded time to be positive. -/
def ShortestRecordedPair (f : S → S) (R : ℝ) (Y : ℂ → S)
    (h t : ℤ) (b c : ℂ) : Prop :=
  0 < h ∧ 0 < t ∧ RecordedTranslation f R Y h b ∧
    RecordedTranslation f R Y t c ∧ translationDet b c ≠ 0 ∧
    (∀ (j : ℤ) (w : ℂ), RecordedTranslation f R Y j w → w ≠ 0 → ‖b‖ ≤ ‖w‖) ∧
    (∀ (j : ℤ) (w : ℂ), RecordedTranslation f R Y j w →
      translationDet b w ≠ 0 → ‖c‖ ≤ ‖w‖)

/-- A quantitative form of the short-basis selection and reduction.
The cutoff for each bounded set of inputs is independent of the integers
appearing in their decompositions. -/
def recordedTranslation_shortestBasis_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ (R : ℝ) (Y : ℂ → S) (M : ℝ),
    16 < R → PlaneSphereUnivalentOn (disk 0 R) Y →
    ((Y '' disk 0 (R / 2)) ∩ juliaSet f).Nonempty →
    2 * M ≤ Real.sqrt R →
    (∃ (p u : ℤ) (A B : ℂ), RecordedTranslation f.val R Y p A ∧
      RecordedTranslation f.val R Y u B ∧ translationDet A B ≠ 0 ∧
      ‖A‖ ≤ M ∧ ‖B‖ ≤ M) →
    ∃ (h t : ℤ) (b c : ℂ), ShortestRecordedPair f.val R Y h t b c ∧
      0 < ‖b‖ ∧ ‖b‖ ≤ ‖c‖ ∧ ‖c‖ ≤ M ∧
      Real.sqrt 3 / 2 * ‖b‖ * ‖c‖ ≤ |translationDet b c| ∧
      ∀ K ≥ 0, 6 * K + 3 * M ≤ Real.sqrt R →
        ∀ (j : ℤ) (w : ℂ), RecordedTranslation f.val R Y j w → ‖w‖ ≤ K →
          ∃ a m : ℤ, w = a • b + m • c ∧ j = a * h + m * t

/-- The eventual conclusion with a single choice of basis for every fixed
bound. The filter supports ordinary and free-ultrafilter limits. -/
def recordedTranslation_eventuallyShortestBasis_type : Prop :=
  ∀ {d : ℕ} (l : Filter ℕ) (f : Rat d), 2 ≤ d →
    ∀ (R : ℕ → ℝ) (Y : ℕ → ℂ → S) (M : ℝ),
      Tendsto R l atTop →
      (∀ᶠ n in l, PlaneSphereUnivalentOn (disk 0 (R n)) (Y n) ∧
        (((Y n) '' disk 0 (R n / 2)) ∩ juliaSet f).Nonempty ∧
        ∃ (p u : ℤ) (A B : ℂ), RecordedTranslation f.val (R n) (Y n) p A ∧
          RecordedTranslation f.val (R n) (Y n) u B ∧ translationDet A B ≠ 0 ∧
          ‖A‖ ≤ M ∧ ‖B‖ ≤ M) →
      ∃ (h t : ℕ → ℤ) (b c : ℕ → ℂ),
        (∀ᶠ n in l, ShortestRecordedPair f.val (R n) (Y n) (h n) (t n) (b n) (c n) ∧
          0 < ‖b n‖ ∧ ‖b n‖ ≤ ‖c n‖ ∧ ‖c n‖ ≤ M ∧
          Real.sqrt 3 / 2 * ‖b n‖ * ‖c n‖ ≤ |translationDet (b n) (c n)|) ∧
        ∀ K ≥ 0, ∀ᶠ n in l, ∀ (j : ℤ) (w : ℂ),
          RecordedTranslation f.val (R n) (Y n) j w → ‖w‖ ≤ K →
            ∃ a m : ℤ, w = a • b n + m • c n ∧ j = a * h n + m * t n

end YeChenII.RtBasisSpec
