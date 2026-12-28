import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C04_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_03

namespace FourVolumeAnalysis.AN02.Integration
open D04
open MeasureTheory hiding volume Integrable integral

variable {n : ℕ}

theorem jordanBoundary (hn : 0 < n) (S : Set (E n)) (hb : Bornology.IsBounded S) :
    Jordan S ↔ ContentZero (frontier S) :=
  JordanRegions.jordan_iff_boundary hn S hb

theorem regionOnBox {S : Set (E n)} (f : S → ℝ) {Q : Box n} (hq : Encloses S Q) :
    (RegionIntegrable f ↔ Integrable (zeroExtension f) Q) ∧
      (∀ h : Integrable (zeroExtension f) Q, regionIntegral f = integral (zeroExtension f) Q h) := by
  have hiff := JordanRegions.region_integrable_iff_box f hq
  exact ⟨hiff, fun h => JordanRegions.integral_eq_on_enclosing_box f (hiff.mpr h) hq h⟩

theorem volumeOnBox {S : Set (E n)} (hs : Jordan S) {Q : Box n} (hq : Encloses S Q) :
    ∃ h : Integrable (indicator S) Q, volume S = integral (indicator S) Q h := by
  have hi := JordanRegions.jordan_integrable_on_box hs hq
  exact ⟨hi, JordanRegions.volume_eq_on_enclosing_box hs hq hi⟩

theorem jordanUnion {S T : Set (E n)} (hs : Jordan S) (ht : Jordan T) :
    Jordan (S ∪ T) :=
  JordanRegions.jordan_union hs ht

theorem jordanInter {S T : Set (E n)} (hs : Jordan S) (ht : Jordan T) :
    Jordan (S ∩ T) :=
  JordanRegions.jordan_inter hs ht

theorem jordanDiff {S T : Set (E n)} (hs : Jordan S) (ht : Jordan T) :
    Jordan (S \ T) :=
  JordanRegions.jordan_diff hs ht

theorem jordanFiniteUnion {ι : Type} (s : Finset ι) (A : ι → Set (E n))
    (ha : ∀ i ∈ s, Jordan (A i)) :
    Jordan (⋃ i ∈ s, A i) :=
  JordanRegions.jordan_finite_union s A ha

theorem jordanFiniteInter {ι : Type} (s : Finset ι) (A : ι → Set (E n))
    (hne : s.Nonempty) (ha : ∀ i ∈ s, Jordan (A i)) :
    Jordan (⋂ i ∈ s, A i) :=
  JordanRegions.jordan_finite_inter s A hne ha

theorem regionOfContinuousOffNull (hn : 0 < n) {S : Set (E n)} (hs : Jordan S)
    (f : S → ℝ) (hb : RegionBounded f) {N : Set (E n)} (hz : Null N)
    (hc : ∀ x : S, (x : E n) ∉ N → ContinuousAt f x) :
    RegionIntegrable f := by
  apply JordanRegions.integrable_of_null_relative_discontinuities hn hs f hb
  refine NullCovers.null_mono ?_ hz
  rintro x ⟨hx, hd⟩
  exact by_contra fun h => hd (hc ⟨x, hx⟩ h)

theorem boxLebesgue (f : E n → ℝ) (Q : Box n) (hf : Integrable f Q) :
    NullMeasurable ((carrier Q).indicator f) MeasureTheory.volume ∧
      MeasureTheory.Integrable ((carrier Q).indicator f) MeasureTheory.volume ∧
      integral f Q hf = ∫ x in carrier Q, f x :=
  MeasureBridge.box_bridge f Q hf

theorem regionLebesgue {S : Set (E n)} (f : S → ℝ) (hf : RegionIntegrable f) :
    NullMeasurable (zeroExtension f) MeasureTheory.volume ∧
      MeasureTheory.Integrable (zeroExtension f) MeasureTheory.volume ∧
      regionIntegral f = ∫ x, zeroExtension f x :=
  MeasureBridge.region_bridge f hf

theorem jordanLebesgue {S : Set (E n)} (hs : Jordan S) :
    NullMeasurableSet S MeasureTheory.volume ∧
      MeasureTheory.volume S = ENNReal.ofReal (volume S) ∧
      volume S = (MeasureTheory.volume S).toReal := by
  obtain ⟨hm, hv⟩ := MeasureBridge.jordan_measure hs
  refine ⟨hm, hv, ?_⟩
  rw [hv, ENNReal.toReal_ofReal (JordanRegions.volume_nonneg hs)]

end FourVolumeAnalysis.AN02.Integration
