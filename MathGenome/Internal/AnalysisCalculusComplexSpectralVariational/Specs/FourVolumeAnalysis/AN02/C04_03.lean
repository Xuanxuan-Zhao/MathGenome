import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_01
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace Specs.FourVolumeAnalysis.AN02.Integration
open MeasureTheory hiding volume Integrable integral
open Specs.D04.C06.DarbouxIntegral.Model Specs.D04.C06.JordanRegions.Model
open Specs.D04.C06.NullCovers.Model

def jordanBoundaryType : Prop :=
  ∀ {n : ℕ} (_hn : 0 < n) (S : Set (E n)) (_hb : Bornology.IsBounded S),
    Jordan S ↔ ContentZero (frontier S)

def regionOnBoxType : Prop :=
  ∀ {n : ℕ} {S : Set (E n)} (f : S → ℝ) {Q : Box n} (_hq : Encloses S Q),
    (RegionIntegrable f ↔ Integrable (zeroExtension f) Q) ∧
      (∀ h : Integrable (zeroExtension f) Q, regionIntegral f = integral (zeroExtension f) Q h)

def volumeOnBoxType : Prop :=
  ∀ {n : ℕ} {S : Set (E n)} (_hs : Jordan S) {Q : Box n} (_hq : Encloses S Q),
    ∃ h : Integrable (indicator S) Q, volume S = integral (indicator S) Q h

def jordanUnionType : Prop :=
  ∀ {n : ℕ} {S T : Set (E n)} (_hs : Jordan S) (_ht : Jordan T),
    Jordan (S ∪ T)

def jordanInterType : Prop :=
  ∀ {n : ℕ} {S T : Set (E n)} (_hs : Jordan S) (_ht : Jordan T),
    Jordan (S ∩ T)

def jordanDiffType : Prop :=
  ∀ {n : ℕ} {S T : Set (E n)} (_hs : Jordan S) (_ht : Jordan T),
    Jordan (S \ T)

def jordanFiniteUnionType : Prop :=
  ∀ {n : ℕ} {ι : Type} (s : Finset ι) (A : ι → Set (E n))
    (_ha : ∀ i ∈ s, Jordan (A i)),
    Jordan (⋃ i ∈ s, A i)

def jordanFiniteInterType : Prop :=
  ∀ {n : ℕ} {ι : Type} (s : Finset ι) (A : ι → Set (E n))
    (_hne : s.Nonempty) (_ha : ∀ i ∈ s, Jordan (A i)),
    Jordan (⋂ i ∈ s, A i)

def regionOfContinuousOffNullType : Prop :=
  ∀ {n : ℕ} (_hn : 0 < n) {S : Set (E n)} (_hs : Jordan S)
    (f : S → ℝ) (_hb : RegionBounded f) {N : Set (E n)} (_hz : Null N)
    (_hc : ∀ x : S, (x : E n) ∉ N → ContinuousAt f x),
    RegionIntegrable f

def boxLebesgueType : Prop :=
  ∀ {n : ℕ} (f : E n → ℝ) (Q : Box n) (hf : Integrable f Q),
    NullMeasurable ((carrier Q).indicator f) MeasureTheory.volume ∧
      MeasureTheory.Integrable ((carrier Q).indicator f) MeasureTheory.volume ∧
      integral f Q hf = ∫ x in carrier Q, f x

def regionLebesgueType : Prop :=
  ∀ {n : ℕ} {S : Set (E n)} (f : S → ℝ) (_hf : RegionIntegrable f),
    NullMeasurable (zeroExtension f) MeasureTheory.volume ∧
      MeasureTheory.Integrable (zeroExtension f) MeasureTheory.volume ∧
      regionIntegral f = ∫ x, zeroExtension f x

def jordanLebesgueType : Prop :=
  ∀ {n : ℕ} {S : Set (E n)} (_hs : Jordan S),
    NullMeasurableSet S MeasureTheory.volume ∧
      MeasureTheory.volume S = ENNReal.ofReal (volume S) ∧
      volume S = (MeasureTheory.volume S).toReal

end Specs.FourVolumeAnalysis.AN02.Integration
