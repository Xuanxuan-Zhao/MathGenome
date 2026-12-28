import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_01
import MathGenome.Internal.MultivariableAnalysis.D04.C06.MeasureBridge

noncomputable section
namespace FourVolumeAnalysis.AN02.Integration
open D04

-- Keep the original D04 objects so that the chapter criteria apply directly.

abbrev Box := @D04.Darboux.Box
abbrev carrier := @D04.Darboux.carrier
abbrev content := @D04.Darboux.content
abbrev Degenerate := @D04.Darboux.Degenerate
abbrev Nondegenerate := @D04.Darboux.Nondegenerate
abbrev Grid := @D04.Darboux.Grid
abbrev CellIndex := @D04.Darboux.CellIndex
abbrev cellBox := @D04.Darboux.cellBox
abbrev cell := @D04.Darboux.cell
abbrev cellContent := @D04.Darboux.cellContent
abbrev mesh := @D04.Darboux.mesh
abbrev Tagging := @D04.Darboux.Tagging
abbrev taggedSum := @D04.Darboux.taggedSum
abbrev Bounded := @D04.Darboux.Bounded
abbrev cellInfimum := @D04.Darboux.cellInfimum
abbrev cellSupremum := @D04.Darboux.cellSupremum
abbrev lowerSum := @D04.Darboux.lowerSum
abbrev upperSum := @D04.Darboux.upperSum
abbrev lowerIntegral := @D04.Darboux.lowerIntegral
abbrev upperIntegral := @D04.Darboux.upperIntegral
abbrev Integrable := @D04.Darboux.Integrable
abbrev integral := @D04.Darboux.integral
abbrev Null := @D04.NullCovers.Null
abbrev ContentZero := @D04.NullCovers.ContentZero
abbrev Encloses := @D04.JordanRegions.Encloses
abbrev enclosingBox := @D04.JordanRegions.enclosingBox
abbrev zeroExtension := @D04.JordanRegions.zeroExtension
abbrev RegionBounded := @D04.JordanRegions.RegionBounded
abbrev indicator := @D04.JordanRegions.indicator
abbrev Jordan := @D04.JordanRegions.Jordan
abbrev volume := @D04.JordanRegions.volume
abbrev RegionIntegrable := @D04.JordanRegions.RegionIntegrable
abbrev regionIntegral := @D04.JordanRegions.regionIntegral
abbrev openIntegral := @D04.JordanRegions.openIntegral

def OpenData {n : ℕ} {U : Set (E n)} (f : U → ℝ) : Prop :=
  IsOpen U ∧ HasCompactSupport f ∧
    ∃ Q : Box n, Function.support (zeroExtension f) ⊆ carrier Q ∧
      Integrable (zeroExtension f) Q

variable {n : ℕ}

theorem degenerateIntegral (_hn : 0 < n) (f : E n → ℝ) (Q : Box n)
    (hb : Bounded f Q) (hd : Degenerate Q) :
    ∃ h : Integrable f Q, integral f Q h = 0 :=
  ⟨Darboux.integrable_degenerate f Q hb hd, (Darboux.degenerate_integrals f Q hd).1⟩

/-- Pass through the Jordan region given by the closed test box. This
allows nonzero boundary values, even on a degenerate test box. -/
private theorem restrictBox (hn : 0 < n) (g : E n → ℝ) (Q : Box n)
    (hi : Integrable g Q) :
    RegionIntegrable (fun x : carrier Q => g x) ∧
    regionIntegral (fun x : carrier Q => g x) = integral g Q hi := by
  have hj := ImproperExhaustions.jordan_box Q
  have hr : RegionIntegrable (fun x : carrier Q => g x) := by
    apply JordanRegions.integrable_of_null_relative_discontinuities hn hj
    · obtain ⟨M, _, hM⟩ := Darboux.exists_abs_bound hi.1
      exact ⟨M, fun x => by simpa using hM x x.property⟩
    · refine NullCovers.null_mono ?_
        ((DiscontinuityCriterion.integrable_iff_null_discontinuitySet hn g Q hi.1).mp hi)
      rintro x ⟨hx, hd⟩
      exact ⟨hx, fun hc => hd ((continuousWithinAt_iff_continuousAt_domRestrict g hx).mp hc)⟩
  exact ⟨hr, (MeasureBridge.region_bridge_ambient g (MeasureBridge.measurableSet_carrier Q)
    hr).2.trans (MeasureBridge.box_integral_eq g Q hi).symm⟩

theorem openIntegralOnBox (hn : 0 < n) {U : Set (E n)} (f : U → ℝ) (hu : IsOpen U)
    (Q : Box n) (hs : Function.support (zeroExtension f) ⊆ carrier Q)
    (hi : Integrable (zeroExtension f) Q) :
    JordanRegions.OpenIntegrable f ∧ openIntegral f = integral (zeroExtension f) Q hi := by
  let g := zeroExtension f
  let r : carrier Q → ℝ := fun x => g x
  have he : zeroExtension r = g := by
    funext x
    by_cases hx : x ∈ carrier Q
    · exact JordanRegions.zeroExtension_apply r ⟨x, hx⟩
    · exact (JordanRegions.zeroExtension_of_not_mem r hx).trans
        (show g x = 0 from by_contra fun h => hx (hs h)).symm
  obtain ⟨hr, hv⟩ := restrictBox hn g Q hi
  obtain ⟨R, hR, hiR⟩ := hr.2
  have hsup : Encloses (Function.support g) R := (closure_mono hs).trans hR
  have hval := JordanRegions.integral_eq_on_enclosing_box r hr hR hiR
  have higr : Integrable g R := he ▸ (show Integrable (zeroExtension r) R from hiR)
  have ho : JordanRegions.OpenIntegrable f :=
    ⟨hu, JordanRegions.encloses_bounded hsup, R, hsup, higr⟩
  obtain ⟨_, hvR⟩ := JordanRegions.open_integral_eq_on_enclosing_box f ho R hsup
  change regionIntegral r = lowerIntegral (zeroExtension r) R at hval
  rw [he] at hval
  exact ⟨ho, hvR.trans (hval.symm.trans hv)⟩

theorem openDataIntegral (hn : 0 < n) {U : Set (E n)} (f : U → ℝ) (hf : OpenData f)
    (Q : Box n) (hQ : Encloses (Function.support (zeroExtension f)) Q) :
    ∃ h : Integrable (zeroExtension f) Q, openIntegral f = integral (zeroExtension f) Q h := by
  obtain ⟨hu, _, R, hs, hi⟩ := hf
  exact JordanRegions.open_integral_eq_on_enclosing_box f
    (openIntegralOnBox hn f hu R hs hi).1 Q hQ

end FourVolumeAnalysis.AN02.Integration
