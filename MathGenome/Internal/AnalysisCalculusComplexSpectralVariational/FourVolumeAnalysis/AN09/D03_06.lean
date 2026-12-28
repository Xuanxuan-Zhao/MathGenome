import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D03_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D03_04
import MathGenome.Internal.VariationalMethods.VariationalNotes.ConvexAnalysis.ProximalCharacterization

open VariationalNotes.ConvexAnalysis.Specs
namespace FourVolumeAnalysis.AN09

abbrev hilbertSubdifferential := @Specs.FourVolumeAnalysis.AN09.hilbertSubdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → WithTop ℝ)

theorem hilbertSubdifferential_value (x : H) (hx : f x < ⊤) :
    graphValue (hilbertSubdifferential f) x =
      {a | ∀ y, f x + (inner ℝ a (y - x) : WithTop ℝ) ≤ f y} := by
  ext a
  exact (VariationalNotes.ConvexAnalysis.mem_subdifferential_toDual_iff_mathGenome
    f x a).trans (and_iff_right hx.ne)

theorem hilbertSubdifferential_empty (x : H) (hx : f x = ⊤) :
    graphValue (hilbertSubdifferential f) x = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro a ha
  exact ((VariationalNotes.ConvexAnalysis.mem_subdifferential_toDual_iff_mathGenome
    f x a).mp ha).1 hx

theorem hilbertSubdifferential_monotone :
    MonotoneRelation (hilbertSubdifferential f) := by
  intro x a y b ha hb
  rw [inner_sub_left]
  exact VariationalNotes.ConvexAnalysis.subdifferential_monotone f x y
    (InnerProductSpace.toDual ℝ H a) (InnerProductSpace.toDual ℝ H b) ha hb

variable (hp : Proper f) (hc : IsConvex f) (hl : IsLowerSemicontinuous f)
include hp hc hl

private theorem proximal_shift (h : ℝ) (hh : 0 < h) (z : H) :
    ∃ a, (proximalMap f h z, a) ∈ hilbertSubdifferential f ∧
      z = proximalMap f h z + h • a := by
  refine ⟨h⁻¹ • (z - proximalMap f h z), ?_, ?_⟩
  · exact (VariationalNotes.ConvexAnalysis.proximalMap_characterization
      f hp hc hl h hh z _).mp rfl
  · rw [smul_inv_smul₀ hh.ne', add_sub_cancel]

theorem hilbertSubdifferential_maximal :
    MaximalMonotone (hilbertSubdifferential f) ∧ MAccretive (hilbertSubdifferential f) := by
  suffices hm : MAccretive (hilbertSubdifferential f) from
    ⟨maximalMonotone_iff_mAccretive.mpr hm, hm⟩
  refine ⟨monotoneRelation_iff_accretive.mp (hilbertSubdifferential_monotone f), ?_⟩
  intro h hh
  exact Set.eq_univ_of_forall fun z =>
    ⟨proximalMap f h z, proximal_shift f hp hc hl h hh z⟩

theorem hilbertSubdifferential_resolvent (h : ℝ) (hh : 0 < h) (z : H) :
    resolvent (hilbertSubdifferential f) h z = proximalMap f h z ∧
    ∀ p : H, IsProximalMinimizer f h z p ↔ p = resolvent (hilbertSubdifferential f) h z := by
  have hm := (hilbertSubdifferential_maximal f hp hc hl).2
  have he := (resolvent_iff hm hh z _).mpr (proximal_shift f hp hc hl h hh z)
  refine ⟨he, fun p => ?_⟩
  rw [he]
  obtain ⟨_, hu, hmin, _⟩ :=
    VariationalNotes.ConvexAnalysis.proximal_finite_and_attained f hp hc hl h hh z
  exact ⟨fun hP => hu.unique hP hmin, fun e => e.symm ▸ hmin⟩

end FourVolumeAnalysis.AN09
