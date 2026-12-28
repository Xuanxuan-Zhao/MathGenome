import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_06
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.Popcorn
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C04_02
import MathGenome.Internal.MultivariableAnalysis.D04.C06.ExceptionalSlices

noncomputable section
namespace FourVolumeAnalysis.AN02.Popcorn
open Set Classical D04 Darboux NullCovers ExceptionalSets ExceptionalSlices

private theorem fBounds (z : E 2) : 0 ≤ f z ∧ f z ≤ t (z 0) := by
  change 0 ≤ t (z 0) * (if ∃ q : ℚ, (q : ℝ) = z 1 then 1 else 0) ∧
    t (z 0) * (if ∃ q : ℚ, (q : ℝ) = z 1 then 1 else 0) ≤ t (z 0)
  split <;> simp [(bounds (z 0)).1]

private theorem squareIntegral : Integrable f square := by
  have hb : Bounded f square := by
    refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩
    · rintro _ ⟨z, _, rfl⟩
      exact (fBounds z).1
    · rintro _ ⟨z, _, rfl⟩
      exact (fBounds z).2.trans (bounds _).2
  apply (Integration.discontinuityCriterion (by decide) f square hb).mpr
  refine null_mono ?_ nullVertical
  rintro z ⟨hz, hd⟩
  exact ⟨hz, by_contra fun hi => hd (continuousF z hz hi)⟩

private abbrev row (x y : E 1) := f (productPoint x y)

private theorem rowBounded (x : E 1) : Bounded (row x) unitBox := by
  refine ⟨⟨0, ?_⟩, ⟨t (x 0), ?_⟩⟩
  · rintro _ ⟨y, _, rfl⟩
    exact (fBounds (productPoint x y)).1
  · rintro _ ⟨y, _, rfl⟩
    exact (fBounds (productPoint x y)).2

private theorem rowExtrema (x : E 1) (P : Grid unitBox) (c : CellIndex P) :
    cellInfimum (row x) P c = 0 ∧ cellSupremum (row x) P c = t (x 0) := by
  have hab := (P 0).strictMono (Fin.castSucc_lt_succ (i := c 0))
  have inside (a : ℝ) (ha : (P 0).point (c 0).castSucc < a)
      (hb : a < (P 0).point (c 0).succ) : scalarPoint a ∈ cell P c := by
    intro i
    fin_cases i
    exact ⟨ha.le, hb.le⟩
  have value (a : ℝ) : row x (scalarPoint a) =
      t (x 0) * (if ∃ q : ℚ, (q : ℝ) = a then 1 else 0) := by rfl
  obtain ⟨a, hi, ha, hb⟩ := exists_irrational_btwn hab
  obtain ⟨q, hq, hr⟩ := exists_rat_btwn hab
  constructor
  · apply le_antisymm
    · have h := cellInfimum_le _ (rowBounded x) P c (inside a ha hb)
      rwa [value, ite_eq_right (show ¬ ∃ r : ℚ, (r : ℝ) = a from hi), mul_zero] at h
    · apply le_csInf ((cell_nonempty P c).image (row x))
      rintro _ ⟨y, _, rfl⟩
      exact (fBounds (productPoint x y)).1
  · apply le_antisymm
    · apply csSup_le ((cell_nonempty P c).image (row x))
      rintro _ ⟨y, _, rfl⟩
      exact (fBounds (productPoint x y)).2
    · have h := le_cellSupremum _ (rowBounded x) P c (inside q hq hr)
      rwa [value, ite_eq_left (show ∃ r : ℚ, (r : ℝ) = q from ⟨q, rfl⟩), mul_one] at h

private theorem rowIntegrals (x : E 1) :
    lowerIntegral (row x) unitBox = 0 ∧ upperIntegral (row x) unitBox = t (x 0) := by
  have hl : (lowerSum (row x) (Q := unitBox)) = fun _ => 0 := by
    funext P
    change (∑ c, cellInfimum (row x) P c * cellContent P c) = 0
    simp [(rowExtrema x P _).1]
  have hu : (upperSum (row x) (Q := unitBox)) = fun _ => t (x 0) := by
    funext P
    change (∑ c, cellSupremum (row x) P c * cellContent P c) = t (x 0)
    simp_rw [(rowExtrema x P _).2]
    rw [← Finset.mul_sum, content_partition, unitBox_content, mul_one]
  let _ : Nonempty (Grid unitBox) := grid_exists unitBox
  change sSup (range (lowerSum (row x) (Q := unitBox))) = 0 ∧
    sInf (range (upperSum (row x) (Q := unitBox))) = t (x 0)
  rw [hl, hu, range_const, range_const, csSup_singleton, csInf_singleton]
  exact ⟨rfl, rfl⟩

private theorem ordinary (x : E 1) (hx : x ∉ rationalUnit) (h : x ∈ carrier unitBox) :
    Integrable (row x) unitBox := by
  refine ⟨rowBounded x, (rowIntegrals x).1.trans ?_⟩
  exact ((rowIntegrals x).2.trans (t_irr _ (fun hr => hx ⟨hr, h 0⟩))).symm

private theorem exceptional : exceptionalSet unitBox unitBox f = rationalUnit := by
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    exact by_contra fun h => hn (ordinary x h hx)
  · intro hx
    refine ⟨rationalUnit_subset_unitBox hx, fun h => ?_⟩
    have he : lowerIntegral (row x) unitBox = upperIntegral (row x) unitBox := h.2
    rw [(rowIntegrals x).1, (rowIntegrals x).2] at he
    exact ((positive _).mpr hx.1).ne he

theorem denseExceptionalSlices :
  Bounded f square ∧ Integrable f square ∧
  (∀ x ∈ carrier unitBox, lowerSlice f unitBox x = 0 ∧
    upperSlice f unitBox x = t (x 0)) ∧
  exceptionalSet unitBox unitBox f = rationalUnit ∧
  Null rationalUnit ∧ carrier unitBox ⊆ closure rationalUnit ∧
  (∀ x ∈ carrier unitBox, ∀ h : Integrable (fun y => f (productPoint x y)) unitBox,
    integral (fun y => f (productPoint x y)) unitBox h = 0) ∧
  (∀ g : E 1 → ℝ,
    (∀ x ∈ exceptionalSet unitBox unitBox f, g x = 1) →
    (∀ x ∈ carrier unitBox, ∀ h : Integrable (fun y => f (productPoint x y)) unitBox,
      g x = integral (fun y => f (productPoint x y)) unitBox h) →
    ¬ Integrable g unitBox) := by
  refine ⟨squareIntegral.1, squareIntegral, fun x _ => rowIntegrals x, exceptional,
    rationalUnit_null, unitBox_subset_closure_rationalUnit,
    fun x _ _ => (rowIntegrals x).1, ?_⟩
  intro g hone hkeep hg
  rw [exceptional] at hone
  apply dirichlet_not_integrable
  refine (integrable_congr_on (Q := unitBox) (f := g) (g := dirichlet) ?_).mp hg
  intro x hx
  by_cases hr : x ∈ rationalUnit
  · simp [hone x hr, dirichlet, Specs.D04.C06.ExceptionalSets.Model.dirichlet, hr]
  · rw [dirichlet_eq_zero_off x hr]
    exact (hkeep x hx (ordinary x hr hx)).trans (rowIntegrals x).1

end FourVolumeAnalysis.AN02.Popcorn
