import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.TransGrowth
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.Defects
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CountingBridge
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereRationality
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch23.TwoOmissionsPunctureExtension
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem

open Set Filter D12Complex D12Complex.LocalQuotientsArithmetic
open scoped Topology Classical
namespace FourVolumeAnalysis.Nevanlinna

/-- If every fiber were finite, the reciprocal chart would omit two finite
values near zero and have no poles there except possibly at zero. -/
theorem exists_infinite_fiber {F : Map} (h : TranscendentalMeromorphic F) :
    ∃ a, Set.Infinite {z | F z = a} := by
  by_contra! hf
  have hF : ScalarMeromorphicOn univ F := h.1.1
  have avoid (a : RiemannSphere) : ∀ᶠ w in 𝓝[≠] (0 : ℂ), F w⁻¹ ≠ a := by
    have he : ∀ᶠ z in (cofinite : Filter ℂ), F z ≠ a := by
      simpa [Filter.eventually_cofinite] using hf a
    exact (inv_injective.tendsto_cofinite.eventually he).filter_mono (nhdsNE_le_cofinite _)
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhdsWithin_iff.mp
    ((avoid sphereInfty).and ((avoid (sphereFinite 0)).and (avoid (sphereFinite 1))))
  have hb' (w : ℂ) (hw : w ∈ puncturedDisk 0 R) :
      F w⁻¹ ≠ sphereInfty ∧ scalarFinitePart F w⁻¹ ≠ 0 ∧ scalarFinitePart F w⁻¹ ≠ 1 := by
    obtain ⟨hi,hz,ho⟩ := hb (a := w)
      ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hw.2,
       sub_ne_zero.mp (norm_pos_iff.mp hw.1)⟩
    refine ⟨hi, ?_⟩
    rcases sphere_eq_infty_or_finite (F w⁻¹) with he | ⟨c,he⟩
    · exact (hi he).elim
    simp only [scalarFinitePart, he, finiteCoordinate_sphereFinite]
    exact ⟨fun e => hz (he.trans (congrArg sphereFinite e)),
      fun e => ho (he.trans (congrArg sphereFinite e))⟩
  have ha : HolomorphicOn (puncturedDisk 0 R) (reciprocalPullback (scalarFinitePart F)) := by
    refine ⟨(isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const), fun w hw => ?_⟩
    exact (scalarMeromorphicOn_finite_analytic univ F hF _ trivial (hb' w hw).1).differentiableAt.comp w
      (differentiableAt_inv (sub_ne_zero.mp (norm_pos_iff.mp hw.1)))
  have hm : MeromorphicAt (reciprocalPullback (scalarFinitePart F)) 0 := by
    rcases TwoOmissionsPunctureExtension.two_omissions_puncture_extension 0 R _ 0 1 hR ha
      zero_ne_one (fun w hw => (hb' w hw).2.1) (fun w hw => (hb' w hw).2.2) with hr | hp
    · exact SingularityGrowth.meromorphic_of_removable hr
    exact ((SingularityGrowth.pole_iff_order_neg ⟨R,hR,ha⟩).mp hp).1
  obtain ⟨Q,hQ,hg⟩ := SphereRationality.clear_finite_poles F hF (hf sphereInfty)
  obtain ⟨P,hP⟩ := SphereRationality.polynomial_of_entire_reciprocal_meromorphic _ hg
    ((SphereRationality.polynomial_reciprocal_meromorphic Q).fun_mul hm)
  apply h.2
  refine ⟨P,Q,hQ,funext fun a => (scalar_eq_fill univ F hF (mem_univ a)).trans
    (fill_congr _ _ a ?_)⟩
  filter_upwards [(Polynomial.eventually_eval_ne_zero_cofinite hQ).filter_mono
    (nhdsNE_le_cofinite a)] with z hz
  exact (eq_div_iff hz).mpr ((mul_comm _ _).trans (hP z))

private lemma logCounting_le_top (f : ℂ → ℂ) (r : ℝ) :
    ValueDistribution.logCounting f ⊤ r ≤ ValueDistribution.characteristic f ⊤ r :=
  le_add_of_nonneg_left (ValueDistribution.proximity_nonneg r)

/-- The additive constant depends on the map and the chosen value only. -/
private lemma count_bound {F : Map} (hF : ScalarMeromorphicOn univ F) (a : RiemannSphere) :
    ∃ C : ℝ, ∀ r : ℝ, 1 ≤ r → counting F a r ≤ characteristic F r + C := by
  let f := scalarFinitePart F
  have hf : Meromorphic f := fun z => scalar_meromorphicAt univ F hF z trivial
  rcases sphere_eq_infty_or_finite a with rfl | ⟨b,rfl⟩
  · refine ⟨0, fun r hr => ?_⟩
    obtain ⟨hp,_,ht⟩ := CountingBridge.counts F hF r hr
    change Expected.counting F sphereInfty r ≤ Expected.characteristic F r + 0
    rw [hp,ht,add_zero]
    exact logCounting_le_top f r
  let g := f - fun _ => b
  have hg : Meromorphic g := fun z => (hf z).sub analyticAt_const.meromorphicAt
  refine ⟨Real.posLog ‖b‖ + Real.log 2 - Real.log ‖meromorphicTrailingCoeffAt g 0‖, fun r hr => ?_⟩
  obtain ⟨_,hc,ht⟩ := CountingBridge.counts F hF r hr
  change Expected.counting F (sphereFinite b) r ≤ Expected.characteristic F r + _
  rw [hc b,ht,ValueDistribution.logCounting_coe_eq_logCounting_sub_const_zero,
    ← ValueDistribution.logCounting_inv]
  refine (logCounting_le_top g⁻¹ r).trans ?_
  have hi := ValueDistribution.characteristic_sub_characteristic_inv_of_ne_zero hg
    (show r ≠ 0 by linarith)
  have hs := (abs_le.mp
    (ValueDistribution.abs_characteristic_sub_characteristic_shift_le (a₀ := b) (r := r) hf)).1
  change _ ≤ ValueDistribution.characteristic f ⊤ r - ValueDistribution.characteristic g ⊤ r at hs
  change _ ≤ ValueDistribution.characteristic f ⊤ r + _
  linarith

private lemma weight_lower (z : ℂ) :
    ∀ᶠ r : ℝ in atTop, Real.log r / 2 ≤ weight r z := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ‖z‖,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2 * Real.log ‖z‖))] with r hr hz hl
  have hp : 0 < r := by linarith
  change 2 * Real.log ‖z‖ ≤ Real.log r at hl
  unfold weight Expected.weight
  split
  · linarith [Real.log_nonneg hr]
  · rename_i hn
    rw [Real.log_div hp.ne' (norm_ne_zero_iff.mpr hn)]
    linarith

private lemma count_lower {F : Map} (hF : NonconstantMap F) {a : RiemannSphere}
    (s : Finset ℂ) (hs : ↑s ⊆ {z | F z = a}) :
    ∀ᶠ r : ℝ in atTop, s.card * (Real.log r / 2) ≤ counting F a r := by
  have hw : ∀ᶠ r : ℝ in atTop, ∀ z ∈ s, Real.log r / 2 ≤ weight r z :=
    (eventually_all_finset s).mpr fun z _ => weight_lower z
  filter_upwards [hw, eventually_ge_atTop 1] with r hr hr1
  let v : ℂ → ℝ := fun z => (multiplicity F a z : ℝ) * weight r z
  let t := (finiteMultiplicity F hF.1 a r).toFinset
  have ht : Function.support v ⊆ ↑(s ∪ t : Finset ℂ) := by
    intro z hz
    apply Finset.mem_union.mpr
    right
    apply ((finiteMultiplicity F hF.1 a r).mem_toFinset).mpr
    change (multiplicity F a z : ℝ) * weight r z ≠ 0 at hz
    constructor
    · by_contra hn
      have hnz : z ≠ 0 := by
        rintro rfl
        simp [show 0 ≤ r by linarith] at hn
      exact hz (by simp [weight, Expected.weight, hnz, hn])
    · intro he
      exact hz (by simp [multiplicity, he])
  change _ ≤ ∑ᶠ z, v z
  rw [finsum_eq_sum_of_support_subset v ht]
  calc
    _ = ∑ _z ∈ s, Real.log r / 2 := by simp
    _ ≤ ∑ z ∈ s, v z := by
      refine Finset.sum_le_sum fun z hz => (hr z hz).trans ?_
      have hm : 1 ≤ multiplicity F a z :=
        (CountingBridge.finiteFiber F a (Or.inl hF)).1 z (hs hz)
      exact le_mul_of_one_le_left (weight_nonneg r hr1 z) (by exact_mod_cast hm)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      (fun z _ _ => mul_nonneg (Nat.cast_nonneg _) (weight_nonneg r hr1 z))

/-- Growth used in the defect relation, on the full filter of large radii. -/
theorem transGrowth (F : Map) (h : TranscendentalMeromorphic F) :
    Tendsto (fun r : ℝ => characteristic F r / Real.log r) atTop atTop := by
  obtain ⟨a,ha⟩ := exists_infinite_fiber h
  obtain ⟨C,hC⟩ := count_bound h.1.1 a
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * (b + 1))
  obtain ⟨s,hs,hcard⟩ := ha.exists_subset_card_eq n
  filter_upwards [count_lower h.1 s hs, eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop C)] with r hlo hr hc
  rw [hcard] at hlo
  have hp := Real.log_pos hr
  change C ≤ Real.log r at hc
  apply (le_div_iff₀ hp).mpr
  linarith [hC r hr.le, mul_lt_mul_of_pos_right hn hp]

end FourVolumeAnalysis.Nevanlinna
