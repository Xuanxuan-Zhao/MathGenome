import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SobolevBound
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SobolevMultiply
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.BeltramiFixedPoint
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory
open scoped ContDiff NNReal
namespace FourVolumeAnalysis.AN04

lemma MemPlaneH2.add {x y : PlaneL2} (hx : MemPlaneH2 x) (hy : MemPlaneH2 y) :
    MemPlaneH2 (x + y) := by
  apply (memLp_congr_ae (f := weightedFourier x + weightedFourier y)
    (g := weightedFourier (x + y)) ?_).mp (MemLp.add hx hy)
  filter_upwards [Lp.coeFn_add (planeFourier x) (planeFourier y)] with z hz
  simp only [Pi.add_apply, weightedFourier, map_add, hz, mul_add]

lemma MemPlaneH2.sub {x y : PlaneL2} (hx : MemPlaneH2 x) (hy : MemPlaneH2 y) :
    MemPlaneH2 (x - y) := by
  apply (memLp_congr_ae (f := weightedFourier x - weightedFourier y)
    (g := weightedFourier (x - y)) ?_).mp (MemLp.sub hx hy)
  filter_upwards [Lp.coeFn_sub (planeFourier x) (planeFourier y)] with z hz
  simp only [Pi.sub_apply, weightedFourier, map_sub, hz, mul_sub]

lemma diskSupport_of_ae {μ : ℂ → ℂ} {R : ℝ} (hm : Continuous μ)
    (hs : ∀ᵐ z ∂volume, z ∉ Metric.closedBall (0 : ℂ) R → μ z = 0) :
    tsupport μ ⊆ Metric.closedBall 0 R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  have ho := (Metric.isClosed_closedBall (x := (0 : ℂ)) (ε := R)).isOpen_compl
  have he : μ =ᵐ[volume.restrict (Metric.closedBall 0 R)ᶜ] fun _ => 0 :=
    (ae_restrict_iff' ho.measurableSet).mpr hs
  intro z hz
  by_contra hn
  exact hz (Measure.eqOn_open_of_ae_eq he ho hm.continuousOn continuousOn_const hn)

theorem beltrami_h2Bound : Expected.beltrami_h2Bound := by
  obtain ⟨C, hC, mult⟩ := SobolevMultiply.h2Multiply
  refine ⟨C, hC, ?_⟩
  intro R
  obtain ⟨D, hD, supp⟩ := SobolevMultiply.h2Support R
  refine ⟨D, hD, ?_⟩
  intro μ M hm hs hb hM hCM
  have ht := diskSupport_of_ae hm.continuous hs
  refine ⟨ht, ?_⟩
  have cp : HasCompactSupport μ :=
    (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_tsupport _) ht
  obtain ⟨a, ha, ha2, han⟩ := supp μ M hm ht hb
  have prod := mult μ M hm cp hb
  have p (x : PlaneH2) := prod (beurling x.val) ((memPlaneH2_beurling _).mpr x.property)
  choose b be bmem bn using p
  let F : PlaneH2 → PlaneH2 := fun x => ⟨a + b x, ha2.add (bmem x)⟩
  have evalF (x : PlaneH2) :
      ∀ᵐ z ∂volume, (F x).val z = μ z * (1 + beurling x.val z) := by
    filter_upwards [Lp.coeFn_add a (b x), ha, be x] with z hz ha' hb'
    simp only [F, hz, Pi.add_apply, ha', hb', mul_add, mul_one]
  obtain ⟨m, complete, hd, _⟩ := SobolevNorm.h2Complete
  let metric : MetricSpace PlaneH2 := m
  let comp : CompleteSpace PlaneH2 := complete
  let inh : Nonempty PlaneH2 := ⟨⟨a, ha2⟩⟩
  have hc : ContractingWith (1 / 2 : ℝ≥0) F := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    obtain ⟨w, hw, _, hn⟩ := prod (beurling (x.val - y.val))
      ((memPlaneH2_beurling _).mpr (x.property.sub y.property))
    have sub : beurling (x.val - y.val) = beurling x.val - beurling y.val := by
      rw [eq_sub_iff_add_eq, ← beurling_add, sub_add_cancel]
    have eq : (F x).val - (F y).val = w := by
      rw [sub] at hw
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (F x).val (F y).val, evalF x, evalF y, hw,
        Lp.coeFn_sub (beurling x.val) (beurling y.val)] with z hz hx hy hw' he
      simp only [hz, Pi.sub_apply, hx, hy, hw', he, ← mul_sub, add_sub_add_left_eq_sub]
    rw [hd, eq]
    rw [planeH2Norm_beurling, ← hd x y] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (by simpa using hCM) dist_nonneg)
  let h := ContractingWith.fixedPoint F hc
  have fix : F h = h := hc.fixedPoint_isFixedPt
  have he : ∀ᵐ z ∂volume, h.val z = μ z * (1 + beurling h.val z) := by
    simpa only [fix] using evalF h
  refine ⟨h.val, he, h.property, ?_, ?_⟩
  · let zero : PlaneH2 := ⟨0, by simpa using ha2.sub ha2⟩
    let A : PlaneH2 := ⟨a, ha2⟩
    have tri := dist_triangle h A zero
    have diff : h.val - a = b h := by
      have e : a + b h = h.val := congrArg PlaneH2.val fix
      rw [← e, add_sub_cancel_left]
    simp only [hd, A, zero, sub_zero, diff] at tri
    have bound := bn h
    rw [planeH2Norm_beurling] at bound
    have pos : 0 ≤ planeH2Norm h.val := ENNReal.toReal_nonneg
    have half := bound.trans (mul_le_mul_of_nonneg_right hCM pos)
    linarith
  · have hk : eLpNorm μ ⊤ volume < 1 := by
      rw [eLpNorm_exponent_top hm.continuous.aestronglyMeasurable]
      apply (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall hb.1)).trans_lt
      exact ENNReal.ofReal_lt_one.mpr (by linarith)
    obtain ⟨u, _, _, unique⟩ := beltrami_fixedPoint μ R hm.continuous.aemeasurable hs hk
    exact fun g hg => (unique g hg).trans (unique _ he).symm

end FourVolumeAnalysis.AN04
