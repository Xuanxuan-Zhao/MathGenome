import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C05_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.NearOptimalMap
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MapDescent
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C05_01
import Mathlib.Topology.Order.IsLUB

open Filter Topology
namespace FourVolumeAnalysis.AN17

universe u v

theorem fixedBoundaryMinimax
    {K : Type u} {X : Type v} [MetricSpace K] [CompactSpace K] [Nonempty K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Set K} {g : C(↥B, X)} {J : X → ℝ} (hJ : ContDiff ℝ 1 J)
    (hb : B.Nonempty) (hc : IsClosed B) (ha : Nonempty (FixedBoundary B g))
    (gap : (⨆ b : B, J (g b)) < minimaxLevel J B g) :
    (∃ u : ℕ → X, Tendsto (fun n => J (u n)) atTop (𝓝 (minimaxLevel J B g)) ∧
      Tendsto (fun n => ‖fderiv ℝ J (u n)‖) atTop (𝓝 0)) ∧
    (PalaisSmaleAt J hJ (minimaxLevel J B g) → IsCriticalValue J hJ (minimaxLevel J B g)) := by
  let c := minimaxLevel J B g
  have bound : BddAbove (Set.range fun b : B => J (g b)) := by
    refine ⟨c, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact (minimaxLevel_finite hJ.continuous hb ha).2 b
  have approx (ε : ℝ) (he : 0 < ε) :
      ∃ x : X, c ≤ J x ∧ J x ≤ c + ε ∧ ‖fderiv ℝ J x‖ ≤ 2 * ε := by
    obtain ⟨γ, hlo, hhi, hmin⟩ := exists_nearOptimalMap hJ.continuous hb ha ε he
    have hgap (b : B) : J (g b) < maxEnergy J γ :=
      (le_ciSup bound b).trans_lt (gap.trans_le hlo)
    by_contra hn
    have large (q : K) (hq : J (γ.val q) = maxEnergy J γ) :
        2 * ε < ‖fderiv ℝ J (γ.val q)‖ := by
      apply lt_of_not_ge
      intro h
      exact hn ⟨γ.val q, hq.symm ▸ hlo, hq.symm ▸ hhi, h⟩
    obtain ⟨s, hs, η, hd, hm⟩ := mapDescent hJ hb hc γ he hgap large
    linarith [hmin η, mul_le_mul_of_nonneg_left hd he.le, mul_pos hs he]
  obtain ⟨ε, _, hpos, hzero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose u hu using fun n => approx (ε n) (hpos n)
  have hval : Tendsto (fun n => J (u n)) atTop (𝓝 c) := by
    have hupper : Tendsto (fun n => c + ε n) atTop (𝓝 c) := by
      simpa using hzero.const_add c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => (hu n).1) (fun n => (hu n).2.1)
  have hnorm : Tendsto (fun n => ‖fderiv ℝ J (u n)‖) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n => 2 * ε n) atTop (𝓝 0) := by
      simpa using hzero.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n => norm_nonneg _) (fun n => (hu n).2.2)
  refine ⟨⟨u, hval, hnorm⟩, fun hps => ?_⟩
  obtain ⟨φ, x, hφ, hx⟩ := hps u hval hnorm
  refine ⟨x, tendsto_nhds_unique ((hJ.continuous.tendsto x).comp hx)
    (hval.comp hφ.tendsto_atTop), ?_⟩
  exact norm_eq_zero.mp (tendsto_nhds_unique
    (((hJ.continuous_fderiv one_ne_zero).tendsto x).comp hx).norm
    (hnorm.comp hφ.tendsto_atTop))

end FourVolumeAnalysis.AN17
