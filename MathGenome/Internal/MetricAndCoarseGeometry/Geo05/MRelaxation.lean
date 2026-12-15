import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCheeger
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Semicontinuity.Basic

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (m : Measure X) [IsProbabilityMeasure m]

private noncomputable def ballEnergyInf (v : Lp ℝ 2 m) (δ : ℝ) : ℝ≥0∞ :=
  ⨅ (f : RealLipschitz X) (_ : dist (lipschitzToL2 m f) v < δ), lipschitzEnergy m f

/-- The lower envelope of the Lipschitz energies obtained from open (L^2) balls. -/
noncomputable def cheegerBallRelaxation (v : Lp ℝ 2 m) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ), ballEnergyInf m v δ

private theorem ballEnergyInf_le_relaxation (v : Lp ℝ 2 m) {δ : ℝ} (hδ : 0 < δ) :
    ballEnergyInf m v δ ≤ cheegerBallRelaxation m v :=
  le_iSup_of_le δ (le_iSup (fun _ : 0 < δ => ballEnergyInf m v δ) hδ)

private theorem ballEnergyInf_le_energy {v : Lp ℝ 2 m} {δ : ℝ} (f : RealLipschitz X)
    (hf : dist (lipschitzToL2 m f) v < δ) : ballEnergyInf m v δ ≤ lipschitzEnergy m f :=
  iInf_le_of_le f (iInf_le (fun _ : dist (lipschitzToL2 m f) v < δ => lipschitzEnergy m f) hf)

private theorem ballRelaxation_le_energy (f : RealLipschitz X) :
    cheegerBallRelaxation m (lipschitzToL2 m f) ≤ lipschitzEnergy m f :=
  iSup₂_le fun δ hδ => ballEnergyInf_le_energy m f (by simpa using hδ)

private theorem ballRelaxation_le_liminf {v : Lp ℝ 2 m} {f : ℕ → RealLipschitz X}
    (hf : Tendsto (fun n => lipschitzToL2 m (f n)) atTop (𝓝 v)) :
    cheegerBallRelaxation m v ≤ liminf (fun n => lipschitzEnergy m (f n)) atTop := by
  refine iSup₂_le fun δ hδ => le_liminf_of_le ?_ ?_
  · isBoundedDefault
  exact (Metric.tendsto_nhds.mp hf δ hδ).mono fun n hn => ballEnergyInf_le_energy m (f n) hn

private theorem lowerSemicontinuous_ballRelaxation :
    LowerSemicontinuous (cheegerBallRelaxation m) := by
  intro v a ha
  change a < ⨆ (δ : ℝ) (_ : 0 < δ), ballEnergyInf m v δ at ha
  obtain ⟨δ, haδ⟩ := lt_iSup_iff.mp ha
  obtain ⟨hδ, haδ⟩ := lt_iSup_iff.mp haδ
  have hhalf : 0 < δ / 2 := half_pos hδ
  filter_upwards [Metric.ball_mem_nhds v hhalf] with w hw
  refine haδ.trans_le (le_trans ?_ (ballEnergyInf_le_relaxation m w hhalf))
  refine le_iInf fun f => le_iInf fun hf => ballEnergyInf_le_energy m f ?_
  calc
    dist (lipschitzToL2 m f) v ≤ dist (lipschitzToL2 m f) w + dist w v :=
      dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add hf hw
    _ = δ := add_halves δ

private theorem exists_ballRelaxation_recovery (v : Lp ℝ 2 m)
    (hv : cheegerBallRelaxation m v < ⊤) :
    ∃ f : ℕ → RealLipschitz X,
      Tendsto (fun n => lipschitzToL2 m (f n)) atTop (𝓝 v) ∧
      Tendsto (fun n => lipschitzEnergy m (f n)) atTop (𝓝 (cheegerBallRelaxation m v)) := by
  obtain ⟨δ, -, hδ, hδlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨b, -, hb, hblim⟩ := exists_seq_strictAnti_tendsto' hv
  have hex (n : ℕ) : ∃ f : RealLipschitz X,
      dist (lipschitzToL2 m f) v < δ n ∧ lipschitzEnergy m f < b n := by
    have hlt : ballEnergyInf m v (δ n) < b n :=
      (ballEnergyInf_le_relaxation m v (hδ n)).trans_lt (hb n).1
    obtain ⟨f, hlt⟩ := iInf_lt_iff.mp hlt
    obtain ⟨hf, hlt⟩ := iInf_lt_iff.mp hlt
    exact ⟨f, hf, hlt⟩
  choose f hdist henergy using hex
  have hf : Tendsto (fun n => lipschitzToL2 m (f n)) atTop (𝓝 v) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    exact ((tendsto_order.mp hδlim).2 ε hε).mono fun n hn => (hdist n).trans hn
  refine ⟨f, hf, tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩⟩
  · exact (hf.eventually (lowerSemicontinuous_ballRelaxation m v a ha)).mono fun n hn =>
      hn.trans_le (ballRelaxation_le_energy m (f n))
  · exact ((tendsto_order.mp hblim).2 a ha).mono fun n hn => (henergy n).trans hn

theorem cheegerEnergy_eq_ballRelaxation (v : Lp ℝ 2 m) :
    cheegerEnergy m v = cheegerBallRelaxation m v := by
  apply le_antisymm
  · by_cases hv : cheegerBallRelaxation m v = ⊤
    · rw [hv]
      exact le_top
    obtain ⟨f, hf, hE⟩ := exists_ballRelaxation_recovery m v (lt_top_iff_ne_top.mpr hv)
    exact iInf_le_of_le f (iInf_le_of_le hf hE.liminf_eq.le)
  · exact le_iInf fun f => le_iInf fun hf => ballRelaxation_le_liminf m hf

theorem lowerSemicontinuous_cheegerEnergy : LowerSemicontinuous (cheegerEnergy m) := by
  rw [funext (cheegerEnergy_eq_ballRelaxation m)]
  exact lowerSemicontinuous_ballRelaxation m

theorem cheegerEnergy_le_lipschitzEnergy (f : RealLipschitz X) :
    cheegerEnergy m (lipschitzToL2 m f) ≤ lipschitzEnergy m f := by
  rw [cheegerEnergy_eq_ballRelaxation]
  exact ballRelaxation_le_energy m f

theorem le_cheegerEnergy_of_lowerSemicontinuous (F : Lp ℝ 2 m → ℝ≥0∞)
    (hF : LowerSemicontinuous F)
    (hle : ∀ f : RealLipschitz X, F (lipschitzToL2 m f) ≤ lipschitzEnergy m f)
    (v : Lp ℝ 2 m) : F v ≤ cheegerEnergy m v := by
  rw [cheegerEnergy_eq_ballRelaxation]
  apply le_of_forall_lt_imp_le_of_dense
  intro a ha
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hF v a ha)
  exact le_trans (le_iInf fun f => le_iInf fun hf => (hball (lipschitzToL2 m f) hf).le.trans (hle f))
    (ballEnergyInf_le_relaxation m v hδ)

theorem exists_cheegerEnergy_recovery (v : Lp ℝ 2 m) (hv : cheegerEnergy m v < ⊤) :
    ∃ f : ℕ → RealLipschitz X,
      Tendsto (fun n => lipschitzToL2 m (f n)) atTop (𝓝 v) ∧
      Tendsto (fun n => lipschitzEnergy m (f n)) atTop (𝓝 (cheegerEnergy m v)) := by
  rw [cheegerEnergy_eq_ballRelaxation] at hv ⊢
  exact exists_ballRelaxation_recovery m v hv

end Geo05
