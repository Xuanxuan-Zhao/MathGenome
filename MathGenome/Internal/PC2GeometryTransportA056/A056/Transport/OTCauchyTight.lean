import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTCauchyTight

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace A056.OT

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
  [Nonempty X] [MeasurableSpace X] [BorelSpace X] {p : ℝ} {hp : 1 ≤ p}

private theorem transfer_mass (μ ν : Pp X p hp) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hw : Wp μ ν < (r ^ p * a) ^ p⁻¹)
    {K H : Set X} (hk : IsCompact K) (hh : IsClosed H)
    (near : ∀ x y, y ∈ K → dist x y < r → x ∈ H)
    (hm : ν.law.toMeasure Kᶜ ≤ ENNReal.ofReal a) :
    μ.law.toMeasure Hᶜ ≤ ENNReal.ofReal (a + a) := by
  obtain ⟨π, hc, he⟩ := wp_attained μ ν
  have hp0 := zero_lt_one.trans_le hp
  let B := {z : X × X | r ^ p ≤ dist z.1 z.2 ^ p}
  have hb : π.toMeasure B ≤ ENNReal.ofReal a := by
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) ha.le).mpr
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hr p)
    have hi := couplingMoment hp μ.2 ν.2 hc
    have hn : 0 ≤ᵐ[π.toMeasure] (fun z : X × X => dist z.1 z.2 ^ p) :=
      Eventually.of_forall fun _ => Real.rpow_nonneg dist_nonneg _
    refine (mul_meas_ge_le_integral_of_nonneg hn hi (r ^ p)).trans ?_
    rw [← he, one_div] at hw
    exact (Real.rpow_lt_rpow_iff (integral_nonneg_of_ae hn)
      (mul_nonneg (Real.rpow_nonneg hr.le _) ha.le) (inv_pos.mpr hp0)).mp hw |>.le
  obtain ⟨h₁,h₂⟩ := mem_couplings_iff.mp hc
  rw [← h₁, Measure.map_apply measurable_fst hh.measurableSet.compl,
    ENNReal.ofReal_add ha.le ha.le]
  rw [← h₂, Measure.map_apply measurable_snd hk.measurableSet.compl] at hm
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add hb hm))
  intro z hz
  by_cases hy : z.2 ∈ K
  · exact Or.inl (Real.rpow_le_rpow hr.le (le_of_not_gt fun h => hz (near _ _ hy h)) hp0.le)
  · exact Or.inr hy

private theorem uniform_cover (μ : ℕ → Pp X p hp)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, Wp (μ m) (μ n) < ε)
    (r a : ℝ) (hr : 0 < r) (ha : 0 < a) :
    ∃ F : Set X, F.Finite ∧ ∀ j, (μ j).law.toMeasure (⋃ x ∈ F, closedBall x (r+r))ᶜ
      ≤ ENNReal.ofReal a := by
  have hd := half_pos ha
  obtain ⟨N,hN⟩ := hc ((r ^ p * (a/2)) ^ p⁻¹) (by positivity)
  let S := (fun n => (μ n).law) '' Iic N
  have hs : S.Finite := (finite_Iic N).image _
  obtain ⟨K,hk,hK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_of_isCompact_closure (S := S) (by
      rw [hs.isClosed.closure_eq]
      exact hs.isCompact)) _ (ENNReal.ofReal_pos.mpr hd)
  obtain ⟨F,hf,hF⟩ := Metric.totallyBounded_iff.mp hk.totallyBounded r hr
  refine ⟨F,hf,fun j => ?_⟩
  have hw : Wp (μ j) (μ (min j N)) < (r ^ p * (a/2)) ^ p⁻¹ := by
    rcases le_total j N with h|h
    · rw [min_eq_left h, (wp_eq_zero_iff _ _).mpr rfl]
      positivity
    · rw [min_eq_right h]
      exact hN j h N le_rfl
  have hmass := hK _ ⟨(μ (min j N)).law, ⟨min j N, mem_Iic.mpr (min_le_right j N), rfl⟩, rfl⟩
  apply le_trans (transfer_mass _ _ hr hd hw hk (hf.isClosed_biUnion
    (fun x _ => isClosed_closedBall)) ?_ hmass)
  · rw [add_halves]
  intro x y hy hxy
  obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hF hy)
  exact mem_iUnion₂.mpr ⟨z,hz,mem_closedBall.mpr
    ((dist_triangle x y z).trans (add_le_add hxy.le (mem_ball.mp hyz).le))⟩

theorem wpCauchyTight : Spec.wpCauchyTight := by
  intro X _ _ _ _ _ _ p hp μ hc
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨a,ha,hs⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  let r := fun k : ℕ => (1/2 : ℝ) ^ k
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose F hf hm using fun k => uniform_cover μ hc (r k) (a k)
    (by unfold r; positivity) (by exact_mod_cast ha k)
  let H := fun k => ⋃ x ∈ F k, closedBall x (r k + r k)
  have ht : TotallyBounded (⋂ k, H k) := by
    apply Metric.totallyBounded_iff.mpr
    intro δ hδ
    obtain ⟨k,hk⟩ := (hr.eventually_lt_const (half_pos hδ)).exists
    refine ⟨F k,hf k,(iInter_subset H k).trans ?_⟩
    exact iUnion₂_mono fun x _ => closedBall_subset_ball (by linarith)
  have hclosed : IsClosed (⋂ k, H k) :=
    isClosed_iInter fun k => (hf k).isClosed_biUnion fun _ _ => isClosed_closedBall
  refine ⟨_,ht.isCompact_of_isClosed hclosed,?_⟩
  rintro _ ⟨j,rfl⟩
  rw [compl_iInter]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum ?_).trans hs.le)
  intro k
  simpa only [ENNReal.ofReal_coe_nnreal] using hm k j

end A056.OT
