import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MEntrySet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M135
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace YeChenExp

open private measurable_orbitLogModulus measurable_priorLogMax from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MGrid

local notation "area" => Specs.YeChenExp.Base.planeArea
local notation "Gap" => Specs.YeChenExp.MGaps.recordGap
local notation "F" => Specs.YeChenExp.Exp.f
local notation "IsLebesguePoint" => Specs.YeChenExp.Field.IsLebesguePoint

private theorem first_entry_estimate (c : Specs.YeChenExp.Exp.Parameter)
    {x : ℂ} {C s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hsx : s ≤ ‖x‖)
    (hcluster : MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (F c)^[n] x))
    (hgap : ∀ n : ℕ, 0 < n → Gap c n x ≤ C) :
    ∃ j : ℕ, 0 < j ∧ (∀ i < j, s ≤ ‖(F c)^[i] x‖) ∧
      Real.exp (-C) * s ≤ ‖(F c)^[j] x‖ ∧ ‖(F c)^[j] x‖ < s := by
  have hv : ∃ n : ℕ, ‖(F c)^[n] x‖ < s := by
    obtain ⟨n, hn⟩ := (hcluster.frequently (Metric.ball_mem_nhds (0 : ℂ) hs)).exists
    exact ⟨n, by simpa only [Metric.mem_ball, dist_zero_right] using hn⟩
  let j := Nat.find hv
  have hj : ‖(F c)^[j] x‖ < s := Nat.find_spec hv
  have hjpos : 0 < j := by
    by_contra! h
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero h
    rw [hj0, iterate_zero, id_eq] at hj
    exact (not_lt_of_ge hsx) hj
  have hprior : ∀ i < j, s ≤ ‖(F c)^[i] x‖ :=
    fun i hi => le_of_not_gt (Nat.find_min hv hi)
  have hmax : Specs.YeChenExp.MGaps.priorLogMax c j x ≤ -Real.log s := by
    unfold Specs.YeChenExp.MGaps.priorLogMax
    apply Finset.max'_le
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hy
    rcases hy with rfl | ⟨i, hi, rfl⟩
    · exact neg_nonneg.mpr (Real.log_nonpos hs.le hs₁)
    · exact neg_le_neg (Real.log_le_log hs (hprior i hi))
  have hjnorm : 0 < ‖(F c)^[j] x‖ :=
    norm_pos_iff.mpr (iterate_ne_zero c.property hjpos x)
  have hlog : -C + Real.log s ≤ Real.log ‖(F c)^[j] x‖ := by
    have hg := hgap j hjpos
    unfold Specs.YeChenExp.MGaps.recordGap Specs.YeChenExp.MGaps.orbitLogModulus at hg
    linarith
  refine ⟨j, hjpos, hprior, ?_, hj⟩
  rw [← Real.exp_log hs, ← Real.exp_add]
  simpa only [Real.exp_log hjnorm] using (Real.exp_le_exp.mpr hlog)

theorem exists_first_entry_set :
    Specs.YeChenExp.MEntrySet.exists_first_entry_set_type := by
  intro c μ S hc hinv hS hSpos hMarks
  obtain ⟨hμ, U, _, _, _, hnorm⟩ := hinv.1
  have hloc : LocallyIntegrable μ area := by
    apply (locallyIntegrable_const (μ := area) (1 : ℝ)).mono hμ.aestronglyMeasurable
    filter_upwards [hnorm] with x hx
    rw [hx]
    by_cases h : x ∈ U <;> simp [h]
  have hLeb : ∀ᵐ x ∂area, IsLebesguePoint μ x := by
    filter_upwards [ae_lebesgue_point μ hloc] with x hx
    refine ⟨⟨1, zero_lt_one, ?_⟩, hx⟩
    exact (hloc.integrableOn_isCompact (isCompact_closedBall x 1)).mono_set
      Metric.ball_subset_closedBall
  have hne : ∀ᵐ x : ℂ ∂area, x ≠ 0 := by
    rw [ae_iff]
    simp [Specs.YeChenExp.Base.planeArea]
  have hgood : ∀ᵐ x ∂(Measure.restrict area S),
      (x ∈ Specs.YeChenExp.Julia.J c ∧ ‖μ x‖ = 1 ∧
        MapClusterPt (0 : ℂ) atTop (fun n : ℕ => (F c)^[n] x)) ∧
      IsLebesguePoint μ x ∧ x ≠ 0 ∧
      ∃ C : ℝ, ∀ n : ℕ, 0 < n → Gap c n x ≤ C := by
    filter_upwards [hMarks, ae_restrict_of_ae hLeb, ae_restrict_of_ae hne,
      ae_restrict_of_ae (record_gaps_bounded_ae c μ hc hinv)] with x hx hl hn hg
    exact ⟨hx, hl, hn, hg hn hx.2.1⟩
  obtain ⟨K, hKS, hK, hKbounded, hKpos, hKgood⟩ :=
    exists_positive_compact_subset S _ hS hSpos hgood
  let ε (k : ℕ) := Real.exp (-(k : ℝ))
  let levels (k : ℕ) : Set ℂ :=
    K ∩ ({x | ε k ≤ ‖x‖} ∩ ⋂ n : ℕ, ⋂ (_ : 0 < n), {x | Gap c n x ≤ (k : ℝ)})
  have hcover : (⋃ k, levels k) = K := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      exact hk.1
    · intro x hx
      obtain ⟨_, _, hx₀, C, hC⟩ := hKgood x hx
      obtain ⟨k, hk⟩ := exists_nat_gt (max C (-Real.log ‖x‖))
      refine mem_iUnion.mpr ⟨k, hx, ?_, ?_⟩
      · change ε k ≤ ‖x‖
        rw [← Real.exp_log (norm_pos_iff.mpr hx₀)]
        apply Real.exp_le_exp.mpr
        have h := (le_max_right C (-Real.log ‖x‖)).trans hk.le
        linarith
      · exact mem_iInter.mpr fun n => mem_iInter.mpr fun hn =>
          (hC n hn).trans ((le_max_left _ _).trans hk.le)
  have hlevel : ∃ k, 0 < area (levels k) := by
    by_contra! h
    exact hKpos.ne' (hcover ▸ measure_iUnion_null fun k => nonpos_iff_eq_zero.mp (h k))
  obtain ⟨k, hk⟩ := hlevel
  have hE : MeasurableSet (levels k) := by
    refine hK.measurableSet.inter ((measurableSet_le measurable_const continuous_norm.measurable).inter ?_)
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_orbitLogModulus c n).sub (measurable_priorLogMax c n))
        measurable_const
  refine ⟨levels k, k, ε k, fun x hx => hKS hx.1, hE, hKbounded.subset (fun _ hx => hx.1),
    hk, Real.exp_pos _, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨hJ, hu, hcluster⟩, hL, _, _⟩ := hKgood x hx.1
    exact ⟨hJ, hu, hL, hcluster, hx.2.1, fun n hn => mem_iInter.mp (mem_iInter.mp hx.2.2 n) hn⟩
  · intro s hs hse x hx
    have he₁ : ε k ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg k))
    exact first_entry_estimate c hs (hse.le.trans he₁) (hse.le.trans hx.2.1)
      (hKgood x hx.1).1.2.2 (fun n hn => mem_iInter.mp (mem_iInter.mp hx.2.2 n) hn)

end YeChenExp
