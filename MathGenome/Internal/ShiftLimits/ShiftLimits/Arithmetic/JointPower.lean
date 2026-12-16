import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerData
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiftProperties
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.JointPower
import Mathlib.MeasureTheory.Measure.Portmanteau

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits

noncomputable section

abbrev powerRows := @JointPowerSpec.powerRows

private theorem powerRows_relation {f : Phase} {N : ℕ → ℕ+}
    (d : PositivePowerData f N) (j : ℕ) (h : ℤ) :
    (powerRows d j 0 h) ^ (d.power : ℕ) = powerRows d j 1 h * powerRows d j 2 h := by
  change f h.toNat ^ (d.power : ℕ) =
    powerBackground d j h.toNat * (f ^ (d.power : ℕ) * (powerBackground d j).conj) h.toNat
  simp only [Phase.conj, Phase.mul_eval, Phase.npow_eval, Phase.inv_eval]
  rw [mul_left_comm, mul_inv_cancel, mul_one]

private theorem component_shiftLimit {rows : ℕ → Fin 3 → Path Circle} {K : ℕ → ℕ+}
    {μ : JointLaw (fun _ : Fin 3 => Circle)}
    (hμ : IsShiftLimitAlong (fun j => jointPath (rows j)) K μ) (a : Fin 3) :
    IsShiftLimitAlong (fun j => rows j a) K (processMarginal a μ) := by
  refine ⟨hμ.1, ?_⟩
  have hcont : Continuous (componentPath a : JointPath (fun _ : Fin 3 => Circle) → Path Circle) :=
    continuous_pi fun i => (continuous_apply a).comp (continuous_apply i)
  have hpush (j : ℕ) :
      processMarginal a (empiricalLaw (jointPath (rows j)) (K j)) =
        empiricalLaw (rows j a) (K j) :=
    Subtype.ext (Measure.map_map (measurable_componentPath a) (measurable_shiftedRow _))
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2 hcont
  change Tendsto (fun j => processMarginal a (empiricalLaw (jointPath (rows j)) (K j)))
    atTop (𝓝 (processMarginal a μ)) at hm
  change Tendsto (fun j => empiricalLaw (rows j a) (K j)) atTop (𝓝 (processMarginal a μ))
  simpa only [hpush] using hm

private theorem power_relation_ae {f : Phase} {N : ℕ → ℕ+}
    (d : PositivePowerData f N) (s : ℕ → ℕ) (K : ℕ → ℕ+)
    (μ : JointLaw (fun _ : Fin 3 => Circle))
    (hμ : IsShiftLimitAlong (fun j => jointPath (powerRows d (s j))) K μ) :
    ∀ᵐ x ∂(μ : Measure (JointPath (fun _ : Fin 3 => Circle))),
      ∀ h : ℤ, (x h 0) ^ (d.power : ℕ) = x h 1 * x h 2 := by
  let S : Set (JointPath (fun _ : Fin 3 => Circle)) :=
    {x | ∀ h : ℤ, (x h 0) ^ (d.power : ℕ) = x h 1 * x h 2}
  have hS : IsClosed S := by
    rw [show S = ⋂ h : ℤ, {x : JointPath (fun _ : Fin 3 => Circle) |
        (x h 0) ^ (d.power : ℕ) = x h 1 * x h 2} by
      ext x
      simp [S]]
    refine isClosed_iInter fun h => ?_
    have hc (a : Fin 3) : Continuous (fun x : JointPath (fun _ : Fin 3 => Circle) => x h a) :=
      (continuous_apply a).comp (continuous_apply h)
    exact isClosed_eq ((hc 0).pow _) ((hc 1).mul (hc 2))
  have hmass (j : ℕ) :
      (empiricalLaw (jointPath (powerRows d (s j))) (K j) : Measure _) S = 1 := by
    rw [empiricalLaw, ProcessSpec.empiricalLaw, ProbabilityMeasure.map_apply' _
      (measurable_shiftedRow _).aemeasurable hS.measurableSet]
    have hp : shiftedRow (jointPath (powerRows d (s j))) ⁻¹' S = Set.univ :=
      Set.eq_univ_of_forall fun n h => powerRows_relation d (s j) ((n : ℤ) + h)
    rw [hp, measure_univ]
  have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ.2 hS
  simp only [hmass, limsup_const] at hle
  exact (mem_ae_iff_prob_eq_one hS.measurableSet).mpr (le_antisymm prob_le_one hle)

private theorem marginal_zero_empirical (v : Phase) (K : ℕ+) :
    marginal 0 (empiricalLaw v.circleExtend K) = phasePrefixLaw v K := by
  apply Subtype.ext
  change ((uniformPrefix K : Measure ℕ).map (shiftedRow v.circleExtend)).map
    (fun x : Path Circle => x 0) = (uniformPrefix K : Measure ℕ).map (fun n => v n)
  rw [Measure.map_map (measurable_pi_apply 0) (measurable_shiftedRow _)]
  congr 1

theorem jointPowerLimit : JointPowerSpec.jointPowerLimitStatement := by
  intro f N d s μ hμ
  have hc (a : Fin 3) := component_shiftLimit hμ a
  refine ⟨stationary_of_isShiftLimitAlong _ _ _ hμ, hc, power_relation_ae d s _ μ hμ, ?_⟩
  have hg := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hc 2).2
    (continuous_apply (0 : ℤ) : Continuous (fun x : Path Circle => x 0))
  change Tendsto (fun j => marginal 0 (empiricalLaw (powerResidual d (s j)).circleExtend
    (selectedCutoffs (.positive d) (s j)))) atTop (𝓝 (marginal 0 (processMarginal 2 μ))) at hg
  simp only [marginal_zero_empirical] at hg
  exact ((continuous_liftLaw d.power).tendsto _).comp hg

theorem exists_jointPower_subsequence : JointPowerSpec.jointPowerSubsequenceStatement := by
  intro f N d s hs hN
  have hK : Tendsto (fun j => (selectedCutoffs (.positive d) (s j) : ℕ)) atTop atTop :=
    (hN.comp d.approximation.strictMono_subsequence.tendsto_atTop).comp hs.tendsto_atTop
  obtain ⟨t, μ, ht, hμ, _, hkeep⟩ :=
    exists_jointShiftLimit_subsequence (fun j => powerRows d (s j))
      (selectedCutoffs (.positive d) ∘ s) hK
  refine ⟨t, μ, ht, hμ, hkeep, fun ν hν => ?_⟩
  exact tendsto_nhds_unique (jointPowerLimit d (s ∘ t) μ hμ).2.2.2
    (hν.comp ht.tendsto_atTop)

theorem exists_noPower_subsequence : JointPowerSpec.noPowerSubsequenceStatement := by
  intro f N hnone s hs hN
  obtain ⟨t, X, ht, hX, hstat⟩ :=
    exists_shiftLimit_subsequence (fun _ => f.circleExtend) (N ∘ s)
      (hN.comp hs.tendsto_atTop)
  refine ⟨t, X, ht, hX, hstat, tendsto_const_nhds, fun X' hX' => ?_, fun ν hν => ?_⟩
  · exact tendsto_nhds_unique hX.2 (hX'.2.comp ht.tendsto_atTop)
  · exact tendsto_nhds_unique tendsto_const_nhds hν

end

end ShiftLimits
