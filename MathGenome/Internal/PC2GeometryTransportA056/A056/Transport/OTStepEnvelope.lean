import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTStepEnvelope
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Filter Set
open scoped Topology ENNReal

namespace A056.Transport
universe u
variable {Z : Type u} [MetricSpace Z] {F : Z → EReal} {x y : Z} {r : ℝ}

private theorem energy_le_cost (hr : 0 < r) :
    (F y).toReal ≤ stepCost F x r y :=
  le_add_of_nonneg_right (by positivity)

private theorem stepExists (h : IsEnergy F)
    (hc : ∀ c : ℝ, IsCompact {z | F z ≤ (c : EReal)}) (hx : F x ≠ ⊤)
    (hr : 0 < r) : ∃ y, StepMin F x r y := by
  let S := {z | F z ≤ ((F x).toReal : EReal)}
  have xs : x ∈ S := (EReal.coe_toReal hx (h.2 x)).ge
  have fin : ∀ z ∈ S, F z ≠ ⊤ := fun z hz =>
    ne_of_lt (lt_of_le_of_lt hz (EReal.coe_lt_top _))
  have hl : LowerSemicontinuousOn (fun z => (F z).toReal) S := by
    intro z hz a ha
    have ha' := EReal.coe_lt_coe_iff.mpr ha
    rw [EReal.coe_toReal (fin z hz) (h.2 z)] at ha'
    filter_upwards [(h.1 z a ha').filter_mono nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin] with w hw hwS
    apply EReal.coe_lt_coe_iff.mp
    rw [EReal.coe_toReal (fin w hwS) (h.2 w)]
    exact hw
  have hp : Continuous (fun z => dist x z ^ 2 / (2 * r)) := by fun_prop
  obtain ⟨y, hy, hm⟩ := (hl.add hp.continuousOn.lowerSemicontinuousOn).exists_isMinOn
    ⟨x, xs⟩ (hc _)
  refine ⟨y, fin y hy, fun z hz => ?_⟩
  by_cases hs : z ∈ S
  · exact hm hs
  have hle : stepCost F x r y ≤ stepCost F x r x := hm xs
  simp [stepCost] at hle
  refine hle.trans (le_trans ?_ (energy_le_cost hr))
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_toReal hz (h.2 z)]
  exact le_of_not_ge hs

theorem StepMin.value (hy : StepMin F x r y) :
    stepEnvelope F x r = stepCost F x r y := by
  apply IsLeast.csInf_eq
  refine ⟨⟨y, hy.1, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hy.2 z hz

private theorem stepBound (hn : ∀ z, 0 ≤ F z) (hx : F x ≠ ⊤)
    (hr : 0 < r) (hy : StepMin F x r y) :
    dist x y ^ 2 ≤ 2 * r * (F x).toReal := by
  have ht := hy.2 x hx
  simp [stepCost] at ht
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < 2 * r)]
  linarith [EReal.toReal_nonneg (hn y)]

private theorem stepSlope (hr : 0 < r) (hy : StepMin F x r y) :
    descendingSlope F y ≤ ENNReal.ofReal (dist x y / r) := by
  classical
  unfold descendingSlope
  rw [ite_eq_right hy.1]
  split
  · exact bot_le
  next h =>
    let : (𝓝[≠] y).NeBot := ⟨h⟩
    let g := fun z => ENNReal.ofReal (dist x y / r + dist y z / (2 * r))
    have hg : Continuous g := by
      unfold g
      exact ENNReal.continuous_ofReal.comp (by fun_prop)
    have ht : Tendsto g (𝓝[≠] y) (𝓝 (ENNReal.ofReal (dist x y / r))) := by
      simpa [g] using (hg.tendsto y).mono_left (nhdsWithin_le_nhds (s := {y}ᶜ))
    refine le_trans (limsup_le_limsup ?_) ht.limsup_eq.le
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    split
    · exact bot_le
    next hf =>
      have hd : 0 < dist y z := dist_pos.mpr (Ne.symm hz)
      rw [edist_dist, ← ENNReal.ofReal_div_of_pos hd]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ hd]
      have hm := hy.2 z hf
      unfold stepCost at hm
      have hsq := pow_le_pow_left₀ dist_nonneg (dist_triangle x y z) 2
      field_simp at hm ⊢
      nlinarith

private theorem stepDeriv (ex : ∀ t : ℝ, 0 < t → ∃ z, StepMin F x t z)
    (hr : 0 < r) (hy : StepMin F x r y)
    (hd : DifferentiableAt ℝ (stepEnvelope F x) r) :
    deriv (stepEnvelope F x) r = -(dist x y ^ 2) / (2 * r ^ 2) := by
  have hm : IsLocalMin (fun s => stepCost F x s y - stepEnvelope F x s) r := by
    filter_upwards [lt_mem_nhds hr] with s hs
    obtain ⟨z, hz⟩ := ex s hs
    simp only [hy.value, hz.value, sub_self, sub_nonneg]
    exact hz.2 y hy.1
  have hc : HasDerivAt (fun s => stepCost F x s y) (-(dist x y ^ 2) / (2 * r ^ 2)) r := by
    have h := (hasDerivAt_const r (dist x y ^ 2)).div
      ((hasDerivAt_id' r).const_mul 2) (by dsimp; positivity)
    convert (hasDerivAt_const r (F y).toReal).add h using 1
    · rfl
    · field_simp
      ring
  exact (sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hc.sub hd.hasDerivAt))).symm

private theorem stepLimit (h : IsEnergy F) (hn : ∀ z, 0 ≤ F z) (hx : F x ≠ ⊤)
    (ex : ∀ t : ℝ, 0 < t → ∃ z, StepMin F x t z) :
    Tendsto (stepEnvelope F x) (𝓝[>] 0) (𝓝 (F x).toReal) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have ha' := EReal.coe_lt_coe_iff.mpr ha
    rw [EReal.coe_toReal hx (h.2 x)] at ha'
    obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp (h.1 x a ha')
    have hc : Continuous (fun t : ℝ => 2 * t * (F x).toReal) := by fun_prop
    have hs := (hc.tendsto 0).eventually
      (gt_mem_nhds (show 2 * 0 * (F x).toReal < ε ^ 2 by simpa using pow_pos he 2))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hs] with t ht hsmall
    obtain ⟨z, hz⟩ := ex t ht
    have hd := lt_of_le_of_lt (stepBound hn hx ht hz) hsmall
    have hz' : z ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_comm]
      nlinarith
    rw [hz.value]
    refine lt_of_lt_of_le ?_ (energy_le_cost ht)
    apply EReal.coe_lt_coe_iff.mp
    rw [EReal.coe_toReal hz.1 (h.2 z)]
    exact hb hz'
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨z, hz⟩ := ex t ht
    rw [hz.value]
    exact lt_of_le_of_lt (hz.2 x hx) (by simpa [stepCost] using ha)

private theorem stepLip (hn : ∀ z, 0 ≤ F z) (hx : F x ≠ ⊤)
    (ex : ∀ t : ℝ, 0 < t → ∃ z, StepMin F x t z) :
    LocallyLipschitzOn (Ioi 0) (stepEnvelope F x) := by
  intro r hr
  change 0 < r at hr
  have hF := EReal.toReal_nonneg (hn x)
  let K := (F x).toReal / (r / 2)
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨⟨K, hk⟩, Ioi (r / 2), mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by linarith)), LipschitzOnWith.of_dist_le_mul ?_⟩
  have aux (s t : ℝ) (hs : r / 2 < s) (ht : r / 2 < t) :
      stepEnvelope F x s - stepEnvelope F x t ≤ K * dist s t := by
    have sp : 0 < s := by linarith
    have tp : 0 < t := by linarith
    obtain ⟨z, hz⟩ := ex t tp
    obtain ⟨w, hw⟩ := ex s sp
    have hp : dist x z ^ 2 / (2 * t) ≤ (F x).toReal := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * t), mul_comm]
      exact stepBound hn hx tp hz
    rw [hz.value, hw.value]
    calc
      _ ≤ stepCost F x s z - stepCost F x t z := sub_le_sub (hw.2 z hz.1) le_rfl
      _ = dist x z ^ 2 / (2 * t) / s * (t - s) := by unfold stepCost; field_simp; ring
      _ ≤ K * dist s t := by
        refine le_trans (mul_le_mul_of_nonneg_left (show t - s ≤ dist s t by rw [dist_comm, Real.dist_eq]; exact le_abs_self _) (by positivity)) ?_
        exact mul_le_mul_of_nonneg_right (div_le_div₀ hF hp (by positivity) hs.le) dist_nonneg
  intro s hs t ht
  rw [Real.dist_eq, abs_le]
  exact ⟨neg_le.mp (by rw [neg_sub, dist_comm]; exact aux t s ht hs), aux s t hs ht⟩

theorem stepEnvelopeTheorem : Expected.stepEnvelopeTheorem.{u} := by
  intro Z inst F x h hn hc hx
  have ex := fun (r : ℝ) (hr : 0 < r) => stepExists h hc hx hr
  refine ⟨ex, ?_, stepLimit h hn hx ex, stepLip hn hx ex⟩
  intro r hr y hy
  exact ⟨hy.value, stepBound hn hx hr hy, stepSlope hr hy, stepDeriv ex hr hy⟩

end A056.Transport
