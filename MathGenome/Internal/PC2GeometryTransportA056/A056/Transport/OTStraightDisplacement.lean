import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTStraightDisplacement
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTInterpolation
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

open MeasureTheory
namespace A056.OT

variable {d : ℕ} {p : ℝ} {hp : 1 ≤ p}
  {μ ν : Pp (E d) p hp} {π : ProbabilityMeasure (E d × E d)}

theorem continuous_interpolatePoint (t : ℝ) :
    Continuous (interpolatePoint (d := d) t) :=
  by unfold interpolatePoint; fun_prop

theorem interpolationLaw_moment (h : π ∈ couplings μ.law ν.law) (t : unitInterval) :
    HasFiniteMoment p (interpolationLaw π t) := by
  have hp0 := zero_lt_one.trans_le hp
  have hn := (ENNReal.ofReal_pos.mpr hp0).ne'
  have aux (ρ : ProbabilityMeasure (E d)) :
      HasFiniteMoment p ρ ↔ MemLp (id : E d → E d) (ENNReal.ofReal p) ρ.toMeasure := by
    rw [euclideanMomentIff hp, ← integrable_norm_rpow_iff
      continuous_id.aestronglyMeasurable hn ENNReal.ofReal_ne_top]
    simp only [id_eq, ENNReal.toReal_ofReal hp0.le]
  have proj (f : E d × E d → E d) (hf : Measurable f)
      (hm : HasFiniteMoment p (π.map f)) :
      MemLp f (ENNReal.ofReal p) π.toMeasure := by
    rw [aux, ProbabilityMeasure.toMeasure_map,
      memLp_map_measure_iff continuous_id.aestronglyMeasurable hf.aemeasurable] at hm
    exact hm
  have h₁ := proj Prod.fst measurable_fst (by rw [h.1]; exact μ.2)
  have h₂ := proj Prod.snd measurable_snd (by rw [h.2]; exact ν.2)
  rw [aux, interpolationLaw, ProbabilityMeasure.toMeasure_map,
    memLp_map_measure_iff continuous_id.aestronglyMeasurable
      (continuous_interpolatePoint t).measurable.aemeasurable]
  exact (h₁.const_smul (1 - (t : ℝ))).add (h₂.const_smul (t : ℝ))

theorem dist_interpolatePoint (s t : ℝ) (z : E d × E d) :
    dist (interpolatePoint s z) (interpolatePoint t z) = |s - t| * dist z.1 z.2 := by
  have e : interpolatePoint s z - interpolatePoint t z = (s - t) • (z.2 - z.1) := by
    unfold interpolatePoint
    module
  rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm z.2]

private theorem upper (ho : IsPowerOptimal μ ν π)
    (γ : unitInterval → Pp (E d) p hp) (hl : ∀ t, (γ t).law = interpolationLaw π t)
    (s t : unitInterval) :
    Wp (γ s) (γ t) ≤ |(s : ℝ) - t| * Wp μ ν := by
  let f : E d × E d → E d × E d := fun z => (interpolatePoint s z, interpolatePoint t z)
  have hf : Measurable f := (continuous_interpolatePoint s).measurable.prodMk
    (continuous_interpolatePoint t).measurable
  have hc : π.map f ∈ couplings (γ s).law (γ t).law := by
    rw [hl, hl, interpolationLaw, interpolationLaw]
    apply mem_couplings_iff.mpr
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_fst hf,
      Measure.map_map measurable_snd hf]
    exact ⟨rfl, rfl⟩
  refine (wp_le_coupling hc).trans ?_
  have hi := couplingMoment hp (γ s).2 (γ t).2 hc
  rw [ProbabilityMeasure.toMeasure_map] at hi ⊢
  rw [MeasureTheory.integral_map hf.aemeasurable hi.aestronglyMeasurable]
  change (∫ z, dist (interpolatePoint s z) (interpolatePoint t z) ^ p ∂π.toMeasure) ^
    (1 / p) ≤ _
  simp_rw [dist_interpolatePoint, Real.mul_rpow (abs_nonneg _) dist_nonneg]
  have hI : 0 ≤ ∫ z, dist z.1 z.2 ^ p ∂π.toMeasure :=
    integral_nonneg fun _ => Real.rpow_nonneg dist_nonneg _
  rw [integral_const_mul, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) hI,
    ((isPowerOptimal_iff μ ν π).mp ho).2, one_div,
    Real.rpow_rpow_inv (abs_nonneg _) (zero_lt_one.trans_le hp).ne']

theorem straightDisplacement : Spec.straightDisplacement := by
  intro d p hp μ ν π ho
  let γ : unitInterval → Pp (E d) p hp :=
    fun t => ⟨interpolationLaw π t, interpolationLaw_moment (μ := μ) (ν := ν) ho.1 t⟩
  have h0 : γ 0 = μ := by
    apply Subtype.ext
    change interpolationLaw π 0 = μ.law
    have e : interpolatePoint (d := d) 0 = Prod.fst := by funext z; simp [interpolatePoint]
    simpa [interpolationLaw, e] using ho.1.1
  have h1 : γ 1 = ν := by
    apply Subtype.ext
    change interpolationLaw π 1 = ν.law
    have e : interpolatePoint (d := d) 1 = Prod.snd := by funext z; simp [interpolatePoint]
    simpa [interpolationLaw, e] using ho.1.2
  refine ⟨γ, fun _ => rfl, h0, h1, ?_⟩
  have hu := upper ho γ (fun _ => rfl)
  have ordered (s t : unitInterval) (hst : s ≤ t) :
      Wp (γ s) (γ t) = |(s : ℝ) - t| * Wp μ ν := by
    refine le_antisymm (hu s t) ?_
    have left := hu 0 s
    have right := hu t 1
    rw [h0, show ((0 : unitInterval) : ℝ) = 0 from rfl, zero_sub, abs_neg, abs_of_nonneg s.2.1] at left
    rw [h1, show ((1 : unitInterval) : ℝ) = 1 from rfl, abs_of_nonpos (sub_nonpos.mpr t.2.2)] at right
    rw [abs_of_nonpos (sub_nonpos.mpr (show (s : ℝ) ≤ (t : ℝ) from hst))]
    linarith only [left, right, wp_triangle μ (γ s) ν, wp_triangle (γ s) (γ t) ν]
  intro s t
  rcases le_total s t with h | h
  · exact ordered s t h
  · rw [wp_symm, abs_sub_comm]
    exact ordered t s h

end A056.OT
