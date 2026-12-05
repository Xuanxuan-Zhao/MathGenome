import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.Cubes
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory
open scoped ENNReal

namespace AN06.Weighted

open AN06.Geometry

variable {d : ℕ}

/-- A locally Lebesgue-integrable function which is positive almost everywhere.
A real-valued representative assigns finite values on the exceptional null set. -/
def IsWeight (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < d ∧ LocallyIntegrable w volume ∧ ∀ᵐ x ∂volume, 0 < w x

/-- Lebesgue measure with density given by the weight. -/
noncomputable def weightMeasure (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity (fun x => ENNReal.ofReal (w x))

/-- The cube average of the weight, possibly infinite for a candidate density. -/
noncomputable def weightAverage (w : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) : ℝ≥0∞ :=
  (∫⁻ x in cubeSet Q, ENNReal.ofReal (w x)) / volume (cubeSet Q)

/-- The Hölder conjugate of a real exponent p > 1. -/
noncomputable def holderConjugate (p : ℝ) : ℝ :=
  p / (p - 1)

/-- The dual density for p > 1, computed by real powers. -/
noncomputable def dualWeight (p : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  w x ^ (-(1 / (p - 1)))

/-- The essential infimum over a cube with respect to Lebesgue measure. -/
noncomputable def cubeEssInf (w : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) : ℝ≥0∞ :=
  essInf (fun x => ENNReal.ofReal (w x)) (volume.restrict (cubeSet Q))

/-- The endpoint characteristic, given by the supremum of the cube ratios. -/
noncomputable def a1Characteristic (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ Q, weightAverage w Q / cubeEssInf w Q

/-- The Muckenhoupt characteristic for finite real p ≥ 1. -/
noncomputable def apCharacteristic (p : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  if p = 1 then a1Characteristic w
  else ⨆ Q, weightAverage w Q * (weightAverage (dualWeight p w) Q) ^ (p - 1)

/-- Membership in the Muckenhoupt class for finite real p ≥ 1. -/
def IsAp (p : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  1 ≤ p ∧ IsWeight w ∧ apCharacteristic p w < ⊤

/-- The extended strong weighted Lp seminorm. -/
noncomputable def weightedLpNorm {F : Type*} [ENorm F] [TopologicalSpace F]
    (p : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → F) : ℝ≥0∞ :=
  eLpNorm f (ENNReal.ofReal p) (weightMeasure w)

/-- The extended weak weighted Lp seminorm via strict positive level sets. -/
noncomputable def weightedWeakLpNorm {F : Type*} [ENorm F]
    (p : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d) → F) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 < t),
    ENNReal.ofReal t * (weightMeasure w {x | ENNReal.ofReal t < ‖f x‖ₑ}) ^ (1 / p)

variable {w : EuclideanSpace ℝ (Fin d) → ℝ}

theorem weightMeasure_apply (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    weightMeasure w s = ∫⁻ x in s, ENNReal.ofReal (w x) :=
  withDensity_apply' _ _

theorem weightAverage_eq_measure_div (w : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    weightAverage w Q = weightMeasure w (cubeSet Q) / volume (cubeSet Q) := by
  rw [weightMeasure_apply, weightAverage]

theorem IsWeight.ae_weightMeasure_eq (hw : IsWeight w) :
    ae (weightMeasure w) = ae volume := by
  have hm := hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hpos := hw.2.2.mono fun _ hx => (ENNReal.ofReal_pos.mpr hx).ne'
  exact le_antisymm (withDensity_absolutelyContinuous _ _).ae_le
    (withDensity_absolutelyContinuous' hm hpos).ae_le

private theorem cube_mem_nhds_center (Q : Cube d) :
    cubeSet Q ∈ nhds Q.1 := by
  have hr : 0 < (Q.2 : ℝ) / 2 := half_pos Q.2.property
  refine Filter.mem_of_superset (Metric.ball_mem_nhds Q.1 hr) fun x hx i => ?_
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hcoord := PiLp.norm_apply_le (x - Q.1) i
  exact (hcoord.trans hx.le)

private theorem volume_cube_pos (Q : Cube d) : 0 < volume (cubeSet Q) :=
  Measure.measure_pos_of_mem_nhds _ (cube_mem_nhds_center Q)

private theorem isCompact_cubeSet (Q : Cube d) : IsCompact (cubeSet Q) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  let r := (Q.2 : ℝ) / 2
  let box := {f : Fin d → ℝ | ∀ i, f i ∈ Set.Icc (Q.1 i - r) (Q.1 i + r)}
  have hbox : IsCompact box := isCompact_pi_infinite fun _ => isCompact_Icc
  have hset : cubeSet Q = e ⁻¹' box := by
    ext x
    change (∀ i, |x i - Q.1 i| ≤ r) ↔ ∀ i, Q.1 i - r ≤ x i ∧ x i ≤ Q.1 i + r
    refine forall_congr' fun i => ?_
    rw [abs_le]
    constructor <;> rintro ⟨hlo, hhi⟩ <;> constructor <;> linarith
  rw [hset]
  exact e.isCompact_preimage.mpr hbox

theorem IsWeight.weightAverage_pos (hw : IsWeight w) (Q : Cube d) : 0 < weightAverage w Q := by
  have hac : (volume : Measure (EuclideanSpace ℝ (Fin d))) ≪ weightMeasure w :=
    Measure.ae_le_iff_absolutelyContinuous.mp hw.ae_weightMeasure_eq.ge
  have hwQ : weightMeasure w (cubeSet Q) ≠ 0 :=
    fun h => (volume_cube_pos Q).ne' (hac h)
  rw [weightAverage_eq_measure_div]
  exact ENNReal.div_pos_iff.mpr ⟨hwQ, (isCompact_cubeSet Q).measure_lt_top.ne⟩

theorem IsWeight.weightAverage_lt_top (hw : IsWeight w) (Q : Cube d) : weightAverage w Q < ⊤ := by
  have hQ := hw.2.1.integrableOn_isCompact (isCompact_cubeSet Q)
  have hfinite : (∫⁻ x in cubeSet Q, ENNReal.ofReal (w x)) < ⊤ :=
    (lintegral_ofReal_le_lintegral_enorm w).trans_lt hQ.2
  exact ENNReal.div_lt_top hfinite.ne (volume_cube_pos Q).ne'

theorem cubeEssInf_lt_top (w : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    cubeEssInf w Q < ⊤ := by
  have : (ae (volume.restrict (cubeSet Q))).NeBot :=
    ae_restrict_neBot.mpr (volume_cube_pos Q).ne'
  have hle : ∀ᵐ x ∂volume.restrict (cubeSet Q), cubeEssInf w Q ≤ ENNReal.ofReal (w x) :=
    ae_essInf_le
  obtain ⟨x, hx⟩ := hle.exists
  exact hx.trans_lt ENNReal.ofReal_lt_top

/-- A finite constant dominates the endpoint characteristic exactly when it bounds every cube. -/
theorem a1Characteristic_le_iff (w : EuclideanSpace ℝ (Fin d) → ℝ) (_hw : IsWeight w)
    (C : ℝ≥0∞) (hC : C < ⊤) :
    a1Characteristic w ≤ C ↔ ∀ Q : Cube d, weightAverage w Q ≤ C * cubeEssInf w Q := by
  rw [a1Characteristic, iSup_le_iff]
  exact forall_congr' fun Q =>
    ENNReal.div_le_iff_le_mul (Or.inr hC.ne) (Or.inl (cubeEssInf_lt_top w Q).ne)

/-- Finite Ap characteristic for p > 1 implies local integrability of the dual density. -/
theorem IsAp.isWeight_dualWeight {p : ℝ} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : 1 < p) (hAp : IsAp p w) :
    IsWeight (dualWeight p w) := by
  have hw := hAp.2.1
  have hpos : ∀ᵐ x ∂volume, 0 < dualWeight p w x :=
    hw.2.2.mono fun _ hx => Real.rpow_pos_of_pos hx _
  have hm : AEStronglyMeasurable (dualWeight p w) volume :=
    (hw.2.1.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable
  refine ⟨hw.1, ?_, hpos⟩
  intro x
  let Q : Cube d := (x, ⟨1, zero_lt_one⟩)
  have hterm :
      weightAverage w Q * (weightAverage (dualWeight p w) Q) ^ (p - 1) < ⊤ := by
    have hle : weightAverage w Q * (weightAverage (dualWeight p w) Q) ^ (p - 1) ≤
        apCharacteristic p w := by
      rw [apCharacteristic, ite_eq_right hp.ne']
      exact le_iSup (fun R => weightAverage w R * (weightAverage (dualWeight p w) R) ^ (p - 1)) Q
    exact hle.trans_lt hAp.2.2
  have havg : weightAverage (dualWeight p w) Q ≠ ⊤ := by
    intro hinf
    rw [hinf, ENNReal.top_rpow_of_pos (sub_pos.mpr hp),
      ENNReal.mul_top (hw.weightAverage_pos Q).ne'] at hterm
    exact (lt_irrefl _ hterm)
  have hfinite : (∫⁻ y in cubeSet Q, ENNReal.ofReal (dualWeight p w y)) < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun hinf => havg ?_
    rw [weightAverage, ENNReal.div_eq_top]
    exact Or.inr ⟨hinf, (isCompact_cubeSet Q).measure_lt_top.ne⟩
  refine ⟨cubeSet Q, cube_mem_nhds_center Q, hm.restrict, ?_⟩
  change (∫⁻ y in cubeSet Q, ‖dualWeight p w y‖ₑ) < ⊤
  have hnorm : (fun y => ‖dualWeight p w y‖ₑ) =ᵐ[volume.restrict (cubeSet Q)]
      fun y => ENNReal.ofReal (dualWeight p w y) :=
    (ae_restrict_of_ae hpos).mono fun _ hy => Real.enorm_eq_ofReal hy.le
  rwa [lintegral_congr_ae hnorm]

end AN06.Weighted
