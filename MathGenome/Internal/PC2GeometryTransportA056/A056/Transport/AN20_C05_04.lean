import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C05_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01

open MeasureTheory A056.Transport
open scoped unitInterval ENNReal
noncomputable section
namespace A056.OT
open Spec (twoAtomLaw)

private lemma atomInt {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    {f : X → ℝ} {x : X} {a : ℝ} :
    Integrable f (ENNReal.ofReal a • Measure.dirac x) :=
  (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

private def curve (t : I) : Pp ℝ 1 le_rfl :=
  ⟨⟨twoAtomLaw t, ⟨by
    simp [twoAtomLaw, ← ENNReal.ofReal_add (sub_nonneg.mpr t.2.2) t.2.1]⟩⟩,
    0, atomInt.add_measure atomInt⟩

private lemma fromZero (t : I) : Wp (curve t) (curve 0) = (t : ℝ) := by
  obtain ⟨δ, hδ, h⟩ := wp_dirac (curve t) 0
  have e : δ = curve 0 := by
    apply Subtype.ext
    apply ProbabilityMeasure.toMeasure_injective
    change δ.law.toMeasure = twoAtomLaw 0
    simp [hδ, twoAtomLaw]
  rw [e, Real.rpow_one] at h
  rw [h]
  change (∫ x, dist (0 : ℝ) x ^ (1 : ℝ) ∂twoAtomLaw t) = _
  unfold twoAtomLaw
  rw [integral_add_measure atomInt atomInt]
  simp [integral_smul_measure, ENNReal.toReal_ofReal t.2.1]

private lemma ordered (s t : I) (hst : s ≤ t) :
    Wp (curve s) (curve t) = (t : ℝ) - (s : ℝ) := by
  have ha := sub_nonneg.mpr t.2.2
  have hb : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr hst
  have hc := s.2.1
  let m : Measure (ℝ × ℝ) :=
    ENNReal.ofReal (1 - (t : ℝ)) • Measure.dirac (0,0) +
    ENNReal.ofReal ((t : ℝ) - s) • Measure.dirac (0,1) +
    ENNReal.ofReal (s : ℝ) • Measure.dirac (1,1)
  have a : m.map Prod.fst = twoAtomLaw s := by
    simp only [m, Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_dirac,
      ← add_smul, ← ENNReal.ofReal_add ha hb, twoAtomLaw]
    rw [show 1 - (t : ℝ) + (t - s) = 1 - s by ring]
  have b : m.map Prod.snd = twoAtomLaw t := by
    simp only [m, Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_dirac,
      add_assoc, ← add_smul, ← ENNReal.ofReal_add hb hc, sub_add_cancel, twoAtomLaw]
  let π : ProbabilityMeasure (ℝ × ℝ) := ⟨m, ⟨by
    change m (Prod.fst ⁻¹' (Set.univ : Set ℝ)) = 1
    rw [← Measure.map_apply measurable_fst MeasurableSet.univ, a]
    exact measure_univ (μ := (curve s).law.toMeasure)⟩⟩
  have hp : π ∈ couplings (curve s).law (curve t).law :=
    mem_couplings_iff.mpr ⟨a,b⟩
  apply le_antisymm
  · refine (wp_le_coupling (μ := curve s) (ν := curve t) hp).trans ?_
    simp only [one_div, inv_one, Real.rpow_one]
    change (∫ z : ℝ × ℝ, dist z.1 z.2 ∂m) ≤ _
    unfold m
    rw [integral_add_measure (atomInt.add_measure atomInt) atomInt,
      integral_add_measure atomInt atomInt]
    simp [integral_smul_measure, ENNReal.toReal_ofReal hb]
  · have h := wp_triangle (curve t) (curve s) (curve 0)
    rw [fromZero, fromZero, wp_symm (curve t)] at h
    linarith

theorem twoAtomGeodesic : Spec.twoAtomGeodesic := by
  refine ⟨curve, fun _ => rfl, ?_⟩
  intro s t
  rcases le_total s t with h | h
  · rw [ordered s t h, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from h))]
  · rw [wp_symm, ordered t s h, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ s from h))]

private lemma straight (γ : Geo ℝ) (a : Geo.eval 0 γ = 0)
    (b : Geo.eval 1 γ = 1) (t : I) : Geo.eval t γ = (t : ℝ) := by
  unfold Geo.eval at *
  have h := γ.property t 0
  have k := γ.property 1 t
  simp only [a, b, Real.dist_eq, show ((0 : I) : ℝ) = 0 from rfl, show ((1 : I) : ℝ) = 1 from rfl,
    sub_zero, zero_sub, abs_neg, abs_one, mul_one, abs_of_nonneg t.2.1,
    abs_of_nonneg (sub_nonneg.mpr t.2.2)] at h k
  linarith [le_abs_self (γ.val t), le_abs_self (1 - γ.val t)]

theorem twoAtomNoRepresentation : Spec.twoAtomNoRepresentation := by
  let : MeasurableSpace (Geo ℝ) := borel _
  let : BorelSpace (Geo ℝ) := ⟨rfl⟩
  rintro ⟨η,h⟩
  have fixed (u : I) (x : ℝ) (hx : twoAtomLaw u = Measure.dirac x) :
      ∀ᵐ γ ∂η.toMeasure, Geo.eval u γ = x := by
    have hm : Measurable (Geo.eval (X := ℝ) u) :=
      ((continuous_eval_const (F := C(I, ℝ)) u).comp continuous_subtype_val).measurable
    apply ae_of_ae_map (p := fun y => y = x) hm.aemeasurable
    rw [h, hx]
    exact (ae_dirac_iff (measurableSet_singleton x)).mpr rfl
  have ha := fixed 0 0 (by simp [twoAtomLaw])
  have hb := fixed 1 1 (by simp [twoAtomLaw])
  have he (t : I) : twoAtomLaw t = Measure.dirac (t : ℝ) := by
    have e : Geo.eval t =ᵐ[η.toMeasure] fun _ => (t : ℝ) := by
      filter_upwards [ha,hb] with γ a b
      exact straight γ a b t
    rw [← h, Measure.map_congr e, Measure.map_const, measure_univ, one_smul]
  let t : I := ⟨1/2, by constructor <;> norm_num⟩
  have e := congrArg (fun m : Measure ℝ => m {(t : ℝ)}) (he t)
  norm_num [twoAtomLaw, t, Measure.dirac_apply, Set.indicator] at e

end A056.OT
