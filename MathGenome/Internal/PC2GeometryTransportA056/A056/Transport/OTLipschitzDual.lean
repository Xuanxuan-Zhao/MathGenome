import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTLipschitzDual
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTQuantize
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C02_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDual

open MeasureTheory
open scoped BoundedContinuousFunction
noncomputable section
namespace A056.OT

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {L : ℝ}

private lemma envelope {ι : Type*} [Nonempty ι] (hL : 0 ≤ L)
    (d : X → ι → ℝ) (hb : ∀ x, BddBelow (Set.range (d x)))
    (hd : ∀ x u i, |d x i - d u i| ≤ L * min 1 (dist x u)) :
    ∃ f : X →ᵇ ℝ, (∀ x, f x = ⨅ i, d x i) ∧
      (∀ x i, f x ≤ d x i) ∧ ∀ x u, |f x - f u| ≤ L * min 1 (dist x u) := by
  let f := fun x => ⨅ i, d x i
  have le (x i) : f x ≤ d x i := ciInf_le (hb x) i
  have one (x u) : f x - f u ≤ L * min 1 (dist x u) := by
    rw [sub_le_comm]
    apply le_ciInf
    intro i
    linarith [le x i, (abs_le.mp (hd x u i)).2]
  have both (x u) : |f x - f u| ≤ L * min 1 (dist x u) := by
    have h := one u x
    rw [dist_comm u x] at h
    exact abs_le.mpr ⟨by linarith, one x u⟩
  have lip : LipschitzWith ⟨L,hL⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x u
    rw [Real.dist_eq]
    exact (both x u).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hL)
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨f,lip.continuous⟩ L ?_, fun _ => rfl, le, both⟩
  intro x u
  rw [Real.dist_eq]
  exact (both x u).trans (mul_le_of_le_one_right hL (min_le_left _ _))

variable [MeasurableSpace X] [MeasurableSpace Y] {n m : ℕ}

theorem extendPotentials [Nonempty X] [Nonempty Y]
    (q : Quantizer X n) (r : Quantizer Y m) (c : X × Y → ℝ)
    (hL : 0 ≤ L) (hb : ∃ B, ∀ z, |c z| ≤ B)
    (hc : ∀ z t, |c z - c t| ≤ L * (min 1 (dist z.1 t.1) + min 1 (dist z.2 t.2)))
    (a : Fin n → ℝ) (b : Fin m → ℝ)
    (hab : ∀ i j, a i + b j ≤ c (q.point i, r.point j)) :
    ∃ (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ),
      (∀ x, f x = ⨅ j, c (x,r.point j) - b j) ∧
      (∀ y, g y = ⨅ x, c (x,y) - f x) ∧
      DualFeasible (fun z => (c z : EReal)) f g ∧
      (∀ x u, |f x - f u| ≤ L * min 1 (dist x u)) ∧
      (∀ y v, |g y - g v| ≤ L * min 1 (dist y v)) ∧
      (∀ i, a i ≤ f (q.point i)) ∧ (∀ j, b j ≤ g (r.point j)) := by
  obtain ⟨B,hB⟩ := hb
  let : Nonempty (Fin m) := ⟨r.cell (Classical.arbitrary Y)⟩
  obtain ⟨f,ef,lf,hf⟩ := envelope hL (fun x j => c (x,r.point j) - b j)
    (fun x => (Set.finite_range _).bddBelow) (by
      intro x u j
      simpa using hc (x,r.point j) (u,r.point j))
  obtain ⟨g,eg,lg,hg⟩ := envelope hL (fun y x => c (x,y) - f x)
    (fun y => ⟨-B - ‖f‖, by
      rintro _ ⟨x,rfl⟩
      exact sub_le_sub (abs_le.mp (hB _)).1 (f.apply_le_norm x)⟩) (by
      intro y v x
      simpa using hc (x,y) (x,v))
  refine ⟨f,g,ef,eg,?_,hf,hg,?_,?_⟩
  · intro x y
    exact EReal.coe_le_coe_iff.mpr (by linarith [lg y x])
  · intro i
    rw [ef]
    exact le_ciInf fun j => le_sub_iff_add_le.mpr (hab i j)
  · intro j
    rw [eg]
    exact le_ciInf fun x => by linarith [lf x j]

theorem Quantizer.potential_error [BorelSpace X] [TopologicalSpace.SeparableSpace X]
    (q : Quantizer X n) (μ : Measure X) [IsFiniteMeasure μ] (f : X →ᵇ ℝ)
    (hf : ∀ x u, |f x - f u| ≤ L * min 1 (dist x u)) :
    |(∫ x, f x ∂μ) - ∑ i, q.mass μ i * f (q.point i)| ≤ L * ∫ x, q.move x ∂μ := by
  let d := fun i => f (q.point i)
  have hi : Integrable d (μ.map q.cell) := Integrable.of_bound
    (measurable_of_finite d).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun i => f.norm_coe_le_norm _)
  have hj : Integrable (fun x => d (q.cell x)) μ := Integrable.of_bound
    ((measurable_of_finite d).comp q.measurable).aestronglyMeasurable ‖f‖
    (ae_of_all _ fun x => f.norm_coe_le_norm _)
  have he : ∑ i, q.mass μ i * f (q.point i) = ∫ x, d (q.cell x) ∂μ := by
    rw [← MeasureTheory.integral_map q.measurable.aemeasurable hi.aestronglyMeasurable,
      integral_fintype hi]
    simp only [mass, Measure.real, Measure.map_apply q.measurable (measurableSet_singleton _),
      smul_eq_mul, d]
  rw [he, ← integral_sub (f.integrable μ) hj, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono ((f.integrable μ).sub hj).abs
    ((q.move_integrable μ).const_mul L) (fun x => hf x (q.point (q.cell x))))


private lemma Quantizer.sum_le (q : Quantizer X n) (μ : Measure X)
    (a : Fin n → ℝ) (f : X →ᵇ ℝ) (ha : ∀ i, a i ≤ f (q.point i)) :
    ∑ i, q.mass μ i * a i ≤ ∑ i, q.mass μ i * f (q.point i) :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) measureReal_nonneg

theorem lipschitzDual : Spec.lipschitzDual := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ μ ν c L ε hL he hb hc
  let δ := ε / 4 / (L + 1)
  have hp : 0 < L + 1 := by linarith
  have hd : 0 < δ := div_pos (by linarith) hp
  have herr : L * δ ≤ ε / 4 := by
    have h : δ * (L + 1) = ε / 4 := div_mul_cancel₀ _ hp.ne'
    linarith
  obtain ⟨n,m,q,r,hmove,_,_,w,hw,hmin,_,hk⟩ := quantize μ ν c L δ hL hd hb hc
  let C := fun i j => c (q.point i,r.point j)
  have eqv (p : Fin n → Fin m → ℝ) : FiniteTransport.cost C p = q.value r c p := by
    simp only [FiniteTransport.cost, Quantizer.value, C, mul_comm]
  have hopt : ∀ p, FiniteTransport.Feasible (q.mass μ) (r.mass ν) p →
      FiniteTransport.cost C w ≤ FiniteTransport.cost C p := by
    intro p h
    rw [eqv,eqv]
    exact hmin p h
  obtain ⟨v,⟨a,b,hab,eab⟩,hv⟩ := FiniteTransport.exists_dual_gt
    (q := w) (t := q.value r c w - ε / 2) hw hopt (by rw [eqv]; linarith)
  obtain ⟨f,g,_,_,hfeas,hf,hg,ha,hb'⟩ := extendPotentials q r c hL hb hc a b hab
  refine ⟨f,g,hfeas,hf,hg,hk.trans (EReal.coe_le_coe_iff.mpr ?_)⟩
  have hx := (abs_le.mp (q.potential_error μ f hf)).1
  have hy := (abs_le.mp (r.potential_error ν g hg)).1
  have hm := mul_le_mul_of_nonneg_left hmove hL
  rw [mul_add] at hm
  rw [← eab] at hv
  unfold FiniteTransport.value at hv
  unfold dualObjective
  linarith only [hv,hx,hy,hm,herr,q.sum_le μ a f ha,r.sum_le ν b g hb']

end A056.OT
